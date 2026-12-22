/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 88. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000 -/
section
namespace EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000


/-- The checked mask and mark relabeling witness at position 0. -/
def maskMove0 : CheckedMaskMove where
  level := 3
  source := 124
  destination := 62
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1. -/
def maskMove1 : CheckedMaskMove where
  level := 3
  source := 124
  destination := 62
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 2. -/
def maskMove2 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 3. -/
def maskMove3 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 4. -/
def maskMove4 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 5. -/
def maskMove5 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[1, 3, 0, 4, 2], #[2, 0, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 6. -/
def maskMove6 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 7. -/
def maskMove7 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[2, 4, 0, 3, 1], #[2, 4, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 8. -/
def maskMove8 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 9. -/
def maskMove9 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[3, 4, 1, 2, 0], #[4, 2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 10. -/
def maskMove10 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 11. -/
def maskMove11 : CheckedMaskMove where
  level := 3
  source := 220
  destination := 220
  witness := ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 12. -/
def maskMove12 : CheckedMaskMove where
  level := 3
  source := 252
  destination := 221
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 13. -/
def maskMove13 : CheckedMaskMove where
  level := 3
  source := 252
  destination := 221
  witness := ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 14. -/
def maskMove14 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 15. -/
def maskMove15 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 16. -/
def maskMove16 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 17. -/
def maskMove17 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[1, 3, 0, 2, 4], #[2, 0, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 18. -/
def maskMove18 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 19. -/
def maskMove19 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 20. -/
def maskMove20 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 21. -/
def maskMove21 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[3, 4, 1, 0, 2], #[3, 2, 4, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 22. -/
def maskMove22 : CheckedMaskMove where
  level := 3
  source := 316
  destination := 220
  witness := ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 23. -/
def maskMove23 : CheckedMaskMove where
  level := 3
  source := 380
  destination := 221
  witness := ⟨#[2, 0, 4, 3, 1], #[1, 4, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 24. -/
def maskMove24 : CheckedMaskMove where
  level := 3
  source := 380
  destination := 221
  witness := ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 25. -/
def maskMove25 : CheckedMaskMove where
  level := 3
  source := 412
  destination := 62
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 26. -/
def maskMove26 : CheckedMaskMove where
  level := 3
  source := 412
  destination := 62
  witness := ⟨#[1, 4, 0, 3, 2], #[2, 0, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 27. -/
def maskMove27 : CheckedMaskMove where
  level := 3
  source := 444
  destination := 221
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 28. -/
def maskMove28 : CheckedMaskMove where
  level := 3
  source := 444
  destination := 221
  witness := ⟨#[3, 4, 1, 0, 2], #[3, 2, 4, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 29. -/
def maskMove29 : CheckedMaskMove where
  level := 3
  source := 476
  destination := 221
  witness := ⟨#[2, 4, 0, 3, 1], #[2, 4, 0, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 30. -/
def maskMove30 : CheckedMaskMove where
  level := 3
  source := 476
  destination := 221
  witness := ⟨#[3, 4, 1, 2, 0], #[4, 2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 31. -/
def maskMove31 : CheckedMaskMove where
  level := 3
  source := 508
  destination := 254
  witness := ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 32. -/
def maskMove32 : CheckedMaskMove where
  level := 3
  source := 508
  destination := 254
  witness := ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 33. -/
def maskMove33 : CheckedMaskMove where
  level := 3
  source := 508
  destination := 254
  witness := ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 34. -/
def maskMove34 : CheckedMaskMove where
  level := 3
  source := 508
  destination := 254
  witness := ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 35. -/
def maskMove35 : CheckedMaskMove where
  level := 3
  source := 636
  destination := 187
  witness := ⟨#[3, 0, 4, 1, 2], #[1, 3, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 36. -/
def maskMove36 : CheckedMaskMove where
  level := 3
  source := 636
  destination := 187
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 37. -/
def maskMove37 : CheckedMaskMove where
  level := 3
  source := 732
  destination := 221
  witness := ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 38. -/
def maskMove38 : CheckedMaskMove where
  level := 3
  source := 732
  destination := 221
  witness := ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 39. -/
def maskMove39 : CheckedMaskMove where
  level := 3
  source := 764
  destination := 223
  witness := ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 40. -/
def maskMove40 : CheckedMaskMove where
  level := 3
  source := 764
  destination := 223
  witness := ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 41. -/
def maskMove41 : CheckedMaskMove where
  level := 3
  source := 828
  destination := 221
  witness := ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 42. -/
def maskMove42 : CheckedMaskMove where
  level := 3
  source := 828
  destination := 221
  witness := ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 43. -/
def maskMove43 : CheckedMaskMove where
  level := 3
  source := 892
  destination := 223
  witness := ⟨#[3, 1, 4, 2, 0], #[4, 1, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 44. -/
def maskMove44 : CheckedMaskMove where
  level := 3
  source := 892
  destination := 223
  witness := ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 45. -/
def maskMove45 : CheckedMaskMove where
  level := 3
  source := 924
  destination := 187
  witness := ⟨#[3, 4, 0, 1, 2], #[2, 3, 4, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 46. -/
def maskMove46 : CheckedMaskMove where
  level := 3
  source := 924
  destination := 187
  witness := ⟨#[3, 4, 0, 2, 1], #[2, 4, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 47. -/
def maskMove47 : CheckedMaskMove where
  level := 3
  source := 956
  destination := 223
  witness := ⟨#[3, 4, 1, 0, 2], #[3, 2, 4, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 48. -/
def maskMove48 : CheckedMaskMove where
  level := 3
  source := 956
  destination := 223
  witness := ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 49. -/
def maskMove49 : CheckedMaskMove where
  level := 3
  source := 988
  destination := 223
  witness := ⟨#[3, 4, 1, 2, 0], #[4, 2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 50. -/
def maskMove50 : CheckedMaskMove where
  level := 3
  source := 988
  destination := 223
  witness := ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 51. -/
def maskMove51 : CheckedMaskMove where
  level := 3
  source := 1020
  destination := 255
  witness := ⟨#[4, 2, 3, 0, 1], #[3, 4, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 52. -/
def maskMove52 : CheckedMaskMove where
  level := 3
  source := 1020
  destination := 255
  witness := ⟨#[4, 2, 3, 1, 0], #[4, 3, 1, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 53. -/
def maskMove53 : CheckedMaskMove where
  level := 3
  source := 1020
  destination := 255
  witness := ⟨#[4, 3, 2, 0, 1], #[3, 4, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 54. -/
def maskMove54 : CheckedMaskMove where
  level := 3
  source := 1020
  destination := 255
  witness := ⟨#[4, 3, 2, 1, 0], #[4, 3, 2, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 55. -/
def maskMove55 : CheckedMaskMove where
  level := 4
  source := 252
  destination := 246
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 56. -/
def maskMove56 : CheckedMaskMove where
  level := 4
  source := 252
  destination := 246
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 57. -/
def maskMove57 : CheckedMaskMove where
  level := 4
  source := 252
  destination := 246
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 58. -/
def maskMove58 : CheckedMaskMove where
  level := 4
  source := 252
  destination := 246
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 59. -/
def maskMove59 : CheckedMaskMove where
  level := 4
  source := 380
  destination := 246
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 60. -/
def maskMove60 : CheckedMaskMove where
  level := 4
  source := 380
  destination := 246
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 61. -/
def maskMove61 : CheckedMaskMove where
  level := 4
  source := 380
  destination := 246
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 62. -/
def maskMove62 : CheckedMaskMove where
  level := 4
  source := 380
  destination := 246
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 63. -/
def maskMove63 : CheckedMaskMove where
  level := 4
  source := 492
  destination := 126
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 64. -/
def maskMove64 : CheckedMaskMove where
  level := 4
  source := 492
  destination := 126
  witness := ⟨#[1, 0, 4, 3, 2, 5], #[1, 0, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 65. -/
def maskMove65 : CheckedMaskMove where
  level := 4
  source := 492
  destination := 126
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 66. -/
def maskMove66 : CheckedMaskMove where
  level := 4
  source := 500
  destination := 126
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 67. -/
def maskMove67 : CheckedMaskMove where
  level := 4
  source := 500
  destination := 126
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 68. -/
def maskMove68 : CheckedMaskMove where
  level := 4
  source := 508
  destination := 254
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 69. -/
def maskMove69 : CheckedMaskMove where
  level := 4
  source := 508
  destination := 254
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 70. -/
def maskMove70 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 71. -/
def maskMove71 : CheckedMaskMove where
  level := 4
  source := 700
  destination := 700
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 72. -/
def maskMove72 : CheckedMaskMove where
  level := 4
  source := 764
  destination := 762
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 73. -/
def maskMove73 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 74. -/
def maskMove74 : CheckedMaskMove where
  level := 4
  source := 940
  destination := 700
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 75. -/
def maskMove75 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 76. -/
def maskMove76 : CheckedMaskMove where
  level := 4
  source := 956
  destination := 956
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 77. -/
def maskMove77 : CheckedMaskMove where
  level := 4
  source := 1004
  destination := 701
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 78. -/
def maskMove78 : CheckedMaskMove where
  level := 4
  source := 1020
  destination := 958
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 79. -/
def maskMove79 : CheckedMaskMove where
  level := 4
  source := 1148
  destination := 700
  witness := ⟨#[0, 1, 2, 4, 3, 5], #[0, 1, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 80. -/
def maskMove80 : CheckedMaskMove where
  level := 4
  source := 1148
  destination := 700
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 81. -/
def maskMove81 : CheckedMaskMove where
  level := 4
  source := 1596
  destination := 246
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 82. -/
def maskMove82 : CheckedMaskMove where
  level := 4
  source := 1596
  destination := 246
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 83. -/
def maskMove83 : CheckedMaskMove where
  level := 4
  source := 1596
  destination := 246
  witness := ⟨#[1, 5, 0, 2, 3, 4], #[2, 0, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 84. -/
def maskMove84 : CheckedMaskMove where
  level := 4
  source := 1596
  destination := 246
  witness := ⟨#[1, 5, 0, 3, 2, 4], #[2, 0, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 85. -/
def maskMove85 : CheckedMaskMove where
  level := 4
  source := 1660
  destination := 762
  witness := ⟨#[0, 3, 1, 2, 4, 5], #[0, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 86. -/
def maskMove86 : CheckedMaskMove where
  level := 4
  source := 2172
  destination := 700
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 87. -/
def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2172
  destination := 700
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 88. -/
def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2292
  destination := 700
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 89. -/
def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2292
  destination := 700
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 90. -/
def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2300
  destination := 956
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 91. -/
def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2300
  destination := 956
  witness := ⟨#[1, 0, 3, 4, 5, 2], #[1, 0, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 92. -/
def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2620
  destination := 246
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 93. -/
def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2620
  destination := 246
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 94. -/
def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2620
  destination := 246
  witness := ⟨#[1, 5, 0, 3, 4, 2], #[2, 0, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 95. -/
def maskMove95 : CheckedMaskMove where
  level := 4
  source := 4348
  destination := 758
  witness := ⟨#[0, 1, 4, 2, 3, 5], #[0, 1, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 96. -/
def maskMove96 : CheckedMaskMove where
  level := 4
  source := 4348
  destination := 758
  witness := ⟨#[0, 1, 4, 3, 2, 5], #[0, 1, 4, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 97. -/
def maskMove97 : CheckedMaskMove where
  level := 4
  source := 4348
  destination := 758
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 98. -/
def maskMove98 : CheckedMaskMove where
  level := 4
  source := 4348
  destination := 758
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 99. -/
def maskMove99 : CheckedMaskMove where
  level := 4
  source := 4588
  destination := 635
  witness := ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 100. -/
def maskMove100 : CheckedMaskMove where
  level := 4
  source := 4588
  destination := 635
  witness := ⟨#[3, 0, 4, 2, 1, 5], #[1, 4, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 101. -/
def maskMove101 : CheckedMaskMove where
  level := 4
  source := 4588
  destination := 635
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 102. -/
def maskMove102 : CheckedMaskMove where
  level := 4
  source := 4604
  destination := 766
  witness := ⟨#[1, 0, 5, 2, 3, 4], #[1, 0, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 103. -/
def maskMove103 : CheckedMaskMove where
  level := 4
  source := 4604
  destination := 766
  witness := ⟨#[1, 0, 5, 3, 2, 4], #[1, 0, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 104. -/
def maskMove104 : CheckedMaskMove where
  level := 4
  source := 4796
  destination := 1749
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 105. -/
def maskMove105 : CheckedMaskMove where
  level := 4
  source := 4796
  destination := 1749
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 106. -/
def maskMove106 : CheckedMaskMove where
  level := 4
  source := 4860
  destination := 1781
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 107. -/
def maskMove107 : CheckedMaskMove where
  level := 4
  source := 5036
  destination := 762
  witness := ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 108. -/
def maskMove108 : CheckedMaskMove where
  level := 4
  source := 5052
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 3, 5], #[1, 0, 3, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 109. -/
def maskMove109 : CheckedMaskMove where
  level := 4
  source := 5052
  destination := 1916
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 110. -/
def maskMove110 : CheckedMaskMove where
  level := 4
  source := 5100
  destination := 763
  witness := ⟨#[3, 0, 4, 1, 2, 5], #[1, 3, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 111. -/
def maskMove111 : CheckedMaskMove where
  level := 4
  source := 5116
  destination := 1917
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 112. -/
def maskMove112 : CheckedMaskMove where
  level := 4
  source := 5244
  destination := 1749
  witness := ⟨#[0, 2, 4, 3, 1, 5], #[0, 4, 1, 3, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 113. -/
def maskMove113 : CheckedMaskMove where
  level := 4
  source := 5244
  destination := 1749
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 114. -/
def maskMove114 : CheckedMaskMove where
  level := 4
  source := 5692
  destination := 758
  witness := ⟨#[0, 4, 1, 2, 3, 5], #[0, 2, 3, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 115. -/
def maskMove115 : CheckedMaskMove where
  level := 4
  source := 5692
  destination := 758
  witness := ⟨#[0, 4, 1, 3, 2, 5], #[0, 2, 4, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 116. -/
def maskMove116 : CheckedMaskMove where
  level := 4
  source := 5692
  destination := 758
  witness := ⟨#[1, 5, 0, 2, 3, 4], #[2, 0, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 117. -/
def maskMove117 : CheckedMaskMove where
  level := 4
  source := 5692
  destination := 758
  witness := ⟨#[1, 5, 0, 3, 2, 4], #[2, 0, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 118. -/
def maskMove118 : CheckedMaskMove where
  level := 4
  source := 5756
  destination := 1781
  witness := ⟨#[0, 4, 2, 1, 3, 5], #[0, 3, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 119. -/
def maskMove119 : CheckedMaskMove where
  level := 4
  source := 8444
  destination := 762
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 120. -/
def maskMove120 : CheckedMaskMove where
  level := 4
  source := 8572
  destination := 758
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 121. -/
def maskMove121 : CheckedMaskMove where
  level := 4
  source := 8572
  destination := 758
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 122. -/
def maskMove122 : CheckedMaskMove where
  level := 4
  source := 8572
  destination := 758
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 123. -/
def maskMove123 : CheckedMaskMove where
  level := 4
  source := 8572
  destination := 758
  witness := ⟨#[1, 0, 5, 3, 4, 2], #[1, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 124. -/
def maskMove124 : CheckedMaskMove where
  level := 4
  source := 8684
  destination := 701
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 125. -/
def maskMove125 : CheckedMaskMove where
  level := 4
  source := 8692
  destination := 635
  witness := ⟨#[3, 0, 4, 1, 5, 2], #[1, 3, 5, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 126. -/
def maskMove126 : CheckedMaskMove where
  level := 4
  source := 8692
  destination := 635
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 127. -/
def maskMove127 : CheckedMaskMove where
  level := 4
  source := 8700
  destination := 766
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0000
end

/- EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001 -/
section
namespace EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001


/-- The checked mask and mark relabeling witness at position 128. -/
def maskMove128 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 129. -/
def maskMove129 : CheckedMaskMove where
  level := 4
  source := 8892
  destination := 1881
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 130. -/
def maskMove130 : CheckedMaskMove where
  level := 4
  source := 8956
  destination := 1883
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 131. -/
def maskMove131 : CheckedMaskMove where
  level := 4
  source := 8956
  destination := 1883
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 132. -/
def maskMove132 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 133. -/
def maskMove133 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 134. -/
def maskMove134 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 135. -/
def maskMove135 : CheckedMaskMove where
  level := 4
  source := 9132
  destination := 956
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 136. -/
def maskMove136 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[1, 0, 4, 2, 5, 3], #[1, 0, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 137. -/
def maskMove137 : CheckedMaskMove where
  level := 4
  source := 9148
  destination := 1916
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 138. -/
def maskMove138 : CheckedMaskMove where
  level := 4
  source := 9196
  destination := 957
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 139. -/
def maskMove139 : CheckedMaskMove where
  level := 4
  source := 9196
  destination := 957
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 140. -/
def maskMove140 : CheckedMaskMove where
  level := 4
  source := 9196
  destination := 957
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 141. -/
def maskMove141 : CheckedMaskMove where
  level := 4
  source := 9196
  destination := 957
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 142. -/
def maskMove142 : CheckedMaskMove where
  level := 4
  source := 9212
  destination := 1917
  witness := ⟨#[2, 0, 5, 1, 4, 3], #[1, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 143. -/
def maskMove143 : CheckedMaskMove where
  level := 4
  source := 9340
  destination := 1881
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 144. -/
def maskMove144 : CheckedMaskMove where
  level := 4
  source := 9340
  destination := 1881
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 145. -/
def maskMove145 : CheckedMaskMove where
  level := 4
  source := 9788
  destination := 762
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 146. -/
def maskMove146 : CheckedMaskMove where
  level := 4
  source := 9852
  destination := 1883
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 147. -/
def maskMove147 : CheckedMaskMove where
  level := 4
  source := 9852
  destination := 1883
  witness := ⟨#[2, 5, 1, 0, 3, 4], #[3, 2, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 148. -/
def maskMove148 : CheckedMaskMove where
  level := 4
  source := 10364
  destination := 1749
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 149. -/
def maskMove149 : CheckedMaskMove where
  level := 4
  source := 10364
  destination := 1749
  witness := ⟨#[0, 4, 2, 1, 5, 3], #[0, 3, 2, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 150. -/
def maskMove150 : CheckedMaskMove where
  level := 4
  source := 10484
  destination := 762
  witness := ⟨#[3, 0, 4, 2, 5, 1], #[1, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 151. -/
def maskMove151 : CheckedMaskMove where
  level := 4
  source := 10492
  destination := 1916
  witness := ⟨#[1, 0, 4, 3, 5, 2], #[1, 0, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 152. -/
def maskMove152 : CheckedMaskMove where
  level := 4
  source := 10492
  destination := 1916
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 153. -/
def maskMove153 : CheckedMaskMove where
  level := 4
  source := 10812
  destination := 758
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 154. -/
def maskMove154 : CheckedMaskMove where
  level := 4
  source := 10812
  destination := 758
  witness := ⟨#[1, 5, 0, 2, 4, 3], #[2, 0, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 155. -/
def maskMove155 : CheckedMaskMove where
  level := 4
  source := 10812
  destination := 758
  witness := ⟨#[1, 5, 0, 3, 4, 2], #[2, 0, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 156. -/
def maskMove156 : CheckedMaskMove where
  level := 4
  source := 12540
  destination := 1781
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 157. -/
def maskMove157 : CheckedMaskMove where
  level := 4
  source := 12780
  destination := 763
  witness := ⟨#[3, 0, 5, 1, 2, 4], #[1, 3, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 158. -/
def maskMove158 : CheckedMaskMove where
  level := 4
  source := 12796
  destination := 1789
  witness := ⟨#[2, 0, 5, 1, 3, 4], #[1, 3, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 159. -/
def maskMove159 : CheckedMaskMove where
  level := 4
  source := 12988
  destination := 1885
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 160. -/
def maskMove160 : CheckedMaskMove where
  level := 4
  source := 13052
  destination := 1887
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 161. -/
def maskMove161 : CheckedMaskMove where
  level := 4
  source := 13052
  destination := 1887
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 162. -/
def maskMove162 : CheckedMaskMove where
  level := 4
  source := 13228
  destination := 958
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 163. -/
def maskMove163 : CheckedMaskMove where
  level := 4
  source := 13228
  destination := 958
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 164. -/
def maskMove164 : CheckedMaskMove where
  level := 4
  source := 13244
  destination := 2014
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 165. -/
def maskMove165 : CheckedMaskMove where
  level := 4
  source := 13292
  destination := 959
  witness := ⟨#[3, 1, 4, 0, 2, 5], #[3, 1, 4, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 166. -/
def maskMove166 : CheckedMaskMove where
  level := 4
  source := 13292
  destination := 959
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 167. -/
def maskMove167 : CheckedMaskMove where
  level := 4
  source := 13308
  destination := 2015
  witness := ⟨#[2, 1, 5, 0, 3, 4], #[3, 1, 0, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 168. -/
def maskMove168 : CheckedMaskMove where
  level := 4
  source := 13436
  destination := 1885
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 169. -/
def maskMove169 : CheckedMaskMove where
  level := 4
  source := 13884
  destination := 1781
  witness := ⟨#[2, 5, 0, 1, 3, 4], #[2, 3, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 170. -/
def maskMove170 : CheckedMaskMove where
  level := 4
  source := 13948
  destination := 1887
  witness := ⟨#[1, 4, 2, 0, 3, 5], #[3, 0, 2, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 171. -/
def maskMove171 : CheckedMaskMove where
  level := 4
  source := 13948
  destination := 1887
  witness := ⟨#[2, 5, 1, 0, 3, 4], #[3, 2, 0, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 172. -/
def maskMove172 : CheckedMaskMove where
  level := 4
  source := 16764
  destination := 762
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 173. -/
def maskMove173 : CheckedMaskMove where
  level := 4
  source := 16884
  destination := 701
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 174. -/
def maskMove174 : CheckedMaskMove where
  level := 4
  source := 18556
  destination := 1881
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 175. -/
def maskMove175 : CheckedMaskMove where
  level := 4
  source := 18556
  destination := 1881
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 176. -/
def maskMove176 : CheckedMaskMove where
  level := 4
  source := 18676
  destination := 956
  witness := ⟨#[2, 0, 4, 3, 5, 1], #[1, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 177. -/
def maskMove177 : CheckedMaskMove where
  level := 4
  source := 18676
  destination := 956
  witness := ⟨#[3, 1, 4, 2, 5, 0], #[5, 1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 178. -/
def maskMove178 : CheckedMaskMove where
  level := 4
  source := 18676
  destination := 956
  witness := ⟨#[3, 1, 5, 2, 4, 0], #[5, 1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 179. -/
def maskMove179 : CheckedMaskMove where
  level := 4
  source := 18684
  destination := 1916
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 180. -/
def maskMove180 : CheckedMaskMove where
  level := 4
  source := 18684
  destination := 1916
  witness := ⟨#[2, 0, 5, 4, 3, 1], #[1, 5, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 181. -/
def maskMove181 : CheckedMaskMove where
  level := 4
  source := 19004
  destination := 762
  witness := ⟨#[1, 5, 0, 4, 3, 2], #[2, 0, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 182. -/
def maskMove182 : CheckedMaskMove where
  level := 4
  source := 24956
  destination := 1781
  witness := ⟨#[2, 0, 5, 3, 4, 1], #[1, 5, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 183. -/
def maskMove183 : CheckedMaskMove where
  level := 4
  source := 25076
  destination := 763
  witness := ⟨#[3, 0, 5, 2, 4, 1], #[1, 5, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 184. -/
def maskMove184 : CheckedMaskMove where
  level := 4
  source := 26748
  destination := 1885
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 185. -/
def maskMove185 : CheckedMaskMove where
  level := 4
  source := 26868
  destination := 958
  witness := ⟨#[3, 1, 4, 2, 5, 0], #[5, 1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 186. -/
def maskMove186 : CheckedMaskMove where
  level := 4
  source := 26868
  destination := 958
  witness := ⟨#[3, 1, 5, 2, 4, 0], #[5, 1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 187. -/
def maskMove187 : CheckedMaskMove where
  level := 4
  source := 26876
  destination := 2014
  witness := ⟨#[2, 1, 5, 3, 4, 0], #[5, 1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 188. -/
def maskMove188 : CheckedMaskMove where
  level := 4
  source := 27196
  destination := 1781
  witness := ⟨#[2, 5, 0, 3, 4, 1], #[2, 5, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 189. -/
def maskMove189 : CheckedMaskMove where
  level := 5
  source := 764
  destination := 502
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 190. -/
def maskMove190 : CheckedMaskMove where
  level := 5
  source := 764
  destination := 502
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 191. -/
def maskMove191 : CheckedMaskMove where
  level := 5
  source := 764
  destination := 502
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 192. -/
def maskMove192 : CheckedMaskMove where
  level := 5
  source := 1756
  destination := 502
  witness := ⟨#[1, 0, 5, 2, 4, 3, 6], #[1, 0, 3, 5, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 193. -/
def maskMove193 : CheckedMaskMove where
  level := 5
  source := 1756
  destination := 502
  witness := ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 194. -/
def maskMove194 : CheckedMaskMove where
  level := 5
  source := 1756
  destination := 502
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 195. -/
def maskMove195 : CheckedMaskMove where
  level := 5
  source := 1788
  destination := 1006
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 196. -/
def maskMove196 : CheckedMaskMove where
  level := 5
  source := 1788
  destination := 1006
  witness := ⟨#[0, 1, 5, 3, 6, 2, 4], #[0, 1, 5, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 197. -/
def maskMove197 : CheckedMaskMove where
  level := 5
  source := 1788
  destination := 1006
  witness := ⟨#[1, 0, 6, 2, 5, 3, 4], #[1, 0, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 198. -/
def maskMove198 : CheckedMaskMove where
  level := 5
  source := 1788
  destination := 1006
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 199. -/
def maskMove199 : CheckedMaskMove where
  level := 5
  source := 2004
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 200. -/
def maskMove200 : CheckedMaskMove where
  level := 5
  source := 2004
  destination := 254
  witness := ⟨#[1, 0, 4, 2, 6, 3, 5], #[1, 0, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 201. -/
def maskMove201 : CheckedMaskMove where
  level := 5
  source := 2004
  destination := 254
  witness := ⟨#[1, 0, 4, 3, 5, 2, 6], #[1, 0, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 202. -/
def maskMove202 : CheckedMaskMove where
  level := 5
  source := 2004
  destination := 254
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 203. -/
def maskMove203 : CheckedMaskMove where
  level := 5
  source := 2004
  destination := 254
  witness := ⟨#[1, 0, 6, 2, 5, 3, 4], #[1, 0, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 204. -/
def maskMove204 : CheckedMaskMove where
  level := 5
  source := 2036
  destination := 510
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 205. -/
def maskMove205 : CheckedMaskMove where
  level := 5
  source := 2036
  destination := 510
  witness := ⟨#[1, 0, 5, 3, 6, 2, 4], #[1, 0, 5, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 206. -/
def maskMove206 : CheckedMaskMove where
  level := 5
  source := 2036
  destination := 510
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 207. -/
def maskMove207 : CheckedMaskMove where
  level := 5
  source := 2044
  destination := 1022
  witness := ⟨#[1, 0, 6, 2, 3, 4, 5], #[1, 0, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 208. -/
def maskMove208 : CheckedMaskMove where
  level := 5
  source := 2044
  destination := 1022
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 209. -/
def maskMove209 : CheckedMaskMove where
  level := 5
  source := 2044
  destination := 1022
  witness := ⟨#[1, 0, 6, 3, 4, 2, 5], #[1, 0, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 210. -/
def maskMove210 : CheckedMaskMove where
  level := 5
  source := 8444
  destination := 2428
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 211. -/
def maskMove211 : CheckedMaskMove where
  level := 5
  source := 8444
  destination := 2428
  witness := ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 212. -/
def maskMove212 : CheckedMaskMove where
  level := 5
  source := 8444
  destination := 2428
  witness := ⟨#[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 213. -/
def maskMove213 : CheckedMaskMove where
  level := 5
  source := 8444
  destination := 2428
  witness := ⟨#[0, 2, 1, 3, 6, 4, 5], #[0, 2, 1, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 214. -/
def maskMove214 : CheckedMaskMove where
  level := 5
  source := 8692
  destination := 2924
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 215. -/
def maskMove215 : CheckedMaskMove where
  level := 5
  source := 8692
  destination := 2924
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 216. -/
def maskMove216 : CheckedMaskMove where
  level := 5
  source := 8700
  destination := 2940
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 217. -/
def maskMove217 : CheckedMaskMove where
  level := 5
  source := 10364
  destination := 502
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 218. -/
def maskMove218 : CheckedMaskMove where
  level := 5
  source := 10364
  destination := 502
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 219. -/
def maskMove219 : CheckedMaskMove where
  level := 5
  source := 10364
  destination := 502
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 220. -/
def maskMove220 : CheckedMaskMove where
  level := 5
  source := 66300
  destination := 2550
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 221. -/
def maskMove221 : CheckedMaskMove where
  level := 5
  source := 66300
  destination := 2550
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 222. -/
def maskMove222 : CheckedMaskMove where
  level := 5
  source := 66300
  destination := 2550
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 223. -/
def maskMove223 : CheckedMaskMove where
  level := 5
  source := 67292
  destination := 2550
  witness := ⟨#[1, 0, 5, 2, 4, 3, 6], #[1, 0, 3, 5, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 224. -/
def maskMove224 : CheckedMaskMove where
  level := 5
  source := 67292
  destination := 2550
  witness := ⟨#[1, 0, 5, 3, 4, 2, 6], #[1, 0, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 225. -/
def maskMove225 : CheckedMaskMove where
  level := 5
  source := 67292
  destination := 2550
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 226. -/
def maskMove226 : CheckedMaskMove where
  level := 5
  source := 67324
  destination := 3054
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 227. -/
def maskMove227 : CheckedMaskMove where
  level := 5
  source := 67324
  destination := 3054
  witness := ⟨#[0, 1, 5, 3, 6, 2, 4], #[0, 1, 5, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 228. -/
def maskMove228 : CheckedMaskMove where
  level := 5
  source := 67324
  destination := 3054
  witness := ⟨#[1, 0, 6, 2, 5, 3, 4], #[1, 0, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 229. -/
def maskMove229 : CheckedMaskMove where
  level := 5
  source := 67324
  destination := 3054
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 230. -/
def maskMove230 : CheckedMaskMove where
  level := 5
  source := 67540
  destination := 2299
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 231. -/
def maskMove231 : CheckedMaskMove where
  level := 5
  source := 67540
  destination := 2299
  witness := ⟨#[3, 0, 4, 1, 6, 2, 5], #[1, 3, 5, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 232. -/
def maskMove232 : CheckedMaskMove where
  level := 5
  source := 67540
  destination := 2299
  witness := ⟨#[3, 0, 4, 2, 5, 1, 6], #[1, 5, 3, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 233. -/
def maskMove233 : CheckedMaskMove where
  level := 5
  source := 67540
  destination := 2299
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 234. -/
def maskMove234 : CheckedMaskMove where
  level := 5
  source := 67540
  destination := 2299
  witness := ⟨#[3, 0, 6, 1, 5, 2, 4], #[1, 3, 5, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 235. -/
def maskMove235 : CheckedMaskMove where
  level := 5
  source := 67572
  destination := 2558
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 236. -/
def maskMove236 : CheckedMaskMove where
  level := 5
  source := 67572
  destination := 2558
  witness := ⟨#[1, 0, 5, 3, 6, 2, 4], #[1, 0, 5, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 237. -/
def maskMove237 : CheckedMaskMove where
  level := 5
  source := 67572
  destination := 2558
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 238. -/
def maskMove238 : CheckedMaskMove where
  level := 5
  source := 67580
  destination := 3070
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 239. -/
def maskMove239 : CheckedMaskMove where
  level := 5
  source := 67580
  destination := 3070
  witness := ⟨#[1, 0, 6, 3, 4, 2, 5], #[1, 0, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 240. -/
def maskMove240 : CheckedMaskMove where
  level := 5
  source := 73980
  destination := 6581
  witness := ⟨#[0, 2, 4, 3, 5, 1, 6], #[0, 5, 1, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 241. -/
def maskMove241 : CheckedMaskMove where
  level := 5
  source := 73980
  destination := 6581
  witness := ⟨#[0, 4, 2, 1, 5, 3, 6], #[0, 3, 2, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 242. -/
def maskMove242 : CheckedMaskMove where
  level := 5
  source := 73980
  destination := 6581
  witness := ⟨#[0, 4, 2, 1, 6, 3, 5], #[0, 3, 2, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 243. -/
def maskMove243 : CheckedMaskMove where
  level := 5
  source := 74228
  destination := 6892
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 244. -/
def maskMove244 : CheckedMaskMove where
  level := 5
  source := 74236
  destination := 7094
  witness := ⟨#[0, 1, 4, 3, 5, 2, 6], #[0, 1, 5, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 245. -/
def maskMove245 : CheckedMaskMove where
  level := 5
  source := 75900
  destination := 2550
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 246. -/
def maskMove246 : CheckedMaskMove where
  level := 5
  source := 75900
  destination := 2550
  witness := ⟨#[0, 4, 1, 2, 6, 3, 5], #[0, 2, 3, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 247. -/
def maskMove247 : CheckedMaskMove where
  level := 5
  source := 75900
  destination := 2550
  witness := ⟨#[0, 4, 1, 3, 5, 2, 6], #[0, 2, 5, 3, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 248. -/
def maskMove248 : CheckedMaskMove where
  level := 5
  source := 131836
  destination := 2926
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 249. -/
def maskMove249 : CheckedMaskMove where
  level := 5
  source := 132828
  destination := 2926
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 250. -/
def maskMove250 : CheckedMaskMove where
  level := 5
  source := 132860
  destination := 3054
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 251. -/
def maskMove251 : CheckedMaskMove where
  level := 5
  source := 132860
  destination := 3054
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 252. -/
def maskMove252 : CheckedMaskMove where
  level := 5
  source := 133076
  destination := 2429
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 253. -/
def maskMove253 : CheckedMaskMove where
  level := 5
  source := 133076
  destination := 2429
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 254. -/
def maskMove254 : CheckedMaskMove where
  level := 5
  source := 133108
  destination := 2558
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 255. -/
def maskMove255 : CheckedMaskMove where
  level := 5
  source := 133108
  destination := 2558
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0001
end

/- EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002 -/
section
namespace EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002


/-- The checked mask and mark relabeling witness at position 256. -/
def maskMove256 : CheckedMaskMove where
  level := 5
  source := 133116
  destination := 3070
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 257. -/
def maskMove257 : CheckedMaskMove where
  level := 5
  source := 133116
  destination := 3070
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 258. -/
def maskMove258 : CheckedMaskMove where
  level := 5
  source := 139516
  destination := 6841
  witness := ⟨#[0, 3, 2, 1, 6, 4, 5], #[0, 3, 2, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 259. -/
def maskMove259 : CheckedMaskMove where
  level := 5
  source := 139764
  destination := 39540
  witness := ⟨#[2, 0, 5, 3, 6, 1, 4], #[1, 5, 0, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 260. -/
def maskMove260 : CheckedMaskMove where
  level := 5
  source := 139772
  destination := 42234
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 261. -/
def maskMove261 : CheckedMaskMove where
  level := 5
  source := 141436
  destination := 2926
  witness := ⟨#[0, 5, 1, 2, 6, 4, 3], #[0, 2, 3, 6, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 262. -/
def maskMove262 : CheckedMaskMove where
  level := 5
  source := 197372
  destination := 6894
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 263. -/
def maskMove263 : CheckedMaskMove where
  level := 5
  source := 198364
  destination := 6894
  witness := ⟨#[1, 0, 6, 2, 5, 3, 4], #[1, 0, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 264. -/
def maskMove264 : CheckedMaskMove where
  level := 5
  source := 198396
  destination := 7150
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 265. -/
def maskMove265 : CheckedMaskMove where
  level := 5
  source := 198396
  destination := 7150
  witness := ⟨#[1, 0, 6, 2, 5, 3, 4], #[1, 0, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 266. -/
def maskMove266 : CheckedMaskMove where
  level := 5
  source := 198612
  destination := 2555
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 267. -/
def maskMove267 : CheckedMaskMove where
  level := 5
  source := 198612
  destination := 2555
  witness := ⟨#[3, 0, 6, 1, 5, 2, 4], #[1, 3, 5, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 268. -/
def maskMove268 : CheckedMaskMove where
  level := 5
  source := 198644
  destination := 6653
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 269. -/
def maskMove269 : CheckedMaskMove where
  level := 5
  source := 198644
  destination := 6653
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 270. -/
def maskMove270 : CheckedMaskMove where
  level := 5
  source := 198652
  destination := 7166
  witness := ⟨#[1, 0, 6, 2, 5, 3, 4], #[1, 0, 3, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 271. -/
def maskMove271 : CheckedMaskMove where
  level := 5
  source := 205052
  destination := 7093
  witness := ⟨#[0, 4, 2, 1, 6, 3, 5], #[0, 3, 2, 5, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 272. -/
def maskMove272 : CheckedMaskMove where
  level := 5
  source := 205300
  destination := 39666
  witness := ⟨#[3, 0, 5, 2, 6, 1, 4], #[1, 5, 3, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 273. -/
def maskMove273 : CheckedMaskMove where
  level := 5
  source := 205308
  destination := 44406
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 274. -/
def maskMove274 : CheckedMaskMove where
  level := 5
  source := 206972
  destination := 6894
  witness := ⟨#[0, 5, 1, 2, 6, 3, 4], #[0, 2, 3, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 275. -/
def maskMove275 : CheckedMaskMove where
  level := 5
  source := 262908
  destination := 2926
  witness := ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 276. -/
def maskMove276 : CheckedMaskMove where
  level := 5
  source := 263900
  destination := 2554
  witness := ⟨#[1, 0, 5, 4, 3, 2, 6], #[1, 0, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 277. -/
def maskMove277 : CheckedMaskMove where
  level := 5
  source := 263900
  destination := 2554
  witness := ⟨#[1, 0, 6, 4, 3, 2, 5], #[1, 0, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 278. -/
def maskMove278 : CheckedMaskMove where
  level := 5
  source := 263932
  destination := 3066
  witness := ⟨#[1, 0, 6, 4, 3, 2, 5], #[1, 0, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 279. -/
def maskMove279 : CheckedMaskMove where
  level := 5
  source := 264148
  destination := 2429
  witness := ⟨#[2, 0, 5, 3, 4, 1, 6], #[1, 5, 0, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 280. -/
def maskMove280 : CheckedMaskMove where
  level := 5
  source := 264148
  destination := 2429
  witness := ⟨#[2, 0, 6, 3, 4, 1, 5], #[1, 5, 0, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 281. -/
def maskMove281 : CheckedMaskMove where
  level := 5
  source := 264180
  destination := 2942
  witness := ⟨#[1, 0, 6, 4, 3, 2, 5], #[1, 0, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 282. -/
def maskMove282 : CheckedMaskMove where
  level := 5
  source := 264188
  destination := 3070
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 283. -/
def maskMove283 : CheckedMaskMove where
  level := 5
  source := 264188
  destination := 3070
  witness := ⟨#[1, 0, 6, 4, 3, 2, 5], #[1, 0, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 284. -/
def maskMove284 : CheckedMaskMove where
  level := 5
  source := 270588
  destination := 6841
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 285. -/
def maskMove285 : CheckedMaskMove where
  level := 5
  source := 270836
  destination := 7090
  witness := ⟨#[0, 1, 3, 5, 4, 2, 6], #[0, 1, 5, 2, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 286. -/
def maskMove286 : CheckedMaskMove where
  level := 5
  source := 270836
  destination := 7090
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 287. -/
def maskMove287 : CheckedMaskMove where
  level := 5
  source := 270844
  destination := 7094
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 288. -/
def maskMove288 : CheckedMaskMove where
  level := 5
  source := 272508
  destination := 2926
  witness := ⟨#[0, 5, 1, 4, 3, 2, 6], #[0, 2, 5, 4, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 289. -/
def maskMove289 : CheckedMaskMove where
  level := 5
  source := 328444
  destination := 6894
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 290. -/
def maskMove290 : CheckedMaskMove where
  level := 5
  source := 329436
  destination := 6645
  witness := ⟨#[2, 0, 5, 3, 4, 1, 6], #[1, 5, 0, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 291. -/
def maskMove291 : CheckedMaskMove where
  level := 5
  source := 329436
  destination := 6645
  witness := ⟨#[2, 0, 6, 3, 4, 1, 5], #[1, 5, 0, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 292. -/
def maskMove292 : CheckedMaskMove where
  level := 5
  source := 329468
  destination := 7158
  witness := ⟨#[1, 0, 6, 3, 4, 2, 5], #[1, 0, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 293. -/
def maskMove293 : CheckedMaskMove where
  level := 5
  source := 329684
  destination := 2555
  witness := ⟨#[3, 0, 5, 2, 4, 1, 6], #[1, 5, 3, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 294. -/
def maskMove294 : CheckedMaskMove where
  level := 5
  source := 329684
  destination := 2555
  witness := ⟨#[3, 0, 6, 2, 4, 1, 5], #[1, 5, 3, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 295. -/
def maskMove295 : CheckedMaskMove where
  level := 5
  source := 329716
  destination := 6909
  witness := ⟨#[2, 0, 6, 3, 5, 1, 4], #[1, 5, 0, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 296. -/
def maskMove296 : CheckedMaskMove where
  level := 5
  source := 329724
  destination := 7166
  witness := ⟨#[1, 0, 6, 3, 4, 2, 5], #[1, 0, 5, 3, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 297. -/
def maskMove297 : CheckedMaskMove where
  level := 5
  source := 336124
  destination := 7093
  witness := ⟨#[0, 2, 4, 3, 5, 1, 6], #[0, 5, 1, 3, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 298. -/
def maskMove298 : CheckedMaskMove where
  level := 5
  source := 336372
  destination := 7862
  witness := ⟨#[2, 1, 5, 3, 6, 0, 4], #[5, 1, 0, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 299. -/
def maskMove299 : CheckedMaskMove where
  level := 5
  source := 336372
  destination := 7862
  witness := ⟨#[2, 1, 6, 3, 5, 0, 4], #[5, 1, 0, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 300. -/
def maskMove300 : CheckedMaskMove where
  level := 5
  source := 336380
  destination := 15277
  witness := ⟨#[0, 2, 5, 3, 4, 1, 6], #[0, 5, 1, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 301. -/
def maskMove301 : CheckedMaskMove where
  level := 5
  source := 338044
  destination := 6894
  witness := ⟨#[0, 5, 1, 3, 4, 2, 6], #[0, 2, 5, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 302. -/
def maskMove302 : CheckedMaskMove where
  level := 5
  source := 393980
  destination := 41958
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 303. -/
def maskMove303 : CheckedMaskMove where
  level := 5
  source := 393980
  destination := 41958
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 304. -/
def maskMove304 : CheckedMaskMove where
  level := 5
  source := 394972
  destination := 39541
  witness := ⟨#[2, 0, 6, 1, 4, 3, 5], #[1, 3, 0, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 305. -/
def maskMove305 : CheckedMaskMove where
  level := 5
  source := 395004
  destination := 41966
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 306. -/
def maskMove306 : CheckedMaskMove where
  level := 5
  source := 395220
  destination := 6843
  witness := ⟨#[3, 0, 6, 1, 4, 2, 5], #[1, 3, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 307. -/
def maskMove307 : CheckedMaskMove where
  level := 5
  source := 395220
  destination := 6843
  witness := ⟨#[3, 0, 6, 2, 5, 1, 4], #[1, 5, 3, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 308. -/
def maskMove308 : CheckedMaskMove where
  level := 5
  source := 395252
  destination := 39549
  witness := ⟨#[2, 0, 6, 3, 5, 1, 4], #[1, 5, 0, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 309. -/
def maskMove309 : CheckedMaskMove where
  level := 5
  source := 395260
  destination := 41982
  witness := ⟨#[1, 0, 6, 2, 3, 4, 5], #[1, 0, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 310. -/
def maskMove310 : CheckedMaskMove where
  level := 5
  source := 395260
  destination := 41982
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 311. -/
def maskMove311 : CheckedMaskMove where
  level := 5
  source := 395260
  destination := 41982
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 312. -/
def maskMove312 : CheckedMaskMove where
  level := 5
  source := 401660
  destination := 44339
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 313. -/
def maskMove313 : CheckedMaskMove where
  level := 5
  source := 401660
  destination := 44339
  witness := ⟨#[0, 4, 3, 1, 5, 2, 6], #[0, 3, 5, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 314. -/
def maskMove314 : CheckedMaskMove where
  level := 5
  source := 401908
  destination := 40564
  witness := ⟨#[2, 0, 5, 3, 6, 1, 4], #[1, 5, 0, 3, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 315. -/
def maskMove315 : CheckedMaskMove where
  level := 5
  source := 401908
  destination := 40564
  witness := ⟨#[2, 0, 6, 3, 5, 1, 4], #[1, 5, 0, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 316. -/
def maskMove316 : CheckedMaskMove where
  level := 5
  source := 401908
  destination := 40564
  witness := ⟨#[3, 1, 5, 2, 6, 0, 4], #[5, 1, 3, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 317. -/
def maskMove317 : CheckedMaskMove where
  level := 5
  source := 401908
  destination := 40564
  witness := ⟨#[3, 1, 6, 2, 5, 0, 4], #[5, 1, 3, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 318. -/
def maskMove318 : CheckedMaskMove where
  level := 5
  source := 401916
  destination := 48756
  witness := ⟨#[2, 0, 6, 3, 5, 1, 4], #[1, 5, 0, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 319. -/
def maskMove319 : CheckedMaskMove where
  level := 5
  source := 403580
  destination := 41958
  witness := ⟨#[1, 6, 0, 2, 4, 3, 5], #[2, 0, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 320. -/
def maskMove320 : CheckedMaskMove where
  level := 5
  source := 403580
  destination := 41958
  witness := ⟨#[1, 6, 0, 3, 5, 2, 4], #[2, 0, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 321. -/
def maskMove321 : CheckedMaskMove where
  level := 5
  source := 459516
  destination := 44006
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 322. -/
def maskMove322 : CheckedMaskMove where
  level := 5
  source := 459516
  destination := 44006
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 323. -/
def maskMove323 : CheckedMaskMove where
  level := 5
  source := 460508
  destination := 39667
  witness := ⟨#[3, 0, 6, 1, 4, 2, 5], #[1, 3, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 324. -/
def maskMove324 : CheckedMaskMove where
  level := 5
  source := 460540
  destination := 44014
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 325. -/
def maskMove325 : CheckedMaskMove where
  level := 5
  source := 460756
  destination := 6907
  witness := ⟨#[3, 0, 6, 1, 4, 2, 5], #[1, 3, 5, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 326. -/
def maskMove326 : CheckedMaskMove where
  level := 5
  source := 460756
  destination := 6907
  witness := ⟨#[3, 0, 6, 2, 5, 1, 4], #[1, 5, 3, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 327. -/
def maskMove327 : CheckedMaskMove where
  level := 5
  source := 460788
  destination := 39675
  witness := ⟨#[3, 0, 6, 2, 5, 1, 4], #[1, 5, 3, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 328. -/
def maskMove328 : CheckedMaskMove where
  level := 5
  source := 460796
  destination := 44030
  witness := ⟨#[1, 0, 6, 2, 4, 3, 5], #[1, 0, 3, 5, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 329. -/
def maskMove329 : CheckedMaskMove where
  level := 5
  source := 460796
  destination := 44030
  witness := ⟨#[1, 0, 6, 3, 5, 2, 4], #[1, 0, 5, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 330. -/
def maskMove330 : CheckedMaskMove where
  level := 5
  source := 467196
  destination := 44403
  witness := ⟨#[0, 3, 4, 2, 6, 1, 5], #[0, 5, 3, 1, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 331. -/
def maskMove331 : CheckedMaskMove where
  level := 5
  source := 467196
  destination := 44403
  witness := ⟨#[0, 4, 3, 1, 5, 2, 6], #[0, 3, 5, 2, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 332. -/
def maskMove332 : CheckedMaskMove where
  level := 5
  source := 467444
  destination := 40566
  witness := ⟨#[3, 1, 5, 2, 6, 0, 4], #[5, 1, 3, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 333. -/
def maskMove333 : CheckedMaskMove where
  level := 5
  source := 467444
  destination := 40566
  witness := ⟨#[3, 1, 6, 2, 5, 0, 4], #[5, 1, 3, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 334. -/
def maskMove334 : CheckedMaskMove where
  level := 5
  source := 467452
  destination := 48822
  witness := ⟨#[2, 1, 6, 3, 5, 0, 4], #[5, 1, 0, 3, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 335. -/
def maskMove335 : CheckedMaskMove where
  level := 5
  source := 469116
  destination := 44006
  witness := ⟨#[1, 6, 0, 2, 4, 3, 5], #[2, 0, 3, 5, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 336. -/
def maskMove336 : CheckedMaskMove where
  level := 5
  source := 469116
  destination := 44006
  witness := ⟨#[1, 6, 0, 3, 5, 2, 4], #[2, 0, 5, 3, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 337. -/
def maskMove337 : CheckedMaskMove where
  level := 5
  source := 525052
  destination := 3064
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 338. -/
def maskMove338 : CheckedMaskMove where
  level := 5
  source := 525052
  destination := 3064
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 339. -/
def maskMove339 : CheckedMaskMove where
  level := 5
  source := 525052
  destination := 3064
  witness := ⟨#[1, 0, 6, 5, 2, 4, 3], #[1, 0, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 340. -/
def maskMove340 : CheckedMaskMove where
  level := 5
  source := 526044
  destination := 2940
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 341. -/
def maskMove341 : CheckedMaskMove where
  level := 5
  source := 526044
  destination := 2940
  witness := ⟨#[1, 0, 6, 5, 2, 4, 3], #[1, 0, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 342. -/
def maskMove342 : CheckedMaskMove where
  level := 5
  source := 526076
  destination := 3066
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 343. -/
def maskMove343 : CheckedMaskMove where
  level := 5
  source := 526076
  destination := 3066
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 344. -/
def maskMove344 : CheckedMaskMove where
  level := 5
  source := 526292
  destination := 2878
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 345. -/
def maskMove345 : CheckedMaskMove where
  level := 5
  source := 526292
  destination := 2878
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 346. -/
def maskMove346 : CheckedMaskMove where
  level := 5
  source := 526292
  destination := 2878
  witness := ⟨#[1, 0, 6, 5, 2, 4, 3], #[1, 0, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 347. -/
def maskMove347 : CheckedMaskMove where
  level := 5
  source := 526324
  destination := 2942
  witness := ⟨#[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 348. -/
def maskMove348 : CheckedMaskMove where
  level := 5
  source := 526324
  destination := 2942
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 349. -/
def maskMove349 : CheckedMaskMove where
  level := 5
  source := 526332
  destination := 3070
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 350. -/
def maskMove350 : CheckedMaskMove where
  level := 5
  source := 526332
  destination := 3070
  witness := ⟨#[1, 0, 6, 5, 2, 4, 3], #[1, 0, 4, 6, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 351. -/
def maskMove351 : CheckedMaskMove where
  level := 5
  source := 532732
  destination := 42108
  witness := ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 352. -/
def maskMove352 : CheckedMaskMove where
  level := 5
  source := 532732
  destination := 42108
  witness := ⟨#[0, 1, 2, 6, 4, 5, 3], #[0, 1, 2, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 353. -/
def maskMove353 : CheckedMaskMove where
  level := 5
  source := 532732
  destination := 42108
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 354. -/
def maskMove354 : CheckedMaskMove where
  level := 5
  source := 532732
  destination := 42108
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 355. -/
def maskMove355 : CheckedMaskMove where
  level := 5
  source := 532980
  destination := 42232
  witness := ⟨#[0, 1, 2, 6, 3, 5, 4], #[0, 1, 2, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 356. -/
def maskMove356 : CheckedMaskMove where
  level := 5
  source := 532980
  destination := 42232
  witness := ⟨#[0, 1, 3, 6, 2, 4, 5], #[0, 1, 4, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 357. -/
def maskMove357 : CheckedMaskMove where
  level := 5
  source := 532980
  destination := 42232
  witness := ⟨#[1, 0, 4, 6, 5, 3, 2], #[1, 0, 6, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 358. -/
def maskMove358 : CheckedMaskMove where
  level := 5
  source := 532980
  destination := 42232
  witness := ⟨#[1, 0, 5, 6, 4, 2, 3], #[1, 0, 5, 6, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 359. -/
def maskMove359 : CheckedMaskMove where
  level := 5
  source := 532988
  destination := 42234
  witness := ⟨#[0, 1, 3, 6, 2, 4, 5], #[0, 1, 4, 2, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 360. -/
def maskMove360 : CheckedMaskMove where
  level := 5
  source := 534652
  destination := 3064
  witness := ⟨#[1, 6, 0, 4, 2, 5, 3], #[2, 0, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 361. -/
def maskMove361 : CheckedMaskMove where
  level := 5
  source := 534652
  destination := 3064
  witness := ⟨#[1, 6, 0, 4, 3, 5, 2], #[2, 0, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 362. -/
def maskMove362 : CheckedMaskMove where
  level := 5
  source := 534652
  destination := 3064
  witness := ⟨#[1, 6, 0, 5, 2, 4, 3], #[2, 0, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 363. -/
def maskMove363 : CheckedMaskMove where
  level := 5
  source := 590588
  destination := 41964
  witness := ⟨#[1, 0, 6, 3, 2, 4, 5], #[1, 0, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 364. -/
def maskMove364 : CheckedMaskMove where
  level := 5
  source := 590588
  destination := 41964
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 365. -/
def maskMove365 : CheckedMaskMove where
  level := 5
  source := 590588
  destination := 41964
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 366. -/
def maskMove366 : CheckedMaskMove where
  level := 5
  source := 591580
  destination := 39548
  witness := ⟨#[2, 0, 6, 3, 1, 4, 5], #[1, 4, 0, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 367. -/
def maskMove367 : CheckedMaskMove where
  level := 5
  source := 591580
  destination := 39548
  witness := ⟨#[2, 0, 6, 4, 1, 3, 5], #[1, 4, 0, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 368. -/
def maskMove368 : CheckedMaskMove where
  level := 5
  source := 591612
  destination := 41966
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 369. -/
def maskMove369 : CheckedMaskMove where
  level := 5
  source := 591612
  destination := 41966
  witness := ⟨#[1, 0, 6, 4, 5, 3, 2], #[1, 0, 6, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 370. -/
def maskMove370 : CheckedMaskMove where
  level := 5
  source := 591828
  destination := 39479
  witness := ⟨#[4, 0, 6, 2, 1, 3, 5], #[1, 4, 3, 5, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 371. -/
def maskMove371 : CheckedMaskMove where
  level := 5
  source := 591828
  destination := 39479
  witness := ⟨#[4, 0, 6, 2, 5, 3, 1], #[1, 6, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 372. -/
def maskMove372 : CheckedMaskMove where
  level := 5
  source := 591828
  destination := 39479
  witness := ⟨#[4, 0, 6, 3, 1, 2, 5], #[1, 4, 5, 3, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 373. -/
def maskMove373 : CheckedMaskMove where
  level := 5
  source := 591860
  destination := 39549
  witness := ⟨#[2, 0, 6, 3, 5, 4, 1], #[1, 6, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 374. -/
def maskMove374 : CheckedMaskMove where
  level := 5
  source := 591860
  destination := 39549
  witness := ⟨#[2, 0, 6, 4, 5, 3, 1], #[1, 6, 0, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 375. -/
def maskMove375 : CheckedMaskMove where
  level := 5
  source := 591868
  destination := 41982
  witness := ⟨#[1, 0, 6, 2, 3, 5, 4], #[1, 0, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 376. -/
def maskMove376 : CheckedMaskMove where
  level := 5
  source := 591868
  destination := 41982
  witness := ⟨#[1, 0, 6, 3, 2, 4, 5], #[1, 0, 4, 3, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 377. -/
def maskMove377 : CheckedMaskMove where
  level := 5
  source := 591868
  destination := 41982
  witness := ⟨#[1, 0, 6, 5, 3, 2, 4], #[1, 0, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 378. -/
def maskMove378 : CheckedMaskMove where
  level := 5
  source := 598268
  destination := 48690
  witness := ⟨#[2, 1, 6, 5, 3, 0, 4], #[5, 1, 0, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 379. -/
def maskMove379 : CheckedMaskMove where
  level := 5
  source := 598268
  destination := 48690
  witness := ⟨#[2, 6, 1, 0, 3, 5, 4], #[3, 2, 0, 4, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 380. -/
def maskMove380 : CheckedMaskMove where
  level := 5
  source := 598268
  destination := 48690
  witness := ⟨#[2, 6, 1, 0, 4, 5, 3], #[3, 2, 0, 6, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 381. -/
def maskMove381 : CheckedMaskMove where
  level := 5
  source := 598516
  destination := 44472
  witness := ⟨#[3, 0, 6, 4, 5, 1, 2], #[1, 5, 6, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 382. -/
def maskMove382 : CheckedMaskMove where
  level := 5
  source := 598524
  destination := 48756
  witness := ⟨#[2, 0, 6, 5, 3, 1, 4], #[1, 5, 0, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 383. -/
def maskMove383 : CheckedMaskMove where
  level := 5
  source := 600188
  destination := 41964
  witness := ⟨#[1, 6, 0, 3, 2, 4, 5], #[2, 0, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0002
end

/- EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003 -/
section
namespace EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003


/-- The checked mask and mark relabeling witness at position 384. -/
def maskMove384 : CheckedMaskMove where
  level := 5
  source := 600188
  destination := 41964
  witness := ⟨#[1, 6, 0, 3, 5, 4, 2], #[2, 0, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 385. -/
def maskMove385 : CheckedMaskMove where
  level := 5
  source := 600188
  destination := 41964
  witness := ⟨#[1, 6, 0, 4, 2, 3, 5], #[2, 0, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 386. -/
def maskMove386 : CheckedMaskMove where
  level := 5
  source := 656124
  destination := 7156
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 387. -/
def maskMove387 : CheckedMaskMove where
  level := 5
  source := 657116
  destination := 7094
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 388. -/
def maskMove388 : CheckedMaskMove where
  level := 5
  source := 657148
  destination := 7158
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 389. -/
def maskMove389 : CheckedMaskMove where
  level := 5
  source := 657364
  destination := 6845
  witness := ⟨#[2, 0, 6, 3, 5, 4, 1], #[1, 6, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 390. -/
def maskMove390 : CheckedMaskMove where
  level := 5
  source := 657396
  destination := 6909
  witness := ⟨#[2, 0, 6, 3, 5, 4, 1], #[1, 6, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 391. -/
def maskMove391 : CheckedMaskMove where
  level := 5
  source := 657404
  destination := 7166
  witness := ⟨#[1, 0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 392. -/
def maskMove392 : CheckedMaskMove where
  level := 5
  source := 663804
  destination := 44342
  witness := ⟨#[0, 4, 1, 3, 5, 6, 2], #[0, 2, 6, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 393. -/
def maskMove393 : CheckedMaskMove where
  level := 5
  source := 664052
  destination := 44472
  witness := ⟨#[3, 0, 5, 4, 6, 2, 1], #[1, 6, 5, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 394. -/
def maskMove394 : CheckedMaskMove where
  level := 5
  source := 664060
  destination := 59066
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 395. -/
def maskMove395 : CheckedMaskMove where
  level := 5
  source := 665724
  destination := 7156
  witness := ⟨#[1, 6, 0, 3, 4, 5, 2], #[2, 0, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 396. -/
def maskMove396 : CheckedMaskMove where
  level := 5
  source := 721660
  destination := 44012
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 397. -/
def maskMove397 : CheckedMaskMove where
  level := 5
  source := 722652
  destination := 43894
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 398. -/
def maskMove398 : CheckedMaskMove where
  level := 5
  source := 722684
  destination := 44014
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 399. -/
def maskMove399 : CheckedMaskMove where
  level := 5
  source := 722900
  destination := 39543
  witness := ⟨#[4, 0, 6, 2, 5, 3, 1], #[1, 6, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 400. -/
def maskMove400 : CheckedMaskMove where
  level := 5
  source := 722932
  destination := 39675
  witness := ⟨#[3, 0, 6, 2, 5, 4, 1], #[1, 6, 3, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 401. -/
def maskMove401 : CheckedMaskMove where
  level := 5
  source := 722940
  destination := 44030
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 402. -/
def maskMove402 : CheckedMaskMove where
  level := 5
  source := 722940
  destination := 44030
  witness := ⟨#[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 403. -/
def maskMove403 : CheckedMaskMove where
  level := 5
  source := 729340
  destination := 48694
  witness := ⟨#[2, 6, 1, 0, 4, 5, 3], #[3, 2, 0, 6, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 404. -/
def maskMove404 : CheckedMaskMove where
  level := 5
  source := 729588
  destination := 48564
  witness := ⟨#[4, 0, 5, 3, 6, 2, 1], #[1, 6, 5, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 405. -/
def maskMove405 : CheckedMaskMove where
  level := 5
  source := 729588
  destination := 48564
  witness := ⟨#[4, 0, 6, 3, 5, 1, 2], #[1, 5, 6, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 406. -/
def maskMove406 : CheckedMaskMove where
  level := 5
  source := 729596
  destination := 114040
  witness := ⟨#[2, 0, 6, 4, 5, 1, 3], #[1, 5, 0, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 407. -/
def maskMove407 : CheckedMaskMove where
  level := 5
  source := 731260
  destination := 44012
  witness := ⟨#[1, 6, 0, 3, 5, 4, 2], #[2, 0, 6, 3, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 408. -/
def maskMove408 : CheckedMaskMove where
  level := 5
  source := 787196
  destination := 7156
  witness := ⟨#[1, 0, 6, 5, 2, 3, 4], #[1, 0, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 409. -/
def maskMove409 : CheckedMaskMove where
  level := 5
  source := 788188
  destination := 6908
  witness := ⟨#[1, 0, 6, 5, 2, 3, 4], #[1, 0, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 410. -/
def maskMove410 : CheckedMaskMove where
  level := 5
  source := 788188
  destination := 6908
  witness := ⟨#[2, 0, 6, 4, 1, 3, 5], #[1, 4, 0, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 411. -/
def maskMove411 : CheckedMaskMove where
  level := 5
  source := 788220
  destination := 7164
  witness := ⟨#[1, 0, 6, 5, 2, 3, 4], #[1, 0, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 412. -/
def maskMove412 : CheckedMaskMove where
  level := 5
  source := 788436
  destination := 6845
  witness := ⟨#[2, 0, 6, 4, 1, 3, 5], #[1, 4, 0, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 413. -/
def maskMove413 : CheckedMaskMove where
  level := 5
  source := 788468
  destination := 7102
  witness := ⟨#[1, 0, 6, 5, 2, 3, 4], #[1, 0, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 414. -/
def maskMove414 : CheckedMaskMove where
  level := 5
  source := 788476
  destination := 7166
  witness := ⟨#[1, 0, 6, 5, 2, 3, 4], #[1, 0, 4, 5, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 415. -/
def maskMove415 : CheckedMaskMove where
  level := 5
  source := 794876
  destination := 44342
  witness := ⟨#[0, 1, 4, 6, 2, 3, 5], #[0, 1, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 416. -/
def maskMove416 : CheckedMaskMove where
  level := 5
  source := 795124
  destination := 44404
  witness := ⟨#[0, 1, 4, 6, 2, 3, 5], #[0, 1, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 417. -/
def maskMove417 : CheckedMaskMove where
  level := 5
  source := 795124
  destination := 44404
  witness := ⟨#[1, 0, 5, 6, 3, 2, 4], #[1, 0, 5, 4, 6, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 418. -/
def maskMove418 : CheckedMaskMove where
  level := 5
  source := 795132
  destination := 44406
  witness := ⟨#[0, 1, 4, 6, 2, 3, 5], #[0, 1, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 419. -/
def maskMove419 : CheckedMaskMove where
  level := 5
  source := 796796
  destination := 7156
  witness := ⟨#[1, 6, 0, 5, 2, 3, 4], #[2, 0, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 420. -/
def maskMove420 : CheckedMaskMove where
  level := 5
  source := 852732
  destination := 44012
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 421. -/
def maskMove421 : CheckedMaskMove where
  level := 5
  source := 853724
  destination := 39674
  witness := ⟨#[3, 0, 6, 4, 1, 2, 5], #[1, 4, 5, 0, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 422. -/
def maskMove422 : CheckedMaskMove where
  level := 5
  source := 853756
  destination := 44026
  witness := ⟨#[1, 0, 6, 5, 3, 2, 4], #[1, 0, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 423. -/
def maskMove423 : CheckedMaskMove where
  level := 5
  source := 853972
  destination := 39543
  witness := ⟨#[4, 0, 6, 3, 1, 2, 5], #[1, 4, 5, 3, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 424. -/
def maskMove424 : CheckedMaskMove where
  level := 5
  source := 854004
  destination := 43901
  witness := ⟨#[2, 0, 6, 5, 4, 1, 3], #[1, 5, 0, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 425. -/
def maskMove425 : CheckedMaskMove where
  level := 5
  source := 854012
  destination := 44030
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 426. -/
def maskMove426 : CheckedMaskMove where
  level := 5
  source := 854012
  destination := 44030
  witness := ⟨#[1, 0, 6, 5, 3, 2, 4], #[1, 0, 5, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 427. -/
def maskMove427 : CheckedMaskMove where
  level := 5
  source := 860412
  destination := 48694
  witness := ⟨#[2, 1, 6, 5, 3, 0, 4], #[5, 1, 0, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 428. -/
def maskMove428 : CheckedMaskMove where
  level := 5
  source := 860660
  destination := 44858
  witness := ⟨#[2, 1, 6, 5, 4, 0, 3], #[5, 1, 0, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 429. -/
def maskMove429 : CheckedMaskMove where
  level := 5
  source := 860668
  destination := 48822
  witness := ⟨#[2, 1, 6, 5, 3, 0, 4], #[5, 1, 0, 4, 6, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 430. -/
def maskMove430 : CheckedMaskMove where
  level := 5
  source := 862332
  destination := 44012
  witness := ⟨#[1, 6, 0, 4, 2, 3, 5], #[2, 0, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 431. -/
def maskMove431 : CheckedMaskMove where
  level := 5
  source := 918268
  destination := 44024
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 432. -/
def maskMove432 : CheckedMaskMove where
  level := 5
  source := 918268
  destination := 44024
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 433. -/
def maskMove433 : CheckedMaskMove where
  level := 5
  source := 919260
  destination := 43900
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 434. -/
def maskMove434 : CheckedMaskMove where
  level := 5
  source := 919260
  destination := 43900
  witness := ⟨#[2, 0, 6, 3, 1, 5, 4], #[1, 4, 0, 3, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 435. -/
def maskMove435 : CheckedMaskMove where
  level := 5
  source := 919292
  destination := 44026
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 436. -/
def maskMove436 : CheckedMaskMove where
  level := 5
  source := 919508
  destination := 43823
  witness := ⟨#[5, 0, 6, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 437. -/
def maskMove437 : CheckedMaskMove where
  level := 5
  source := 919508
  destination := 43823
  witness := ⟨#[5, 0, 6, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 438. -/
def maskMove438 : CheckedMaskMove where
  level := 5
  source := 919540
  destination := 43901
  witness := ⟨#[2, 0, 6, 5, 4, 3, 1], #[1, 6, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 439. -/
def maskMove439 : CheckedMaskMove where
  level := 5
  source := 919548
  destination := 44030
  witness := ⟨#[1, 0, 6, 4, 2, 5, 3], #[1, 0, 4, 6, 3, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 440. -/
def maskMove440 : CheckedMaskMove where
  level := 5
  source := 919548
  destination := 44030
  witness := ⟨#[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 441. -/
def maskMove441 : CheckedMaskMove where
  level := 5
  source := 925948
  destination := 113970
  witness := ⟨#[2, 1, 6, 4, 5, 0, 3], #[5, 1, 0, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 442. -/
def maskMove442 : CheckedMaskMove where
  level := 5
  source := 925948
  destination := 113970
  witness := ⟨#[2, 6, 1, 0, 3, 4, 5], #[3, 2, 0, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 443. -/
def maskMove443 : CheckedMaskMove where
  level := 5
  source := 926196
  destination := 48824
  witness := ⟨#[3, 0, 6, 4, 5, 1, 2], #[1, 5, 6, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 444. -/
def maskMove444 : CheckedMaskMove where
  level := 5
  source := 926196
  destination := 48824
  witness := ⟨#[4, 1, 6, 3, 5, 0, 2], #[5, 1, 6, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 445. -/
def maskMove445 : CheckedMaskMove where
  level := 5
  source := 926204
  destination := 114040
  witness := ⟨#[2, 0, 6, 5, 4, 1, 3], #[1, 5, 0, 6, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 446. -/
def maskMove446 : CheckedMaskMove where
  level := 5
  source := 927868
  destination := 44024
  witness := ⟨#[1, 6, 0, 4, 2, 5, 3], #[2, 0, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 447. -/
def maskMove447 : CheckedMaskMove where
  level := 5
  source := 927868
  destination := 44024
  witness := ⟨#[1, 6, 0, 5, 3, 4, 2], #[2, 0, 6, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 448. -/
def maskMove448 : CheckedMaskMove where
  level := 5
  source := 983804
  destination := 111594
  witness := ⟨#[1, 0, 6, 2, 3, 4, 5], #[1, 0, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 449. -/
def maskMove449 : CheckedMaskMove where
  level := 5
  source := 983804
  destination := 111594
  witness := ⟨#[1, 0, 6, 4, 5, 2, 3], #[1, 0, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 450. -/
def maskMove450 : CheckedMaskMove where
  level := 5
  source := 984796
  destination := 48053
  witness := ⟨#[4, 0, 6, 1, 2, 3, 5], #[1, 3, 4, 5, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 451. -/
def maskMove451 : CheckedMaskMove where
  level := 5
  source := 984828
  destination := 111598
  witness := ⟨#[1, 0, 6, 4, 5, 2, 3], #[1, 0, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 452. -/
def maskMove452 : CheckedMaskMove where
  level := 5
  source := 985044
  destination := 43887
  witness := ⟨#[5, 0, 6, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 453. -/
def maskMove453 : CheckedMaskMove where
  level := 5
  source := 985044
  destination := 43887
  witness := ⟨#[5, 0, 6, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 454. -/
def maskMove454 : CheckedMaskMove where
  level := 5
  source := 985076
  destination := 48055
  witness := ⟨#[4, 0, 6, 3, 5, 1, 2], #[1, 5, 6, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 455. -/
def maskMove455 : CheckedMaskMove where
  level := 5
  source := 985084
  destination := 111614
  witness := ⟨#[1, 0, 6, 2, 3, 4, 5], #[1, 0, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 456. -/
def maskMove456 : CheckedMaskMove where
  level := 5
  source := 985084
  destination := 111614
  witness := ⟨#[1, 0, 6, 4, 5, 2, 3], #[1, 0, 5, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 457. -/
def maskMove457 : CheckedMaskMove where
  level := 5
  source := 991484
  destination := 113978
  witness := ⟨#[2, 1, 6, 4, 5, 0, 3], #[5, 1, 0, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 458. -/
def maskMove458 : CheckedMaskMove where
  level := 5
  source := 991484
  destination := 113978
  witness := ⟨#[2, 6, 1, 0, 3, 4, 5], #[3, 2, 0, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 459. -/
def maskMove459 : CheckedMaskMove where
  level := 5
  source := 991732
  destination := 48828
  witness := ⟨#[4, 1, 6, 3, 5, 0, 2], #[5, 1, 6, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 460. -/
def maskMove460 : CheckedMaskMove where
  level := 5
  source := 991740
  destination := 114490
  witness := ⟨#[2, 1, 6, 4, 5, 0, 3], #[5, 1, 0, 6, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 461. -/
def maskMove461 : CheckedMaskMove where
  level := 5
  source := 993404
  destination := 111594
  witness := ⟨#[1, 6, 0, 2, 3, 4, 5], #[2, 0, 3, 4, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 462. -/
def maskMove462 : CheckedMaskMove where
  level := 5
  source := 993404
  destination := 111594
  witness := ⟨#[1, 6, 0, 4, 5, 2, 3], #[2, 0, 5, 6, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block088.SharedRowsb657caa4c1b7.MaskMoves.Part0003
end
