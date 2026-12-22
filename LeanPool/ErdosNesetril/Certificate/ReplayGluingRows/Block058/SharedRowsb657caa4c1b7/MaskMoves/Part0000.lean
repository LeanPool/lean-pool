/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 58. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000 -/
section
namespace EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000


/-- The checked mask and mark relabeling witness at position 0. -/
def maskMove0 : CheckedMaskMove where
  level := 3
  source := 397
  destination := 62
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1. -/
def maskMove1 : CheckedMaskMove where
  level := 3
  source := 397
  destination := 62
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 2. -/
def maskMove2 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 3. -/
def maskMove3 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 4. -/
def maskMove4 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[1, 2, 0, 4, 3], #[2, 0, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 5. -/
def maskMove5 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[2, 1, 0, 3, 4], #[2, 1, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 6. -/
def maskMove6 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 7. -/
def maskMove7 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 8. -/
def maskMove8 : CheckedMaskMove where
  level := 3
  source := 453
  destination := 220
  witness := ⟨#[4, 0, 2, 1, 3], #[1, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 9. -/
def maskMove9 : CheckedMaskMove where
  level := 3
  source := 461
  destination := 221
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 10. -/
def maskMove10 : CheckedMaskMove where
  level := 3
  source := 461
  destination := 221
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 11. -/
def maskMove11 : CheckedMaskMove where
  level := 3
  source := 481
  destination := 62
  witness := ⟨#[4, 0, 1, 2, 3], #[1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 12. -/
def maskMove12 : CheckedMaskMove where
  level := 3
  source := 481
  destination := 62
  witness := ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 13. -/
def maskMove13 : CheckedMaskMove where
  level := 3
  source := 489
  destination := 221
  witness := ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 14. -/
def maskMove14 : CheckedMaskMove where
  level := 3
  source := 489
  destination := 221
  witness := ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 15. -/
def maskMove15 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 16. -/
def maskMove16 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 17. -/
def maskMove17 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 18. -/
def maskMove18 : CheckedMaskMove where
  level := 3
  source := 493
  destination := 254
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 19. -/
def maskMove19 : CheckedMaskMove where
  level := 3
  source := 909
  destination := 187
  witness := ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 20. -/
def maskMove20 : CheckedMaskMove where
  level := 3
  source := 909
  destination := 187
  witness := ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 21. -/
def maskMove21 : CheckedMaskMove where
  level := 3
  source := 965
  destination := 221
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 22. -/
def maskMove22 : CheckedMaskMove where
  level := 3
  source := 965
  destination := 221
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 23. -/
def maskMove23 : CheckedMaskMove where
  level := 3
  source := 973
  destination := 223
  witness := ⟨#[1, 4, 3, 2, 0], #[4, 0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 24. -/
def maskMove24 : CheckedMaskMove where
  level := 3
  source := 973
  destination := 223
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 25. -/
def maskMove25 : CheckedMaskMove where
  level := 3
  source := 993
  destination := 187
  witness := ⟨#[4, 0, 3, 1, 2], #[1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 26. -/
def maskMove26 : CheckedMaskMove where
  level := 3
  source := 993
  destination := 187
  witness := ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 27. -/
def maskMove27 : CheckedMaskMove where
  level := 3
  source := 1001
  destination := 223
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 28. -/
def maskMove28 : CheckedMaskMove where
  level := 3
  source := 1001
  destination := 223
  witness := ⟨#[4, 1, 3, 2, 0], #[4, 1, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 29. -/
def maskMove29 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 30. -/
def maskMove30 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 31. -/
def maskMove31 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[3, 2, 4, 0, 1], #[3, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 32. -/
def maskMove32 : CheckedMaskMove where
  level := 3
  source := 1005
  destination := 255
  witness := ⟨#[3, 2, 4, 1, 0], #[4, 3, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 33. -/
def maskMove33 : CheckedMaskMove where
  level := 4
  source := 18189
  destination := 1884
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 34. -/
def maskMove34 : CheckedMaskMove where
  level := 4
  source := 18189
  destination := 1884
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 35. -/
def maskMove35 : CheckedMaskMove where
  level := 4
  source := 18189
  destination := 1884
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 36. -/
def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18189
  destination := 1884
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 37. -/
def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18197
  destination := 1881
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 38. -/
def maskMove38 : CheckedMaskMove where
  level := 4
  source := 18197
  destination := 1881
  witness := ⟨#[1, 5, 2, 3, 4, 0], #[5, 0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 39. -/
def maskMove39 : CheckedMaskMove where
  level := 4
  source := 18249
  destination := 956
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 40. -/
def maskMove40 : CheckedMaskMove where
  level := 4
  source := 18249
  destination := 956
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 41. -/
def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18249
  destination := 956
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 42. -/
def maskMove42 : CheckedMaskMove where
  level := 4
  source := 18249
  destination := 956
  witness := ⟨#[5, 1, 3, 2, 0, 4], #[4, 1, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 43. -/
def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18253
  destination := 1916
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 44. -/
def maskMove44 : CheckedMaskMove where
  level := 4
  source := 18253
  destination := 1916
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 45. -/
def maskMove45 : CheckedMaskMove where
  level := 4
  source := 18257
  destination := 1881
  witness := ⟨#[5, 0, 2, 4, 3, 1], #[1, 5, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 46. -/
def maskMove46 : CheckedMaskMove where
  level := 4
  source := 18257
  destination := 1881
  witness := ⟨#[5, 1, 2, 3, 4, 0], #[5, 1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 47. -/
def maskMove47 : CheckedMaskMove where
  level := 4
  source := 18261
  destination := 5948
  witness := ⟨#[3, 4, 1, 2, 5, 0], #[5, 2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 48. -/
def maskMove48 : CheckedMaskMove where
  level := 4
  source := 18261
  destination := 5948
  witness := ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 49. -/
def maskMove49 : CheckedMaskMove where
  level := 4
  source := 18261
  destination := 5948
  witness := ⟨#[4, 3, 1, 2, 5, 0], #[5, 2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 50. -/
def maskMove50 : CheckedMaskMove where
  level := 4
  source := 18261
  destination := 5948
  witness := ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 51. -/
def maskMove51 : CheckedMaskMove where
  level := 4
  source := 18309
  destination := 1881
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 52. -/
def maskMove52 : CheckedMaskMove where
  level := 4
  source := 18309
  destination := 1881
  witness := ⟨#[4, 0, 3, 2, 1, 5], #[1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 53. -/
def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18369
  destination := 701
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 54. -/
def maskMove54 : CheckedMaskMove where
  level := 4
  source := 18373
  destination := 1883
  witness := ⟨#[4, 0, 3, 2, 1, 5], #[1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 55. -/
def maskMove55 : CheckedMaskMove where
  level := 4
  source := 18373
  destination := 1883
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 56. -/
def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19981
  destination := 762
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 57. -/
def maskMove57 : CheckedMaskMove where
  level := 4
  source := 20041
  destination := 1881
  witness := ⟨#[3, 2, 0, 4, 1, 5], #[2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 58. -/
def maskMove58 : CheckedMaskMove where
  level := 4
  source := 20041
  destination := 1881
  witness := ⟨#[4, 2, 1, 3, 0, 5], #[4, 2, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 59. -/
def maskMove59 : CheckedMaskMove where
  level := 4
  source := 20045
  destination := 5941
  witness := ⟨#[0, 5, 2, 1, 3, 4], #[0, 3, 2, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 60. -/
def maskMove60 : CheckedMaskMove where
  level := 4
  source := 20045
  destination := 5941
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 61. -/
def maskMove61 : CheckedMaskMove where
  level := 4
  source := 20045
  destination := 5941
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 62. -/
def maskMove62 : CheckedMaskMove where
  level := 4
  source := 20045
  destination := 5941
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 63. -/
def maskMove63 : CheckedMaskMove where
  level := 4
  source := 20101
  destination := 1881
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 64. -/
def maskMove64 : CheckedMaskMove where
  level := 4
  source := 20101
  destination := 1881
  witness := ⟨#[2, 4, 1, 3, 0, 5], #[4, 2, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 65. -/
def maskMove65 : CheckedMaskMove where
  level := 4
  source := 20161
  destination := 762
  witness := ⟨#[5, 0, 1, 4, 2, 3], #[1, 2, 4, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 66. -/
def maskMove66 : CheckedMaskMove where
  level := 4
  source := 20165
  destination := 5941
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 67. -/
def maskMove67 : CheckedMaskMove where
  level := 4
  source := 20165
  destination := 5941
  witness := ⟨#[4, 3, 1, 2, 0, 5], #[4, 2, 3, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 68. -/
def maskMove68 : CheckedMaskMove where
  level := 4
  source := 20165
  destination := 5941
  witness := ⟨#[5, 0, 2, 1, 3, 4], #[1, 3, 2, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 69. -/
def maskMove69 : CheckedMaskMove where
  level := 4
  source := 20165
  destination := 5941
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 70. -/
def maskMove70 : CheckedMaskMove where
  level := 4
  source := 22285
  destination := 1885
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 71. -/
def maskMove71 : CheckedMaskMove where
  level := 4
  source := 22293
  destination := 5941
  witness := ⟨#[0, 5, 4, 3, 2, 1], #[0, 5, 4, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 72. -/
def maskMove72 : CheckedMaskMove where
  level := 4
  source := 22293
  destination := 5941
  witness := ⟨#[1, 5, 4, 2, 3, 0], #[5, 0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 73. -/
def maskMove73 : CheckedMaskMove where
  level := 4
  source := 22293
  destination := 5941
  witness := ⟨#[2, 4, 5, 1, 0, 3], #[4, 3, 0, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 74. -/
def maskMove74 : CheckedMaskMove where
  level := 4
  source := 22293
  destination := 5941
  witness := ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 75. -/
def maskMove75 : CheckedMaskMove where
  level := 4
  source := 22345
  destination := 958
  witness := ⟨#[4, 1, 3, 2, 0, 5], #[4, 1, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 76. -/
def maskMove76 : CheckedMaskMove where
  level := 4
  source := 22345
  destination := 958
  witness := ⟨#[5, 1, 3, 2, 0, 4], #[4, 1, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 77. -/
def maskMove77 : CheckedMaskMove where
  level := 4
  source := 22349
  destination := 1917
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 78. -/
def maskMove78 : CheckedMaskMove where
  level := 4
  source := 22353
  destination := 5941
  witness := ⟨#[4, 2, 5, 1, 0, 3], #[4, 3, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 79. -/
def maskMove79 : CheckedMaskMove where
  level := 4
  source := 22353
  destination := 5941
  witness := ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 80. -/
def maskMove80 : CheckedMaskMove where
  level := 4
  source := 22353
  destination := 5941
  witness := ⟨#[5, 0, 4, 3, 2, 1], #[1, 5, 4, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 81. -/
def maskMove81 : CheckedMaskMove where
  level := 4
  source := 22353
  destination := 5941
  witness := ⟨#[5, 1, 4, 2, 3, 0], #[5, 1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 82. -/
def maskMove82 : CheckedMaskMove where
  level := 4
  source := 22357
  destination := 5949
  witness := ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 83. -/
def maskMove83 : CheckedMaskMove where
  level := 4
  source := 22357
  destination := 5949
  witness := ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 84. -/
def maskMove84 : CheckedMaskMove where
  level := 4
  source := 22405
  destination := 1883
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 85. -/
def maskMove85 : CheckedMaskMove where
  level := 4
  source := 22405
  destination := 1883
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 86. -/
def maskMove86 : CheckedMaskMove where
  level := 4
  source := 22465
  destination := 763
  witness := ⟨#[5, 0, 3, 2, 1, 4], #[1, 4, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 87. -/
def maskMove87 : CheckedMaskMove where
  level := 4
  source := 22469
  destination := 1915
  witness := ⟨#[3, 1, 4, 2, 0, 5], #[4, 1, 3, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 88. -/
def maskMove88 : CheckedMaskMove where
  level := 4
  source := 22469
  destination := 1915
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 89. -/
def maskMove89 : CheckedMaskMove where
  level := 4
  source := 22469
  destination := 1915
  witness := ⟨#[4, 0, 3, 2, 1, 5], #[1, 4, 3, 2, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 90. -/
def maskMove90 : CheckedMaskMove where
  level := 4
  source := 22469
  destination := 1915
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 91. -/
def maskMove91 : CheckedMaskMove where
  level := 4
  source := 22469
  destination := 1915
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 92. -/
def maskMove92 : CheckedMaskMove where
  level := 4
  source := 22469
  destination := 1915
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 93. -/
def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24077
  destination := 1781
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 94. -/
def maskMove94 : CheckedMaskMove where
  level := 4
  source := 24137
  destination := 1885
  witness := ⟨#[4, 2, 1, 3, 0, 5], #[4, 2, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 95. -/
def maskMove95 : CheckedMaskMove where
  level := 4
  source := 24141
  destination := 5943
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 96. -/
def maskMove96 : CheckedMaskMove where
  level := 4
  source := 24141
  destination := 5943
  witness := ⟨#[3, 4, 1, 2, 0, 5], #[4, 2, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 97. -/
def maskMove97 : CheckedMaskMove where
  level := 4
  source := 24197
  destination := 1885
  witness := ⟨#[2, 4, 1, 3, 0, 5], #[4, 2, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 98. -/
def maskMove98 : CheckedMaskMove where
  level := 4
  source := 24257
  destination := 1781
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 99. -/
def maskMove99 : CheckedMaskMove where
  level := 4
  source := 24261
  destination := 5943
  witness := ⟨#[4, 3, 1, 2, 0, 5], #[4, 2, 3, 1, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 100. -/
def maskMove100 : CheckedMaskMove where
  level := 4
  source := 24261
  destination := 5943
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 101. -/
def maskMove101 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 102. -/
def maskMove102 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 103. -/
def maskMove103 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[1, 5, 2, 4, 3, 0], #[5, 0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 104. -/
def maskMove104 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 105. -/
def maskMove105 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 106. -/
def maskMove106 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 107. -/
def maskMove107 : CheckedMaskMove where
  level := 4
  source := 26381
  destination := 2012
  witness := ⟨#[4, 2, 5, 1, 0, 3], #[4, 3, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 108. -/
def maskMove108 : CheckedMaskMove where
  level := 4
  source := 26389
  destination := 1885
  witness := ⟨#[1, 5, 2, 3, 4, 0], #[5, 0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 109. -/
def maskMove109 : CheckedMaskMove where
  level := 4
  source := 26441
  destination := 1916
  witness := ⟨#[4, 2, 5, 1, 0, 3], #[4, 3, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 110. -/
def maskMove110 : CheckedMaskMove where
  level := 4
  source := 26441
  destination := 1916
  witness := ⟨#[5, 1, 4, 2, 0, 3], #[4, 1, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 111. -/
def maskMove111 : CheckedMaskMove where
  level := 4
  source := 26445
  destination := 2014
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 112. -/
def maskMove112 : CheckedMaskMove where
  level := 4
  source := 26445
  destination := 2014
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 113. -/
def maskMove113 : CheckedMaskMove where
  level := 4
  source := 26449
  destination := 1885
  witness := ⟨#[5, 1, 2, 3, 4, 0], #[5, 1, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 114. -/
def maskMove114 : CheckedMaskMove where
  level := 4
  source := 26453
  destination := 5950
  witness := ⟨#[3, 4, 1, 2, 5, 0], #[5, 2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 115. -/
def maskMove115 : CheckedMaskMove where
  level := 4
  source := 26453
  destination := 5950
  witness := ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 116. -/
def maskMove116 : CheckedMaskMove where
  level := 4
  source := 26453
  destination := 5950
  witness := ⟨#[4, 3, 1, 2, 5, 0], #[5, 2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 117. -/
def maskMove117 : CheckedMaskMove where
  level := 4
  source := 26453
  destination := 5950
  witness := ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 118. -/
def maskMove118 : CheckedMaskMove where
  level := 4
  source := 26501
  destination := 1916
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 119. -/
def maskMove119 : CheckedMaskMove where
  level := 4
  source := 26501
  destination := 1916
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 120. -/
def maskMove120 : CheckedMaskMove where
  level := 4
  source := 26561
  destination := 1751
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 121. -/
def maskMove121 : CheckedMaskMove where
  level := 4
  source := 26561
  destination := 1751
  witness := ⟨#[5, 0, 4, 2, 1, 3], #[1, 4, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 122. -/
def maskMove122 : CheckedMaskMove where
  level := 4
  source := 26565
  destination := 1917
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 123. -/
def maskMove123 : CheckedMaskMove where
  level := 4
  source := 28173
  destination := 1788
  witness := ⟨#[0, 5, 1, 3, 4, 2], #[0, 2, 5, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 124. -/
def maskMove124 : CheckedMaskMove where
  level := 4
  source := 28173
  destination := 1788
  witness := ⟨#[0, 5, 1, 4, 3, 2], #[0, 2, 5, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 125. -/
def maskMove125 : CheckedMaskMove where
  level := 4
  source := 28173
  destination := 1788
  witness := ⟨#[0, 5, 2, 3, 4, 1], #[0, 5, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 126. -/
def maskMove126 : CheckedMaskMove where
  level := 4
  source := 28173
  destination := 1788
  witness := ⟨#[0, 5, 2, 4, 3, 1], #[0, 5, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 127. -/
def maskMove127 : CheckedMaskMove where
  level := 4
  source := 28233
  destination := 5948
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0000
end

/- EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001 -/
section
namespace EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001


/-- The checked mask and mark relabeling witness at position 128. -/
def maskMove128 : CheckedMaskMove where
  level := 4
  source := 28233
  destination := 5948
  witness := ⟨#[5, 1, 3, 2, 0, 4], #[4, 1, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 129. -/
def maskMove129 : CheckedMaskMove where
  level := 4
  source := 28233
  destination := 5948
  witness := ⟨#[5, 1, 4, 2, 0, 3], #[4, 1, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 130. -/
def maskMove130 : CheckedMaskMove where
  level := 4
  source := 28237
  destination := 5949
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 131. -/
def maskMove131 : CheckedMaskMove where
  level := 4
  source := 28237
  destination := 5949
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 132. -/
def maskMove132 : CheckedMaskMove where
  level := 4
  source := 28293
  destination := 5948
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 133. -/
def maskMove133 : CheckedMaskMove where
  level := 4
  source := 28293
  destination := 5948
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 134. -/
def maskMove134 : CheckedMaskMove where
  level := 4
  source := 28293
  destination := 5948
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 135. -/
def maskMove135 : CheckedMaskMove where
  level := 4
  source := 28353
  destination := 1788
  witness := ⟨#[5, 0, 1, 3, 4, 2], #[1, 2, 5, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 136. -/
def maskMove136 : CheckedMaskMove where
  level := 4
  source := 28353
  destination := 1788
  witness := ⟨#[5, 0, 1, 4, 3, 2], #[1, 2, 5, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 137. -/
def maskMove137 : CheckedMaskMove where
  level := 4
  source := 28353
  destination := 1788
  witness := ⟨#[5, 0, 2, 3, 4, 1], #[1, 5, 2, 3, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 138. -/
def maskMove138 : CheckedMaskMove where
  level := 4
  source := 28353
  destination := 1788
  witness := ⟨#[5, 0, 2, 4, 3, 1], #[1, 5, 2, 4, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 139. -/
def maskMove139 : CheckedMaskMove where
  level := 4
  source := 28357
  destination := 5949
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 140. -/
def maskMove140 : CheckedMaskMove where
  level := 4
  source := 28357
  destination := 5949
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 141. -/
def maskMove141 : CheckedMaskMove where
  level := 4
  source := 30477
  destination := 2013
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 142. -/
def maskMove142 : CheckedMaskMove where
  level := 4
  source := 30477
  destination := 2013
  witness := ⟨#[3, 2, 5, 1, 0, 4], #[4, 3, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 143. -/
def maskMove143 : CheckedMaskMove where
  level := 4
  source := 30477
  destination := 2013
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 144. -/
def maskMove144 : CheckedMaskMove where
  level := 4
  source := 30477
  destination := 2013
  witness := ⟨#[4, 2, 5, 1, 0, 3], #[4, 3, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 145. -/
def maskMove145 : CheckedMaskMove where
  level := 4
  source := 30485
  destination := 5943
  witness := ⟨#[1, 5, 4, 2, 3, 0], #[5, 0, 3, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 146. -/
def maskMove146 : CheckedMaskMove where
  level := 4
  source := 30485
  destination := 5943
  witness := ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 147. -/
def maskMove147 : CheckedMaskMove where
  level := 4
  source := 30537
  destination := 1917
  witness := ⟨#[4, 2, 5, 1, 0, 3], #[4, 3, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 148. -/
def maskMove148 : CheckedMaskMove where
  level := 4
  source := 30541
  destination := 2015
  witness := ⟨#[3, 2, 5, 0, 1, 4], #[3, 4, 1, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 149. -/
def maskMove149 : CheckedMaskMove where
  level := 4
  source := 30541
  destination := 2015
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 150. -/
def maskMove150 : CheckedMaskMove where
  level := 4
  source := 30545
  destination := 5943
  witness := ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 151. -/
def maskMove151 : CheckedMaskMove where
  level := 4
  source := 30545
  destination := 5943
  witness := ⟨#[5, 1, 4, 2, 3, 0], #[5, 1, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 152. -/
def maskMove152 : CheckedMaskMove where
  level := 4
  source := 30549
  destination := 5951
  witness := ⟨#[3, 4, 5, 0, 1, 2], #[3, 4, 5, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 153. -/
def maskMove153 : CheckedMaskMove where
  level := 4
  source := 30549
  destination := 5951
  witness := ⟨#[4, 3, 5, 0, 1, 2], #[3, 4, 5, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 154. -/
def maskMove154 : CheckedMaskMove where
  level := 4
  source := 30597
  destination := 1917
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 155. -/
def maskMove155 : CheckedMaskMove where
  level := 4
  source := 30657
  destination := 1783
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 156. -/
def maskMove156 : CheckedMaskMove where
  level := 4
  source := 30657
  destination := 1783
  witness := ⟨#[5, 0, 4, 2, 1, 3], #[1, 4, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 157. -/
def maskMove157 : CheckedMaskMove where
  level := 4
  source := 30661
  destination := 1919
  witness := ⟨#[4, 2, 5, 0, 1, 3], #[3, 4, 1, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 158. -/
def maskMove158 : CheckedMaskMove where
  level := 4
  source := 30661
  destination := 1919
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 159. -/
def maskMove159 : CheckedMaskMove where
  level := 4
  source := 32269
  destination := 5875
  witness := ⟨#[0, 5, 3, 1, 2, 4], #[0, 3, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 160. -/
def maskMove160 : CheckedMaskMove where
  level := 4
  source := 32269
  destination := 5875
  witness := ⟨#[0, 5, 3, 2, 1, 4], #[0, 4, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 161. -/
def maskMove161 : CheckedMaskMove where
  level := 4
  source := 32269
  destination := 5875
  witness := ⟨#[0, 5, 4, 1, 2, 3], #[0, 3, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 162. -/
def maskMove162 : CheckedMaskMove where
  level := 4
  source := 32269
  destination := 5875
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 163. -/
def maskMove163 : CheckedMaskMove where
  level := 4
  source := 32329
  destination := 5950
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 164. -/
def maskMove164 : CheckedMaskMove where
  level := 4
  source := 32329
  destination := 5950
  witness := ⟨#[5, 1, 3, 2, 0, 4], #[4, 1, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 165. -/
def maskMove165 : CheckedMaskMove where
  level := 4
  source := 32329
  destination := 5950
  witness := ⟨#[5, 1, 4, 2, 0, 3], #[4, 1, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 166. -/
def maskMove166 : CheckedMaskMove where
  level := 4
  source := 32333
  destination := 5951
  witness := ⟨#[1, 5, 3, 0, 2, 4], #[3, 0, 4, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 167. -/
def maskMove167 : CheckedMaskMove where
  level := 4
  source := 32333
  destination := 5951
  witness := ⟨#[1, 5, 4, 0, 2, 3], #[3, 0, 4, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 168. -/
def maskMove168 : CheckedMaskMove where
  level := 4
  source := 32389
  destination := 5950
  witness := ⟨#[1, 5, 3, 2, 0, 4], #[4, 0, 3, 2, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 169. -/
def maskMove169 : CheckedMaskMove where
  level := 4
  source := 32389
  destination := 5950
  witness := ⟨#[1, 5, 4, 2, 0, 3], #[4, 0, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 170. -/
def maskMove170 : CheckedMaskMove where
  level := 4
  source := 32389
  destination := 5950
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 171. -/
def maskMove171 : CheckedMaskMove where
  level := 4
  source := 32449
  destination := 5875
  witness := ⟨#[5, 0, 3, 1, 2, 4], #[1, 3, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 172. -/
def maskMove172 : CheckedMaskMove where
  level := 4
  source := 32449
  destination := 5875
  witness := ⟨#[5, 0, 3, 2, 1, 4], #[1, 4, 3, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 173. -/
def maskMove173 : CheckedMaskMove where
  level := 4
  source := 32449
  destination := 5875
  witness := ⟨#[5, 0, 4, 1, 2, 3], #[1, 3, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 174. -/
def maskMove174 : CheckedMaskMove where
  level := 4
  source := 32449
  destination := 5875
  witness := ⟨#[5, 0, 4, 2, 1, 3], #[1, 4, 3, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 175. -/
def maskMove175 : CheckedMaskMove where
  level := 4
  source := 32453
  destination := 5951
  witness := ⟨#[5, 1, 3, 0, 2, 4], #[3, 1, 4, 2, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 176. -/
def maskMove176 : CheckedMaskMove where
  level := 4
  source := 32453
  destination := 5951
  witness := ⟨#[5, 1, 4, 0, 2, 3], #[3, 1, 4, 5, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 177. -/
def maskMove177 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 0, 4, 1, 6, 2, 5], #[1, 3, 5, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 178. -/
def maskMove178 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 0, 4, 2, 5, 1, 6], #[1, 5, 3, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 179. -/
def maskMove179 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 1, 5, 0, 6, 2, 4], #[3, 1, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 180. -/
def maskMove180 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 1, 5, 2, 4, 0, 6], #[5, 1, 3, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 181. -/
def maskMove181 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 182. -/
def maskMove182 : CheckedMaskMove where
  level := 5
  source := 1092885
  destination := 15796
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 183. -/
def maskMove183 : CheckedMaskMove where
  level := 5
  source := 1092901
  destination := 44472
  witness := ⟨#[4, 1, 5, 0, 6, 2, 3], #[3, 1, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 184. -/
def maskMove184 : CheckedMaskMove where
  level := 5
  source := 1092905
  destination := 48560
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 185. -/
def maskMove185 : CheckedMaskMove where
  level := 5
  source := 1092905
  destination := 48560
  witness := ⟨#[3, 4, 0, 6, 1, 5, 2], #[2, 4, 6, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 186. -/
def maskMove186 : CheckedMaskMove where
  level := 5
  source := 1092905
  destination := 48560
  witness := ⟨#[4, 3, 0, 5, 2, 6, 1], #[2, 6, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 187. -/
def maskMove187 : CheckedMaskMove where
  level := 5
  source := 1092905
  destination := 48560
  witness := ⟨#[4, 3, 0, 6, 1, 5, 2], #[2, 4, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 188. -/
def maskMove188 : CheckedMaskMove where
  level := 5
  source := 1093381
  destination := 7866
  witness := ⟨#[5, 0, 3, 1, 6, 2, 4], #[1, 3, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 189. -/
def maskMove189 : CheckedMaskMove where
  level := 5
  source := 1093381
  destination := 7866
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 190. -/
def maskMove190 : CheckedMaskMove where
  level := 5
  source := 1093385
  destination := 44339
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 191. -/
def maskMove191 : CheckedMaskMove where
  level := 5
  source := 1093385
  destination := 44339
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 192. -/
def maskMove192 : CheckedMaskMove where
  level := 5
  source := 1093505
  destination := 6843
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 193. -/
def maskMove193 : CheckedMaskMove where
  level := 5
  source := 1093505
  destination := 6843
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 194. -/
def maskMove194 : CheckedMaskMove where
  level := 5
  source := 1108245
  destination := 48692
  witness := ⟨#[0, 6, 2, 5, 1, 3, 4], #[0, 4, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 195. -/
def maskMove195 : CheckedMaskMove where
  level := 5
  source := 1108245
  destination := 48692
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 196. -/
def maskMove196 : CheckedMaskMove where
  level := 5
  source := 1108249
  destination := 44466
  witness := ⟨#[2, 5, 1, 6, 0, 3, 4], #[4, 2, 0, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 197. -/
def maskMove197 : CheckedMaskMove where
  level := 5
  source := 1108249
  destination := 44466
  witness := ⟨#[3, 4, 0, 6, 1, 2, 5], #[2, 4, 5, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 198. -/
def maskMove198 : CheckedMaskMove where
  level := 5
  source := 1108369
  destination := 44466
  witness := ⟨#[6, 0, 3, 2, 5, 1, 4], #[1, 5, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 199. -/
def maskMove199 : CheckedMaskMove where
  level := 5
  source := 1108369
  destination := 44466
  witness := ⟨#[6, 1, 2, 3, 4, 0, 5], #[5, 1, 2, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 200. -/
def maskMove200 : CheckedMaskMove where
  level := 5
  source := 1108741
  destination := 40564
  witness := ⟨#[5, 0, 2, 1, 6, 3, 4], #[1, 3, 2, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 201. -/
def maskMove201 : CheckedMaskMove where
  level := 5
  source := 1108741
  destination := 40564
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 202. -/
def maskMove202 : CheckedMaskMove where
  level := 5
  source := 1108741
  destination := 40564
  witness := ⟨#[6, 0, 2, 1, 5, 3, 4], #[1, 3, 2, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 203. -/
def maskMove203 : CheckedMaskMove where
  level := 5
  source := 1108741
  destination := 40564
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 204. -/
def maskMove204 : CheckedMaskMove where
  level := 5
  source := 1108745
  destination := 44466
  witness := ⟨#[4, 3, 0, 6, 1, 2, 5], #[2, 4, 5, 1, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 205. -/
def maskMove205 : CheckedMaskMove where
  level := 5
  source := 1108745
  destination := 44466
  witness := ⟨#[5, 2, 1, 6, 0, 3, 4], #[4, 2, 1, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 206. -/
def maskMove206 : CheckedMaskMove where
  level := 5
  source := 1108865
  destination := 39541
  witness := ⟨#[6, 0, 2, 1, 5, 3, 4], #[1, 3, 2, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 207. -/
def maskMove207 : CheckedMaskMove where
  level := 5
  source := 1112085
  destination := 41958
  witness := ⟨#[0, 6, 1, 2, 5, 3, 4], #[0, 2, 3, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 208. -/
def maskMove208 : CheckedMaskMove where
  level := 5
  source := 1112085
  destination := 41958
  witness := ⟨#[0, 6, 1, 3, 4, 2, 5], #[0, 2, 5, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 209. -/
def maskMove209 : CheckedMaskMove where
  level := 5
  source := 1112581
  destination := 44339
  witness := ⟨#[3, 4, 0, 2, 5, 1, 6], #[2, 5, 3, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 210. -/
def maskMove210 : CheckedMaskMove where
  level := 5
  source := 1112581
  destination := 44339
  witness := ⟨#[4, 3, 0, 1, 6, 2, 5], #[2, 3, 5, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 211. -/
def maskMove211 : CheckedMaskMove where
  level := 5
  source := 1112705
  destination := 41958
  witness := ⟨#[6, 0, 1, 2, 5, 3, 4], #[1, 2, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 212. -/
def maskMove212 : CheckedMaskMove where
  level := 5
  source := 1112705
  destination := 41958
  witness := ⟨#[6, 0, 1, 3, 4, 2, 5], #[1, 2, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 213. -/
def maskMove213 : CheckedMaskMove where
  level := 5
  source := 1158421
  destination := 15797
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 214. -/
def maskMove214 : CheckedMaskMove where
  level := 5
  source := 1158421
  destination := 15797
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 215. -/
def maskMove215 : CheckedMaskMove where
  level := 5
  source := 1158437
  destination := 44474
  witness := ⟨#[4, 1, 5, 0, 6, 2, 3], #[3, 1, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 216. -/
def maskMove216 : CheckedMaskMove where
  level := 5
  source := 1158441
  destination := 113969
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 217. -/
def maskMove217 : CheckedMaskMove where
  level := 5
  source := 1158441
  destination := 113969
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 218. -/
def maskMove218 : CheckedMaskMove where
  level := 5
  source := 1158441
  destination := 113969
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 219. -/
def maskMove219 : CheckedMaskMove where
  level := 5
  source := 1158441
  destination := 113969
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 220. -/
def maskMove220 : CheckedMaskMove where
  level := 5
  source := 1158917
  destination := 7930
  witness := ⟨#[5, 0, 3, 1, 6, 2, 4], #[1, 3, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 221. -/
def maskMove221 : CheckedMaskMove where
  level := 5
  source := 1158917
  destination := 7930
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 222. -/
def maskMove222 : CheckedMaskMove where
  level := 5
  source := 1158917
  destination := 7930
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 223. -/
def maskMove223 : CheckedMaskMove where
  level := 5
  source := 1158917
  destination := 7930
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 224. -/
def maskMove224 : CheckedMaskMove where
  level := 5
  source := 1158921
  destination := 44467
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 225. -/
def maskMove225 : CheckedMaskMove where
  level := 5
  source := 1158921
  destination := 44467
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 226. -/
def maskMove226 : CheckedMaskMove where
  level := 5
  source := 1159041
  destination := 6907
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 227. -/
def maskMove227 : CheckedMaskMove where
  level := 5
  source := 1159041
  destination := 6907
  witness := ⟨#[6, 0, 3, 2, 4, 1, 5], #[1, 5, 3, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 228. -/
def maskMove228 : CheckedMaskMove where
  level := 5
  source := 1173781
  destination := 48694
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 229. -/
def maskMove229 : CheckedMaskMove where
  level := 5
  source := 1173785
  destination := 48693
  witness := ⟨#[3, 4, 1, 5, 2, 0, 6], #[5, 2, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 230. -/
def maskMove230 : CheckedMaskMove where
  level := 5
  source := 1173905
  destination := 44470
  witness := ⟨#[6, 1, 2, 3, 4, 0, 5], #[5, 1, 2, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 231. -/
def maskMove231 : CheckedMaskMove where
  level := 5
  source := 1174277
  destination := 40566
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 232. -/
def maskMove232 : CheckedMaskMove where
  level := 5
  source := 1174277
  destination := 40566
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 233. -/
def maskMove233 : CheckedMaskMove where
  level := 5
  source := 1174281
  destination := 48693
  witness := ⟨#[4, 3, 1, 5, 2, 0, 6], #[5, 2, 4, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 234. -/
def maskMove234 : CheckedMaskMove where
  level := 5
  source := 1174401
  destination := 39667
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 235. -/
def maskMove235 : CheckedMaskMove where
  level := 5
  source := 1177621
  destination := 44006
  witness := ⟨#[0, 6, 1, 2, 5, 3, 4], #[0, 2, 3, 5, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 236. -/
def maskMove236 : CheckedMaskMove where
  level := 5
  source := 1177621
  destination := 44006
  witness := ⟨#[0, 6, 1, 3, 4, 2, 5], #[0, 2, 5, 3, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 237. -/
def maskMove237 : CheckedMaskMove where
  level := 5
  source := 1178117
  destination := 44403
  witness := ⟨#[3, 4, 0, 2, 5, 1, 6], #[2, 5, 3, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 238. -/
def maskMove238 : CheckedMaskMove where
  level := 5
  source := 1178117
  destination := 44403
  witness := ⟨#[4, 3, 0, 1, 6, 2, 5], #[2, 3, 5, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 239. -/
def maskMove239 : CheckedMaskMove where
  level := 5
  source := 1178241
  destination := 44006
  witness := ⟨#[6, 0, 1, 2, 5, 3, 4], #[1, 2, 3, 5, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 240. -/
def maskMove240 : CheckedMaskMove where
  level := 5
  source := 1178241
  destination := 44006
  witness := ⟨#[6, 0, 1, 3, 4, 2, 5], #[1, 2, 5, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 241. -/
def maskMove241 : CheckedMaskMove where
  level := 5
  source := 1223957
  destination := 15804
  witness := ⟨#[3, 1, 5, 0, 6, 2, 4], #[3, 1, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 242. -/
def maskMove242 : CheckedMaskMove where
  level := 5
  source := 1223957
  destination := 15804
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 243. -/
def maskMove243 : CheckedMaskMove where
  level := 5
  source := 1223957
  destination := 15804
  witness := ⟨#[4, 1, 5, 0, 6, 2, 3], #[3, 1, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 244. -/
def maskMove244 : CheckedMaskMove where
  level := 5
  source := 1223957
  destination := 15804
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 245. -/
def maskMove245 : CheckedMaskMove where
  level := 5
  source := 1223973
  destination := 44476
  witness := ⟨#[4, 1, 5, 0, 6, 2, 3], #[3, 1, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 246. -/
def maskMove246 : CheckedMaskMove where
  level := 5
  source := 1223977
  destination := 48700
  witness := ⟨#[3, 4, 1, 5, 2, 6, 0], #[6, 2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 247. -/
def maskMove247 : CheckedMaskMove where
  level := 5
  source := 1223977
  destination := 48700
  witness := ⟨#[4, 3, 1, 5, 2, 6, 0], #[6, 2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 248. -/
def maskMove248 : CheckedMaskMove where
  level := 5
  source := 1224453
  destination := 7932
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 249. -/
def maskMove249 : CheckedMaskMove where
  level := 5
  source := 1224453
  destination := 7932
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 250. -/
def maskMove250 : CheckedMaskMove where
  level := 5
  source := 1224457
  destination := 48756
  witness := ⟨#[4, 2, 6, 0, 3, 1, 5], #[3, 5, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 251. -/
def maskMove251 : CheckedMaskMove where
  level := 5
  source := 1224577
  destination := 7095
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 252. -/
def maskMove252 : CheckedMaskMove where
  level := 5
  source := 1239317
  destination := 48700
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 253. -/
def maskMove253 : CheckedMaskMove where
  level := 5
  source := 1239317
  destination := 48700
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 254. -/
def maskMove254 : CheckedMaskMove where
  level := 5
  source := 1239321
  destination := 113969
  witness := ⟨#[0, 6, 2, 4, 1, 5, 3], #[0, 4, 2, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 255. -/
def maskMove255 : CheckedMaskMove where
  level := 5
  source := 1239321
  destination := 113969
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0001
end

/- EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002 -/
section
namespace EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002


/-- The checked mask and mark relabeling witness at position 256. -/
def maskMove256 : CheckedMaskMove where
  level := 5
  source := 1239321
  destination := 113969
  witness := ⟨#[1, 6, 2, 5, 0, 4, 3], #[4, 0, 2, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 257. -/
def maskMove257 : CheckedMaskMove where
  level := 5
  source := 1239321
  destination := 113969
  witness := ⟨#[1, 6, 3, 5, 0, 4, 2], #[4, 0, 6, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 258. -/
def maskMove258 : CheckedMaskMove where
  level := 5
  source := 1239441
  destination := 48561
  witness := ⟨#[5, 0, 3, 1, 6, 2, 4], #[1, 3, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 259. -/
def maskMove259 : CheckedMaskMove where
  level := 5
  source := 1239441
  destination := 48561
  witness := ⟨#[5, 0, 4, 1, 6, 2, 3], #[1, 3, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 260. -/
def maskMove260 : CheckedMaskMove where
  level := 5
  source := 1239813
  destination := 40572
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 261. -/
def maskMove261 : CheckedMaskMove where
  level := 5
  source := 1239813
  destination := 40572
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 262. -/
def maskMove262 : CheckedMaskMove where
  level := 5
  source := 1239813
  destination := 40572
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 263. -/
def maskMove263 : CheckedMaskMove where
  level := 5
  source := 1239813
  destination := 40572
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 264. -/
def maskMove264 : CheckedMaskMove where
  level := 5
  source := 1239817
  destination := 113969
  witness := ⟨#[6, 0, 2, 4, 1, 5, 3], #[1, 4, 2, 6, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 265. -/
def maskMove265 : CheckedMaskMove where
  level := 5
  source := 1239817
  destination := 113969
  witness := ⟨#[6, 0, 3, 4, 1, 5, 2], #[1, 4, 6, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 266. -/
def maskMove266 : CheckedMaskMove where
  level := 5
  source := 1239817
  destination := 113969
  witness := ⟨#[6, 1, 2, 5, 0, 4, 3], #[4, 1, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 267. -/
def maskMove267 : CheckedMaskMove where
  level := 5
  source := 1239817
  destination := 113969
  witness := ⟨#[6, 1, 3, 5, 0, 4, 2], #[4, 1, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 268. -/
def maskMove268 : CheckedMaskMove where
  level := 5
  source := 1239937
  destination := 39673
  witness := ⟨#[6, 0, 2, 1, 5, 4, 3], #[1, 3, 2, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 269. -/
def maskMove269 : CheckedMaskMove where
  level := 5
  source := 1239937
  destination := 39673
  witness := ⟨#[6, 0, 3, 1, 5, 4, 2], #[1, 3, 6, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 270. -/
def maskMove270 : CheckedMaskMove where
  level := 5
  source := 1243157
  destination := 44010
  witness := ⟨#[0, 6, 1, 2, 5, 4, 3], #[0, 2, 3, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 271. -/
def maskMove271 : CheckedMaskMove where
  level := 5
  source := 1243653
  destination := 44473
  witness := ⟨#[5, 2, 1, 0, 6, 3, 4], #[3, 2, 1, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 272. -/
def maskMove272 : CheckedMaskMove where
  level := 5
  source := 1243777
  destination := 44010
  witness := ⟨#[6, 0, 1, 2, 5, 4, 3], #[1, 2, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 273. -/
def maskMove273 : CheckedMaskMove where
  level := 5
  source := 1289493
  destination := 15805
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 274. -/
def maskMove274 : CheckedMaskMove where
  level := 5
  source := 1289493
  destination := 15805
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 275. -/
def maskMove275 : CheckedMaskMove where
  level := 5
  source := 1289509
  destination := 44478
  witness := ⟨#[4, 1, 5, 0, 6, 2, 3], #[3, 1, 5, 6, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 276. -/
def maskMove276 : CheckedMaskMove where
  level := 5
  source := 1289513
  destination := 113977
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 277. -/
def maskMove277 : CheckedMaskMove where
  level := 5
  source := 1289513
  destination := 113977
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 278. -/
def maskMove278 : CheckedMaskMove where
  level := 5
  source := 1289989
  destination := 7934
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 279. -/
def maskMove279 : CheckedMaskMove where
  level := 5
  source := 1289989
  destination := 7934
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 280. -/
def maskMove280 : CheckedMaskMove where
  level := 5
  source := 1289993
  destination := 48757
  witness := ⟨#[4, 2, 6, 0, 3, 1, 5], #[3, 5, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 281. -/
def maskMove281 : CheckedMaskMove where
  level := 5
  source := 1290113
  destination := 7159
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 282. -/
def maskMove282 : CheckedMaskMove where
  level := 5
  source := 1304853
  destination := 48702
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 283. -/
def maskMove283 : CheckedMaskMove where
  level := 5
  source := 1304853
  destination := 48702
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 284. -/
def maskMove284 : CheckedMaskMove where
  level := 5
  source := 1304857
  destination := 375909
  witness := ⟨#[0, 6, 4, 2, 1, 3, 5], #[0, 4, 3, 5, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 285. -/
def maskMove285 : CheckedMaskMove where
  level := 5
  source := 1304857
  destination := 375909
  witness := ⟨#[0, 6, 5, 2, 1, 3, 4], #[0, 4, 3, 5, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 286. -/
def maskMove286 : CheckedMaskMove where
  level := 5
  source := 1304857
  destination := 375909
  witness := ⟨#[1, 6, 4, 3, 0, 2, 5], #[4, 0, 5, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 287. -/
def maskMove287 : CheckedMaskMove where
  level := 5
  source := 1304857
  destination := 375909
  witness := ⟨#[1, 6, 5, 3, 0, 2, 4], #[4, 0, 5, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 288. -/
def maskMove288 : CheckedMaskMove where
  level := 5
  source := 1304977
  destination := 48625
  witness := ⟨#[5, 0, 3, 1, 6, 2, 4], #[1, 3, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 289. -/
def maskMove289 : CheckedMaskMove where
  level := 5
  source := 1304977
  destination := 48625
  witness := ⟨#[5, 0, 4, 1, 6, 2, 3], #[1, 3, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 290. -/
def maskMove290 : CheckedMaskMove where
  level := 5
  source := 1305349
  destination := 40574
  witness := ⟨#[5, 1, 3, 0, 6, 2, 4], #[3, 1, 5, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 291. -/
def maskMove291 : CheckedMaskMove where
  level := 5
  source := 1305349
  destination := 40574
  witness := ⟨#[5, 1, 4, 0, 6, 2, 3], #[3, 1, 5, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 292. -/
def maskMove292 : CheckedMaskMove where
  level := 5
  source := 1305349
  destination := 40574
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 293. -/
def maskMove293 : CheckedMaskMove where
  level := 5
  source := 1305349
  destination := 40574
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 294. -/
def maskMove294 : CheckedMaskMove where
  level := 5
  source := 1305353
  destination := 375909
  witness := ⟨#[6, 0, 4, 2, 1, 3, 5], #[1, 4, 3, 5, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 295. -/
def maskMove295 : CheckedMaskMove where
  level := 5
  source := 1305353
  destination := 375909
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 296. -/
def maskMove296 : CheckedMaskMove where
  level := 5
  source := 1305353
  destination := 375909
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 297. -/
def maskMove297 : CheckedMaskMove where
  level := 5
  source := 1305353
  destination := 375909
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 298. -/
def maskMove298 : CheckedMaskMove where
  level := 5
  source := 1305473
  destination := 39923
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 299. -/
def maskMove299 : CheckedMaskMove where
  level := 5
  source := 1305473
  destination := 39923
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 300. -/
def maskMove300 : CheckedMaskMove where
  level := 5
  source := 1308693
  destination := 44463
  witness := ⟨#[2, 5, 1, 0, 6, 3, 4], #[3, 2, 0, 5, 6, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 301. -/
def maskMove301 : CheckedMaskMove where
  level := 5
  source := 1309189
  destination := 44477
  witness := ⟨#[5, 2, 1, 0, 6, 3, 4], #[3, 2, 1, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 302. -/
def maskMove302 : CheckedMaskMove where
  level := 5
  source := 1309313
  destination := 44463
  witness := ⟨#[5, 2, 1, 0, 6, 3, 4], #[3, 2, 1, 5, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 303. -/
def maskMove303 : CheckedMaskMove where
  level := 5
  source := 1355029
  destination := 15804
  witness := ⟨#[3, 1, 5, 2, 4, 0, 6], #[5, 1, 3, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 304. -/
def maskMove304 : CheckedMaskMove where
  level := 5
  source := 1355029
  destination := 15804
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 305. -/
def maskMove305 : CheckedMaskMove where
  level := 5
  source := 1355029
  destination := 15804
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 306. -/
def maskMove306 : CheckedMaskMove where
  level := 5
  source := 1355029
  destination := 15804
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 307. -/
def maskMove307 : CheckedMaskMove where
  level := 5
  source := 1355045
  destination := 48824
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 308. -/
def maskMove308 : CheckedMaskMove where
  level := 5
  source := 1355045
  destination := 48824
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 309. -/
def maskMove309 : CheckedMaskMove where
  level := 5
  source := 1355049
  destination := 48700
  witness := ⟨#[3, 4, 1, 6, 0, 5, 2], #[4, 2, 6, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 310. -/
def maskMove310 : CheckedMaskMove where
  level := 5
  source := 1355049
  destination := 48700
  witness := ⟨#[4, 3, 1, 6, 0, 5, 2], #[4, 2, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 311. -/
def maskMove311 : CheckedMaskMove where
  level := 5
  source := 1355525
  destination := 15797
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 312. -/
def maskMove312 : CheckedMaskMove where
  level := 5
  source := 1355525
  destination := 15797
  witness := ⟨#[5, 0, 4, 2, 3, 1, 6], #[1, 5, 3, 4, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 313. -/
def maskMove313 : CheckedMaskMove where
  level := 5
  source := 1355529
  destination := 44403
  witness := ⟨#[5, 0, 4, 3, 2, 1, 6], #[1, 5, 4, 3, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 314. -/
def maskMove314 : CheckedMaskMove where
  level := 5
  source := 1355529
  destination := 44403
  witness := ⟨#[6, 0, 3, 4, 1, 2, 5], #[1, 4, 5, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 315. -/
def maskMove315 : CheckedMaskMove where
  level := 5
  source := 1355649
  destination := 7095
  witness := ⟨#[6, 0, 4, 2, 3, 1, 5], #[1, 5, 3, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 316. -/
def maskMove316 : CheckedMaskMove where
  level := 5
  source := 1370389
  destination := 48820
  witness := ⟨#[0, 6, 2, 5, 1, 3, 4], #[0, 4, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 317. -/
def maskMove317 : CheckedMaskMove where
  level := 5
  source := 1370389
  destination := 48820
  witness := ⟨#[1, 6, 2, 5, 0, 3, 4], #[4, 0, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 318. -/
def maskMove318 : CheckedMaskMove where
  level := 5
  source := 1370393
  destination := 44470
  witness := ⟨#[2, 5, 1, 6, 0, 3, 4], #[4, 2, 0, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 319. -/
def maskMove319 : CheckedMaskMove where
  level := 5
  source := 1370513
  destination := 44474
  witness := ⟨#[6, 1, 2, 3, 4, 0, 5], #[5, 1, 2, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 320. -/
def maskMove320 : CheckedMaskMove where
  level := 5
  source := 1370885
  destination := 48756
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 321. -/
def maskMove321 : CheckedMaskMove where
  level := 5
  source := 1370889
  destination := 44470
  witness := ⟨#[5, 2, 1, 6, 0, 3, 4], #[4, 2, 1, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 322. -/
def maskMove322 : CheckedMaskMove where
  level := 5
  source := 1371009
  destination := 43885
  witness := ⟨#[6, 0, 2, 3, 4, 1, 5], #[1, 5, 2, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 323. -/
def maskMove323 : CheckedMaskMove where
  level := 5
  source := 1374229
  destination := 44010
  witness := ⟨#[0, 6, 1, 4, 3, 2, 5], #[0, 2, 5, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 324. -/
def maskMove324 : CheckedMaskMove where
  level := 5
  source := 1374725
  destination := 44473
  witness := ⟨#[2, 5, 1, 3, 4, 0, 6], #[5, 2, 0, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 325. -/
def maskMove325 : CheckedMaskMove where
  level := 5
  source := 1374849
  destination := 44010
  witness := ⟨#[6, 0, 1, 4, 3, 2, 5], #[1, 2, 5, 4, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 326. -/
def maskMove326 : CheckedMaskMove where
  level := 5
  source := 1420565
  destination := 15805
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 327. -/
def maskMove327 : CheckedMaskMove where
  level := 5
  source := 1420565
  destination := 15805
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 328. -/
def maskMove328 : CheckedMaskMove where
  level := 5
  source := 1420581
  destination := 48825
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 329. -/
def maskMove329 : CheckedMaskMove where
  level := 5
  source := 1420581
  destination := 48825
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 330. -/
def maskMove330 : CheckedMaskMove where
  level := 5
  source := 1420585
  destination := 113977
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 331. -/
def maskMove331 : CheckedMaskMove where
  level := 5
  source := 1420585
  destination := 113977
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 332. -/
def maskMove332 : CheckedMaskMove where
  level := 5
  source := 1421061
  destination := 15799
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 333. -/
def maskMove333 : CheckedMaskMove where
  level := 5
  source := 1421061
  destination := 15799
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 334. -/
def maskMove334 : CheckedMaskMove where
  level := 5
  source := 1421065
  destination := 44471
  witness := ⟨#[4, 1, 5, 2, 3, 0, 6], #[5, 1, 3, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 335. -/
def maskMove335 : CheckedMaskMove where
  level := 5
  source := 1421185
  destination := 7159
  witness := ⟨#[6, 0, 4, 2, 3, 1, 5], #[1, 5, 3, 4, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 336. -/
def maskMove336 : CheckedMaskMove where
  level := 5
  source := 1435925
  destination := 59069
  witness := ⟨#[5, 2, 3, 1, 6, 0, 4], #[5, 3, 1, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 337. -/
def maskMove337 : CheckedMaskMove where
  level := 5
  source := 1435925
  destination := 59069
  witness := ⟨#[6, 2, 3, 1, 5, 0, 4], #[5, 3, 1, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 338. -/
def maskMove338 : CheckedMaskMove where
  level := 5
  source := 1435929
  destination := 48695
  witness := ⟨#[3, 4, 1, 5, 2, 0, 6], #[5, 2, 4, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 339. -/
def maskMove339 : CheckedMaskMove where
  level := 5
  source := 1436049
  destination := 44478
  witness := ⟨#[6, 1, 2, 3, 4, 0, 5], #[5, 1, 2, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 340. -/
def maskMove340 : CheckedMaskMove where
  level := 5
  source := 1436421
  destination := 48758
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 341. -/
def maskMove341 : CheckedMaskMove where
  level := 5
  source := 1436425
  destination := 48695
  witness := ⟨#[4, 3, 1, 5, 2, 0, 6], #[5, 2, 4, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 342. -/
def maskMove342 : CheckedMaskMove where
  level := 5
  source := 1436545
  destination := 44013
  witness := ⟨#[6, 0, 2, 3, 4, 1, 5], #[1, 5, 2, 3, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 343. -/
def maskMove343 : CheckedMaskMove where
  level := 5
  source := 1439765
  destination := 44463
  witness := ⟨#[2, 5, 1, 3, 4, 0, 6], #[5, 2, 0, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 344. -/
def maskMove344 : CheckedMaskMove where
  level := 5
  source := 1440261
  destination := 44477
  witness := ⟨#[2, 5, 1, 3, 4, 0, 6], #[5, 2, 0, 3, 4, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 345. -/
def maskMove345 : CheckedMaskMove where
  level := 5
  source := 1440385
  destination := 44463
  witness := ⟨#[5, 2, 1, 3, 4, 0, 6], #[5, 2, 1, 3, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 346. -/
def maskMove346 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 347. -/
def maskMove347 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 348. -/
def maskMove348 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 349. -/
def maskMove349 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[4, 2, 6, 1, 5, 0, 3], #[5, 3, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 350. -/
def maskMove350 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 351. -/
def maskMove351 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 352. -/
def maskMove352 : CheckedMaskMove where
  level := 5
  source := 1486101
  destination := 16316
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 353. -/
def maskMove353 : CheckedMaskMove where
  level := 5
  source := 1486117
  destination := 48828
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 354. -/
def maskMove354 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[3, 4, 2, 5, 0, 6, 1], #[4, 6, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 355. -/
def maskMove355 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[3, 4, 2, 5, 1, 6, 0], #[6, 4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 356. -/
def maskMove356 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[3, 4, 2, 6, 0, 5, 1], #[4, 6, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 357. -/
def maskMove357 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[3, 4, 2, 6, 1, 5, 0], #[6, 4, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 358. -/
def maskMove358 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[4, 3, 2, 5, 0, 6, 1], #[4, 6, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 359. -/
def maskMove359 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[4, 3, 2, 5, 1, 6, 0], #[6, 4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 360. -/
def maskMove360 : CheckedMaskMove where
  level := 5
  source := 1486121
  destination := 59324
  witness := ⟨#[4, 3, 2, 6, 0, 5, 1], #[4, 6, 2, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 361. -/
def maskMove361 : CheckedMaskMove where
  level := 5
  source := 1486597
  destination := 15868
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 362. -/
def maskMove362 : CheckedMaskMove where
  level := 5
  source := 1486597
  destination := 15868
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 363. -/
def maskMove363 : CheckedMaskMove where
  level := 5
  source := 1486597
  destination := 15868
  witness := ⟨#[6, 1, 5, 0, 3, 2, 4], #[3, 1, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 364. -/
def maskMove364 : CheckedMaskMove where
  level := 5
  source := 1486597
  destination := 15868
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 365. -/
def maskMove365 : CheckedMaskMove where
  level := 5
  source := 1486601
  destination := 48822
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 366. -/
def maskMove366 : CheckedMaskMove where
  level := 5
  source := 1486721
  destination := 15279
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 367. -/
def maskMove367 : CheckedMaskMove where
  level := 5
  source := 1486721
  destination := 15279
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 368. -/
def maskMove368 : CheckedMaskMove where
  level := 5
  source := 1486721
  destination := 15279
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 369. -/
def maskMove369 : CheckedMaskMove where
  level := 5
  source := 1486721
  destination := 15279
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 370. -/
def maskMove370 : CheckedMaskMove where
  level := 5
  source := 1501461
  destination := 59324
  witness := ⟨#[5, 2, 3, 0, 6, 1, 4], #[3, 5, 1, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 371. -/
def maskMove371 : CheckedMaskMove where
  level := 5
  source := 1501461
  destination := 59324
  witness := ⟨#[5, 2, 3, 1, 6, 0, 4], #[5, 3, 1, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 372. -/
def maskMove372 : CheckedMaskMove where
  level := 5
  source := 1501461
  destination := 59324
  witness := ⟨#[5, 2, 4, 1, 6, 0, 3], #[5, 3, 1, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 373. -/
def maskMove373 : CheckedMaskMove where
  level := 5
  source := 1501461
  destination := 59324
  witness := ⟨#[6, 2, 3, 0, 5, 1, 4], #[3, 5, 1, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 374. -/
def maskMove374 : CheckedMaskMove where
  level := 5
  source := 1501461
  destination := 59324
  witness := ⟨#[6, 2, 3, 1, 5, 0, 4], #[5, 3, 1, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 375. -/
def maskMove375 : CheckedMaskMove where
  level := 5
  source := 1501461
  destination := 59324
  witness := ⟨#[6, 2, 4, 1, 5, 0, 3], #[5, 3, 1, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 376. -/
def maskMove376 : CheckedMaskMove where
  level := 5
  source := 1501465
  destination := 113977
  witness := ⟨#[1, 6, 2, 5, 0, 4, 3], #[4, 0, 2, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 377. -/
def maskMove377 : CheckedMaskMove where
  level := 5
  source := 1501465
  destination := 113977
  witness := ⟨#[1, 6, 3, 5, 0, 4, 2], #[4, 0, 6, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 378. -/
def maskMove378 : CheckedMaskMove where
  level := 5
  source := 1501585
  destination := 48764
  witness := ⟨#[6, 1, 3, 2, 5, 0, 4], #[5, 1, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 379. -/
def maskMove379 : CheckedMaskMove where
  level := 5
  source := 1501585
  destination := 48764
  witness := ⟨#[6, 1, 4, 2, 5, 0, 3], #[5, 1, 3, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 380. -/
def maskMove380 : CheckedMaskMove where
  level := 5
  source := 1501957
  destination := 48764
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 381. -/
def maskMove381 : CheckedMaskMove where
  level := 5
  source := 1501957
  destination := 48764
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 382. -/
def maskMove382 : CheckedMaskMove where
  level := 5
  source := 1501961
  destination := 113977
  witness := ⟨#[6, 1, 2, 5, 0, 4, 3], #[4, 1, 2, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 383. -/
def maskMove383 : CheckedMaskMove where
  level := 5
  source := 1501961
  destination := 113977
  witness := ⟨#[6, 1, 3, 5, 0, 4, 2], #[4, 1, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0002
end

/- EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003 -/
section
namespace EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003


/-- The checked mask and mark relabeling witness at position 384. -/
def maskMove384 : CheckedMaskMove where
  level := 5
  source := 1502081
  destination := 48051
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 385. -/
def maskMove385 : CheckedMaskMove where
  level := 5
  source := 1502081
  destination := 48051
  witness := ⟨#[6, 0, 3, 2, 5, 1, 4], #[1, 5, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 386. -/
def maskMove386 : CheckedMaskMove where
  level := 5
  source := 1502081
  destination := 48051
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 387. -/
def maskMove387 : CheckedMaskMove where
  level := 5
  source := 1502081
  destination := 48051
  witness := ⟨#[6, 0, 4, 2, 5, 1, 3], #[1, 5, 3, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 388. -/
def maskMove388 : CheckedMaskMove where
  level := 5
  source := 1505301
  destination := 59126
  witness := ⟨#[3, 4, 2, 0, 5, 1, 6], #[3, 5, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 389. -/
def maskMove389 : CheckedMaskMove where
  level := 5
  source := 1505301
  destination := 59126
  witness := ⟨#[3, 4, 2, 0, 6, 1, 5], #[3, 5, 2, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 390. -/
def maskMove390 : CheckedMaskMove where
  level := 5
  source := 1505301
  destination := 59126
  witness := ⟨#[3, 4, 2, 1, 5, 0, 6], #[5, 3, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 391. -/
def maskMove391 : CheckedMaskMove where
  level := 5
  source := 1505301
  destination := 59126
  witness := ⟨#[3, 4, 2, 1, 6, 0, 5], #[5, 3, 2, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 392. -/
def maskMove392 : CheckedMaskMove where
  level := 5
  source := 1505797
  destination := 59130
  witness := ⟨#[3, 4, 2, 1, 5, 0, 6], #[5, 3, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 393. -/
def maskMove393 : CheckedMaskMove where
  level := 5
  source := 1505797
  destination := 59130
  witness := ⟨#[3, 4, 2, 1, 6, 0, 5], #[5, 3, 2, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 394. -/
def maskMove394 : CheckedMaskMove where
  level := 5
  source := 1505797
  destination := 59130
  witness := ⟨#[4, 3, 2, 0, 5, 1, 6], #[3, 5, 2, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 395. -/
def maskMove395 : CheckedMaskMove where
  level := 5
  source := 1505797
  destination := 59130
  witness := ⟨#[4, 3, 2, 0, 6, 1, 5], #[3, 5, 2, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 396. -/
def maskMove396 : CheckedMaskMove where
  level := 5
  source := 1505921
  destination := 59126
  witness := ⟨#[4, 3, 2, 0, 5, 1, 6], #[3, 5, 2, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 397. -/
def maskMove397 : CheckedMaskMove where
  level := 5
  source := 1505921
  destination := 59126
  witness := ⟨#[4, 3, 2, 0, 6, 1, 5], #[3, 5, 2, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 398. -/
def maskMove398 : CheckedMaskMove where
  level := 5
  source := 1505921
  destination := 59126
  witness := ⟨#[4, 3, 2, 1, 5, 0, 6], #[5, 3, 2, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 399. -/
def maskMove399 : CheckedMaskMove where
  level := 5
  source := 1505921
  destination := 59126
  witness := ⟨#[4, 3, 2, 1, 6, 0, 5], #[5, 3, 2, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 400. -/
def maskMove400 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 401. -/
def maskMove401 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 402. -/
def maskMove402 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 403. -/
def maskMove403 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[4, 2, 6, 1, 5, 0, 3], #[5, 3, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 404. -/
def maskMove404 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 405. -/
def maskMove405 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 406. -/
def maskMove406 : CheckedMaskMove where
  level := 5
  source := 1551637
  destination := 16317
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 407. -/
def maskMove407 : CheckedMaskMove where
  level := 5
  source := 1551653
  destination := 48829
  witness := ⟨#[4, 2, 6, 0, 5, 1, 3], #[3, 5, 1, 6, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 408. -/
def maskMove408 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[2, 3, 6, 0, 4, 1, 5], #[3, 5, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 409. -/
def maskMove409 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[2, 3, 6, 0, 5, 1, 4], #[3, 5, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 410. -/
def maskMove410 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[2, 3, 6, 1, 4, 0, 5], #[5, 3, 0, 1, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 411. -/
def maskMove411 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[2, 3, 6, 1, 5, 0, 4], #[5, 3, 0, 1, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 412. -/
def maskMove412 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[3, 2, 6, 0, 4, 1, 5], #[3, 5, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 413. -/
def maskMove413 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[3, 2, 6, 0, 5, 1, 4], #[3, 5, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 414. -/
def maskMove414 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[3, 2, 6, 1, 4, 0, 5], #[5, 3, 1, 0, 4, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 415. -/
def maskMove415 : CheckedMaskMove where
  level := 5
  source := 1551657
  destination := 114489
  witness := ⟨#[3, 2, 6, 1, 5, 0, 4], #[5, 3, 1, 0, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 416. -/
def maskMove416 : CheckedMaskMove where
  level := 5
  source := 1552133
  destination := 15869
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 417. -/
def maskMove417 : CheckedMaskMove where
  level := 5
  source := 1552133
  destination := 15869
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 418. -/
def maskMove418 : CheckedMaskMove where
  level := 5
  source := 1552137
  destination := 48823
  witness := ⟨#[4, 2, 6, 1, 3, 0, 5], #[5, 3, 1, 4, 0, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 419. -/
def maskMove419 : CheckedMaskMove where
  level := 5
  source := 1552257
  destination := 15343
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 420. -/
def maskMove420 : CheckedMaskMove where
  level := 5
  source := 1552257
  destination := 15343
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 421. -/
def maskMove421 : CheckedMaskMove where
  level := 5
  source := 1552257
  destination := 15343
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 422. -/
def maskMove422 : CheckedMaskMove where
  level := 5
  source := 1552257
  destination := 15343
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 423. -/
def maskMove423 : CheckedMaskMove where
  level := 5
  source := 1566997
  destination := 59325
  witness := ⟨#[5, 2, 3, 0, 6, 1, 4], #[3, 5, 1, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 424. -/
def maskMove424 : CheckedMaskMove where
  level := 5
  source := 1566997
  destination := 59325
  witness := ⟨#[5, 2, 3, 1, 6, 0, 4], #[5, 3, 1, 2, 6, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 425. -/
def maskMove425 : CheckedMaskMove where
  level := 5
  source := 1566997
  destination := 59325
  witness := ⟨#[5, 2, 4, 1, 6, 0, 3], #[5, 3, 1, 6, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 426. -/
def maskMove426 : CheckedMaskMove where
  level := 5
  source := 1566997
  destination := 59325
  witness := ⟨#[6, 2, 3, 0, 5, 1, 4], #[3, 5, 1, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 427. -/
def maskMove427 : CheckedMaskMove where
  level := 5
  source := 1566997
  destination := 59325
  witness := ⟨#[6, 2, 3, 1, 5, 0, 4], #[5, 3, 1, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 428. -/
def maskMove428 : CheckedMaskMove where
  level := 5
  source := 1566997
  destination := 59325
  witness := ⟨#[6, 2, 4, 1, 5, 0, 3], #[5, 3, 1, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 429. -/
def maskMove429 : CheckedMaskMove where
  level := 5
  source := 1567001
  destination := 375911
  witness := ⟨#[1, 6, 4, 3, 0, 2, 5], #[4, 0, 5, 3, 2, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 430. -/
def maskMove430 : CheckedMaskMove where
  level := 5
  source := 1567001
  destination := 375911
  witness := ⟨#[1, 6, 5, 3, 0, 2, 4], #[4, 0, 5, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 431. -/
def maskMove431 : CheckedMaskMove where
  level := 5
  source := 1567121
  destination := 48766
  witness := ⟨#[6, 1, 3, 2, 5, 0, 4], #[5, 1, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 432. -/
def maskMove432 : CheckedMaskMove where
  level := 5
  source := 1567121
  destination := 48766
  witness := ⟨#[6, 1, 4, 2, 5, 0, 3], #[5, 1, 3, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 433. -/
def maskMove433 : CheckedMaskMove where
  level := 5
  source := 1567493
  destination := 48766
  witness := ⟨#[6, 1, 3, 0, 5, 2, 4], #[3, 1, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 434. -/
def maskMove434 : CheckedMaskMove where
  level := 5
  source := 1567493
  destination := 48766
  witness := ⟨#[6, 1, 4, 0, 5, 2, 3], #[3, 1, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 435. -/
def maskMove435 : CheckedMaskMove where
  level := 5
  source := 1567497
  destination := 375911
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 436. -/
def maskMove436 : CheckedMaskMove where
  level := 5
  source := 1567497
  destination := 375911
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 437. -/
def maskMove437 : CheckedMaskMove where
  level := 5
  source := 1567617
  destination := 48115
  witness := ⟨#[6, 0, 3, 1, 5, 2, 4], #[1, 3, 5, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 438. -/
def maskMove438 : CheckedMaskMove where
  level := 5
  source := 1567617
  destination := 48115
  witness := ⟨#[6, 0, 3, 2, 5, 1, 4], #[1, 5, 3, 2, 6, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 439. -/
def maskMove439 : CheckedMaskMove where
  level := 5
  source := 1567617
  destination := 48115
  witness := ⟨#[6, 0, 4, 1, 5, 2, 3], #[1, 3, 5, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 440. -/
def maskMove440 : CheckedMaskMove where
  level := 5
  source := 1567617
  destination := 48115
  witness := ⟨#[6, 0, 4, 2, 5, 1, 3], #[1, 5, 3, 6, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 441. -/
def maskMove441 : CheckedMaskMove where
  level := 5
  source := 1570837
  destination := 59127
  witness := ⟨#[3, 4, 2, 0, 5, 1, 6], #[3, 5, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 442. -/
def maskMove442 : CheckedMaskMove where
  level := 5
  source := 1570837
  destination := 59127
  witness := ⟨#[3, 4, 2, 0, 6, 1, 5], #[3, 5, 2, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 443. -/
def maskMove443 : CheckedMaskMove where
  level := 5
  source := 1570837
  destination := 59127
  witness := ⟨#[3, 4, 2, 1, 5, 0, 6], #[5, 3, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 444. -/
def maskMove444 : CheckedMaskMove where
  level := 5
  source := 1570837
  destination := 59127
  witness := ⟨#[3, 4, 2, 1, 6, 0, 5], #[5, 3, 2, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 445. -/
def maskMove445 : CheckedMaskMove where
  level := 5
  source := 1571333
  destination := 59131
  witness := ⟨#[3, 4, 2, 1, 5, 0, 6], #[5, 3, 2, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 446. -/
def maskMove446 : CheckedMaskMove where
  level := 5
  source := 1571333
  destination := 59131
  witness := ⟨#[3, 4, 2, 1, 6, 0, 5], #[5, 3, 2, 0, 1, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 447. -/
def maskMove447 : CheckedMaskMove where
  level := 5
  source := 1571333
  destination := 59131
  witness := ⟨#[4, 3, 2, 0, 5, 1, 6], #[3, 5, 2, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 448. -/
def maskMove448 : CheckedMaskMove where
  level := 5
  source := 1571333
  destination := 59131
  witness := ⟨#[4, 3, 2, 0, 6, 1, 5], #[3, 5, 2, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 449. -/
def maskMove449 : CheckedMaskMove where
  level := 5
  source := 1571457
  destination := 59127
  witness := ⟨#[4, 3, 2, 0, 5, 1, 6], #[3, 5, 2, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 450. -/
def maskMove450 : CheckedMaskMove where
  level := 5
  source := 1571457
  destination := 59127
  witness := ⟨#[4, 3, 2, 0, 6, 1, 5], #[3, 5, 2, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 451. -/
def maskMove451 : CheckedMaskMove where
  level := 5
  source := 1571457
  destination := 59127
  witness := ⟨#[4, 3, 2, 1, 5, 0, 6], #[5, 3, 2, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 452. -/
def maskMove452 : CheckedMaskMove where
  level := 5
  source := 1571457
  destination := 59127
  witness := ⟨#[4, 3, 2, 1, 6, 0, 5], #[5, 3, 2, 1, 0, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 453. -/
def maskMove453 : CheckedMaskMove where
  level := 5
  source := 1617173
  destination := 48824
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 454. -/
def maskMove454 : CheckedMaskMove where
  level := 5
  source := 1617173
  destination := 48824
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 455. -/
def maskMove455 : CheckedMaskMove where
  level := 5
  source := 1617189
  destination := 59066
  witness := ⟨#[5, 2, 3, 1, 6, 4, 0], #[6, 3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 456. -/
def maskMove456 : CheckedMaskMove where
  level := 5
  source := 1617189
  destination := 59066
  witness := ⟨#[6, 2, 3, 1, 5, 4, 0], #[6, 3, 1, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 457. -/
def maskMove457 : CheckedMaskMove where
  level := 5
  source := 1617193
  destination := 48624
  witness := ⟨#[3, 4, 0, 5, 2, 6, 1], #[2, 6, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 458. -/
def maskMove458 : CheckedMaskMove where
  level := 5
  source := 1617193
  destination := 48624
  witness := ⟨#[3, 4, 0, 6, 1, 5, 2], #[2, 4, 6, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 459. -/
def maskMove459 : CheckedMaskMove where
  level := 5
  source := 1617193
  destination := 48624
  witness := ⟨#[4, 3, 0, 5, 2, 6, 1], #[2, 6, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 460. -/
def maskMove460 : CheckedMaskMove where
  level := 5
  source := 1617193
  destination := 48624
  witness := ⟨#[4, 3, 0, 6, 1, 5, 2], #[2, 4, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 461. -/
def maskMove461 : CheckedMaskMove where
  level := 5
  source := 1617669
  destination := 44536
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 462. -/
def maskMove462 : CheckedMaskMove where
  level := 5
  source := 1617673
  destination := 44473
  witness := ⟨#[6, 1, 2, 5, 0, 3, 4], #[4, 1, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 463. -/
def maskMove463 : CheckedMaskMove where
  level := 5
  source := 1617793
  destination := 43823
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 464. -/
def maskMove464 : CheckedMaskMove where
  level := 5
  source := 1617793
  destination := 43823
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 465. -/
def maskMove465 : CheckedMaskMove where
  level := 5
  source := 1632533
  destination := 48824
  witness := ⟨#[0, 6, 2, 5, 1, 4, 3], #[0, 4, 2, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 466. -/
def maskMove466 : CheckedMaskMove where
  level := 5
  source := 1632533
  destination := 48824
  witness := ⟨#[1, 6, 2, 5, 0, 3, 4], #[4, 0, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 467. -/
def maskMove467 : CheckedMaskMove where
  level := 5
  source := 1632537
  destination := 44474
  witness := ⟨#[2, 5, 1, 6, 0, 3, 4], #[4, 2, 0, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 468. -/
def maskMove468 : CheckedMaskMove where
  level := 5
  source := 1632657
  destination := 111988
  witness := ⟨#[6, 0, 2, 5, 3, 1, 4], #[1, 5, 2, 4, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 469. -/
def maskMove469 : CheckedMaskMove where
  level := 5
  source := 1632657
  destination := 111988
  witness := ⟨#[6, 0, 4, 3, 5, 1, 2], #[1, 5, 6, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 470. -/
def maskMove470 : CheckedMaskMove where
  level := 5
  source := 1632657
  destination := 111988
  witness := ⟨#[6, 1, 3, 4, 2, 0, 5], #[5, 1, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 471. -/
def maskMove471 : CheckedMaskMove where
  level := 5
  source := 1632657
  destination := 111988
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 472. -/
def maskMove472 : CheckedMaskMove where
  level := 5
  source := 1633029
  destination := 48824
  witness := ⟨#[6, 0, 3, 1, 5, 4, 2], #[1, 3, 6, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 473. -/
def maskMove473 : CheckedMaskMove where
  level := 5
  source := 1633029
  destination := 48824
  witness := ⟨#[6, 1, 4, 0, 5, 3, 2], #[3, 1, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 474. -/
def maskMove474 : CheckedMaskMove where
  level := 5
  source := 1633033
  destination := 44474
  witness := ⟨#[5, 2, 1, 6, 0, 3, 4], #[4, 2, 1, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 475. -/
def maskMove475 : CheckedMaskMove where
  level := 5
  source := 1633153
  destination := 43900
  witness := ⟨#[6, 0, 1, 4, 3, 5, 2], #[1, 2, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 476. -/
def maskMove476 : CheckedMaskMove where
  level := 5
  source := 1633153
  destination := 43900
  witness := ⟨#[6, 0, 2, 3, 4, 5, 1], #[1, 6, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 477. -/
def maskMove477 : CheckedMaskMove where
  level := 5
  source := 1636373
  destination := 44024
  witness := ⟨#[0, 6, 1, 4, 3, 5, 2], #[0, 2, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 478. -/
def maskMove478 : CheckedMaskMove where
  level := 5
  source := 1636373
  destination := 44024
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 479. -/
def maskMove479 : CheckedMaskMove where
  level := 5
  source := 1636869
  destination := 113970
  witness := ⟨#[1, 6, 2, 4, 3, 0, 5], #[5, 0, 2, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 480. -/
def maskMove480 : CheckedMaskMove where
  level := 5
  source := 1636869
  destination := 113970
  witness := ⟨#[6, 1, 2, 0, 5, 4, 3], #[3, 1, 2, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 481. -/
def maskMove481 : CheckedMaskMove where
  level := 5
  source := 1636993
  destination := 44024
  witness := ⟨#[6, 0, 1, 4, 3, 5, 2], #[1, 2, 6, 4, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 482. -/
def maskMove482 : CheckedMaskMove where
  level := 5
  source := 1636993
  destination := 44024
  witness := ⟨#[6, 0, 1, 5, 2, 4, 3], #[1, 2, 4, 6, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 483. -/
def maskMove483 : CheckedMaskMove where
  level := 5
  source := 1682709
  destination := 48825
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 484. -/
def maskMove484 : CheckedMaskMove where
  level := 5
  source := 1682709
  destination := 48825
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 485. -/
def maskMove485 : CheckedMaskMove where
  level := 5
  source := 1682725
  destination := 59132
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 486. -/
def maskMove486 : CheckedMaskMove where
  level := 5
  source := 1682725
  destination := 59132
  witness := ⟨#[6, 2, 4, 0, 5, 3, 1], #[3, 6, 1, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 487. -/
def maskMove487 : CheckedMaskMove where
  level := 5
  source := 1682729
  destination := 375909
  witness := ⟨#[4, 5, 6, 0, 3, 1, 2], #[3, 5, 6, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 488. -/
def maskMove488 : CheckedMaskMove where
  level := 5
  source := 1682729
  destination := 375909
  witness := ⟨#[4, 5, 6, 1, 2, 0, 3], #[5, 3, 4, 6, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 489. -/
def maskMove489 : CheckedMaskMove where
  level := 5
  source := 1682729
  destination := 375909
  witness := ⟨#[5, 4, 6, 0, 3, 1, 2], #[3, 5, 6, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 490. -/
def maskMove490 : CheckedMaskMove where
  level := 5
  source := 1682729
  destination := 375909
  witness := ⟨#[5, 4, 6, 1, 2, 0, 3], #[5, 3, 4, 6, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 491. -/
def maskMove491 : CheckedMaskMove where
  level := 5
  source := 1683205
  destination := 44538
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 492. -/
def maskMove492 : CheckedMaskMove where
  level := 5
  source := 1683209
  destination := 48757
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 493. -/
def maskMove493 : CheckedMaskMove where
  level := 5
  source := 1683329
  destination := 43887
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 494. -/
def maskMove494 : CheckedMaskMove where
  level := 5
  source := 1683329
  destination := 43887
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 495. -/
def maskMove495 : CheckedMaskMove where
  level := 5
  source := 1698069
  destination := 114040
  witness := ⟨#[1, 6, 3, 4, 0, 2, 5], #[4, 0, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 496. -/
def maskMove496 : CheckedMaskMove where
  level := 5
  source := 1698073
  destination := 59132
  witness := ⟨#[3, 4, 2, 5, 0, 1, 6], #[4, 5, 2, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 497. -/
def maskMove497 : CheckedMaskMove where
  level := 5
  source := 1698073
  destination := 59132
  witness := ⟨#[3, 4, 2, 6, 0, 1, 5], #[4, 5, 2, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 498. -/
def maskMove498 : CheckedMaskMove where
  level := 5
  source := 1698193
  destination := 111990
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 499. -/
def maskMove499 : CheckedMaskMove where
  level := 5
  source := 1698565
  destination := 48828
  witness := ⟨#[6, 1, 4, 0, 5, 3, 2], #[3, 1, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 500. -/
def maskMove500 : CheckedMaskMove where
  level := 5
  source := 1698569
  destination := 59132
  witness := ⟨#[4, 3, 2, 5, 0, 1, 6], #[4, 5, 2, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 501. -/
def maskMove501 : CheckedMaskMove where
  level := 5
  source := 1698569
  destination := 59132
  witness := ⟨#[4, 3, 2, 6, 0, 1, 5], #[4, 5, 2, 1, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 502. -/
def maskMove502 : CheckedMaskMove where
  level := 5
  source := 1698689
  destination := 48053
  witness := ⟨#[6, 0, 4, 1, 5, 3, 2], #[1, 3, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 503. -/
def maskMove503 : CheckedMaskMove where
  level := 5
  source := 1701909
  destination := 111594
  witness := ⟨#[0, 6, 1, 2, 5, 4, 3], #[0, 2, 3, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 504. -/
def maskMove504 : CheckedMaskMove where
  level := 5
  source := 1701909
  destination := 111594
  witness := ⟨#[0, 6, 1, 4, 3, 2, 5], #[0, 2, 5, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 505. -/
def maskMove505 : CheckedMaskMove where
  level := 5
  source := 1702405
  destination := 113978
  witness := ⟨#[1, 6, 2, 4, 3, 0, 5], #[5, 0, 2, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 506. -/
def maskMove506 : CheckedMaskMove where
  level := 5
  source := 1702405
  destination := 113978
  witness := ⟨#[6, 1, 2, 0, 5, 4, 3], #[3, 1, 2, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 507. -/
def maskMove507 : CheckedMaskMove where
  level := 5
  source := 1702529
  destination := 111594
  witness := ⟨#[6, 0, 1, 2, 5, 4, 3], #[1, 2, 3, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 508. -/
def maskMove508 : CheckedMaskMove where
  level := 5
  source := 1702529
  destination := 111594
  witness := ⟨#[6, 0, 1, 4, 3, 2, 5], #[1, 2, 5, 4, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 509. -/
def maskMove509 : CheckedMaskMove where
  level := 5
  source := 1748245
  destination := 48828
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 510. -/
def maskMove510 : CheckedMaskMove where
  level := 5
  source := 1748261
  destination := 59067
  witness := ⟨#[5, 2, 3, 1, 6, 4, 0], #[6, 3, 1, 2, 5, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 511. -/
def maskMove511 : CheckedMaskMove where
  level := 5
  source := 1748261
  destination := 59067
  witness := ⟨#[6, 2, 3, 1, 5, 4, 0], #[6, 3, 1, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0003
end

/- EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004 -/
section
namespace EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004


/-- The checked mask and mark relabeling witness at position 512. -/
def maskMove512 : CheckedMaskMove where
  level := 5
  source := 1748265
  destination := 48702
  witness := ⟨#[3, 4, 1, 5, 2, 6, 0], #[6, 2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 513. -/
def maskMove513 : CheckedMaskMove where
  level := 5
  source := 1748265
  destination := 48702
  witness := ⟨#[4, 3, 1, 5, 2, 6, 0], #[6, 2, 4, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 514. -/
def maskMove514 : CheckedMaskMove where
  level := 5
  source := 1748741
  destination := 44540
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 515. -/
def maskMove515 : CheckedMaskMove where
  level := 5
  source := 1748745
  destination := 111981
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 516. -/
def maskMove516 : CheckedMaskMove where
  level := 5
  source := 1748745
  destination := 111981
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 517. -/
def maskMove517 : CheckedMaskMove where
  level := 5
  source := 1748865
  destination := 43895
  witness := ⟨#[6, 0, 4, 1, 5, 3, 2], #[1, 3, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 518. -/
def maskMove518 : CheckedMaskMove where
  level := 5
  source := 1763605
  destination := 114040
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 519. -/
def maskMove519 : CheckedMaskMove where
  level := 5
  source := 1763609
  destination := 113971
  witness := ⟨#[1, 6, 3, 5, 0, 4, 2], #[4, 0, 6, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 520. -/
def maskMove520 : CheckedMaskMove where
  level := 5
  source := 1763729
  destination := 114036
  witness := ⟨#[6, 0, 4, 3, 5, 1, 2], #[1, 5, 6, 3, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 521. -/
def maskMove521 : CheckedMaskMove where
  level := 5
  source := 1763729
  destination := 114036
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 522. -/
def maskMove522 : CheckedMaskMove where
  level := 5
  source := 1764101
  destination := 48826
  witness := ⟨#[6, 1, 4, 0, 5, 3, 2], #[3, 1, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 523. -/
def maskMove523 : CheckedMaskMove where
  level := 5
  source := 1764105
  destination := 113971
  witness := ⟨#[6, 1, 3, 5, 0, 4, 2], #[4, 1, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 524. -/
def maskMove524 : CheckedMaskMove where
  level := 5
  source := 1764225
  destination := 44026
  witness := ⟨#[6, 0, 3, 2, 5, 4, 1], #[1, 6, 3, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 525. -/
def maskMove525 : CheckedMaskMove where
  level := 5
  source := 1767445
  destination := 48116
  witness := ⟨#[0, 6, 1, 3, 4, 5, 2], #[0, 2, 6, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 526. -/
def maskMove526 : CheckedMaskMove where
  level := 5
  source := 1767445
  destination := 48116
  witness := ⟨#[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 4, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 527. -/
def maskMove527 : CheckedMaskMove where
  level := 5
  source := 1767941
  destination := 113974
  witness := ⟨#[6, 1, 2, 0, 5, 4, 3], #[3, 1, 2, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 528. -/
def maskMove528 : CheckedMaskMove where
  level := 5
  source := 1767941
  destination := 113974
  witness := ⟨#[6, 1, 3, 0, 5, 4, 2], #[3, 1, 6, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 529. -/
def maskMove529 : CheckedMaskMove where
  level := 5
  source := 1768065
  destination := 48116
  witness := ⟨#[6, 0, 1, 3, 4, 5, 2], #[1, 2, 6, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 530. -/
def maskMove530 : CheckedMaskMove where
  level := 5
  source := 1768065
  destination := 48116
  witness := ⟨#[6, 0, 2, 3, 4, 5, 1], #[1, 6, 2, 3, 4, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 531. -/
def maskMove531 : CheckedMaskMove where
  level := 5
  source := 1813781
  destination := 48829
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 532. -/
def maskMove532 : CheckedMaskMove where
  level := 5
  source := 1813797
  destination := 59133
  witness := ⟨#[5, 2, 4, 0, 6, 3, 1], #[3, 6, 1, 5, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 533. -/
def maskMove533 : CheckedMaskMove where
  level := 5
  source := 1813797
  destination := 59133
  witness := ⟨#[6, 2, 4, 0, 5, 3, 1], #[3, 6, 1, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 534. -/
def maskMove534 : CheckedMaskMove where
  level := 5
  source := 1813801
  destination := 375911
  witness := ⟨#[4, 5, 6, 0, 3, 1, 2], #[3, 5, 6, 4, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 535. -/
def maskMove535 : CheckedMaskMove where
  level := 5
  source := 1813801
  destination := 375911
  witness := ⟨#[5, 4, 6, 0, 3, 1, 2], #[3, 5, 6, 4, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 536. -/
def maskMove536 : CheckedMaskMove where
  level := 5
  source := 1814277
  destination := 44542
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 537. -/
def maskMove537 : CheckedMaskMove where
  level := 5
  source := 1814281
  destination := 114029
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 538. -/
def maskMove538 : CheckedMaskMove where
  level := 5
  source := 1814281
  destination := 114029
  witness := ⟨#[5, 3, 6, 1, 2, 0, 4], #[5, 3, 4, 1, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 539. -/
def maskMove539 : CheckedMaskMove where
  level := 5
  source := 1814281
  destination := 114029
  witness := ⟨#[6, 0, 5, 2, 1, 3, 4], #[1, 4, 3, 5, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 540. -/
def maskMove540 : CheckedMaskMove where
  level := 5
  source := 1814281
  destination := 114029
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 541. -/
def maskMove541 : CheckedMaskMove where
  level := 5
  source := 1814401
  destination := 44015
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 542. -/
def maskMove542 : CheckedMaskMove where
  level := 5
  source := 1829141
  destination := 120443
  witness := ⟨#[4, 3, 6, 0, 5, 2, 1], #[3, 6, 5, 1, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 543. -/
def maskMove543 : CheckedMaskMove where
  level := 5
  source := 1829141
  destination := 120443
  witness := ⟨#[5, 3, 6, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 544. -/
def maskMove544 : CheckedMaskMove where
  level := 5
  source := 1829145
  destination := 375917
  witness := ⟨#[1, 6, 5, 3, 0, 2, 4], #[4, 0, 5, 3, 6, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 545. -/
def maskMove545 : CheckedMaskMove where
  level := 5
  source := 1829145
  destination := 375917
  witness := ⟨#[1, 6, 5, 4, 0, 2, 3], #[4, 0, 5, 6, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 546. -/
def maskMove546 : CheckedMaskMove where
  level := 5
  source := 1829265
  destination := 114038
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 547. -/
def maskMove547 : CheckedMaskMove where
  level := 5
  source := 1829637
  destination := 48830
  witness := ⟨#[6, 1, 4, 0, 5, 3, 2], #[3, 1, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 548. -/
def maskMove548 : CheckedMaskMove where
  level := 5
  source := 1829641
  destination := 375917
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 549. -/
def maskMove549 : CheckedMaskMove where
  level := 5
  source := 1829641
  destination := 375917
  witness := ⟨#[6, 1, 5, 4, 0, 2, 3], #[4, 1, 5, 6, 3, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 550. -/
def maskMove550 : CheckedMaskMove where
  level := 5
  source := 1829761
  destination := 48117
  witness := ⟨#[6, 0, 4, 1, 5, 3, 2], #[1, 3, 6, 5, 2, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 551. -/
def maskMove551 : CheckedMaskMove where
  level := 5
  source := 1832981
  destination := 113641
  witness := ⟨#[0, 6, 2, 1, 5, 4, 3], #[0, 3, 2, 6, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 552. -/
def maskMove552 : CheckedMaskMove where
  level := 5
  source := 1832981
  destination := 113641
  witness := ⟨#[0, 6, 3, 1, 5, 4, 2], #[0, 3, 6, 2, 5, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 553. -/
def maskMove553 : CheckedMaskMove where
  level := 5
  source := 1833477
  destination := 113982
  witness := ⟨#[6, 1, 2, 0, 5, 4, 3], #[3, 1, 2, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 554. -/
def maskMove554 : CheckedMaskMove where
  level := 5
  source := 1833477
  destination := 113982
  witness := ⟨#[6, 1, 3, 0, 5, 4, 2], #[3, 1, 6, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 555. -/
def maskMove555 : CheckedMaskMove where
  level := 5
  source := 1833601
  destination := 113641
  witness := ⟨#[6, 0, 2, 1, 5, 4, 3], #[1, 3, 2, 6, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 556. -/
def maskMove556 : CheckedMaskMove where
  level := 5
  source := 1833601
  destination := 113641
  witness := ⟨#[6, 0, 3, 1, 5, 4, 2], #[1, 3, 6, 2, 5, 4, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 557. -/
def maskMove557 : CheckedMaskMove where
  level := 5
  source := 1879317
  destination := 48828
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 558. -/
def maskMove558 : CheckedMaskMove where
  level := 5
  source := 1879333
  destination := 114040
  witness := ⟨#[5, 3, 6, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 559. -/
def maskMove559 : CheckedMaskMove where
  level := 5
  source := 1879337
  destination := 48702
  witness := ⟨#[3, 4, 1, 6, 0, 5, 2], #[4, 2, 6, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 560. -/
def maskMove560 : CheckedMaskMove where
  level := 5
  source := 1879337
  destination := 48702
  witness := ⟨#[4, 3, 1, 6, 0, 5, 2], #[4, 2, 6, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 561. -/
def maskMove561 : CheckedMaskMove where
  level := 5
  source := 1879813
  destination := 48628
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 562. -/
def maskMove562 : CheckedMaskMove where
  level := 5
  source := 1879813
  destination := 48628
  witness := ⟨#[6, 1, 5, 0, 3, 2, 4], #[3, 1, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 563. -/
def maskMove563 : CheckedMaskMove where
  level := 5
  source := 1879817
  destination := 44477
  witness := ⟨#[6, 1, 2, 5, 0, 3, 4], #[4, 1, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 564. -/
def maskMove564 : CheckedMaskMove where
  level := 5
  source := 1879937
  destination := 43895
  witness := ⟨#[6, 0, 4, 3, 2, 1, 5], #[1, 5, 4, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 565. -/
def maskMove565 : CheckedMaskMove where
  level := 5
  source := 1894677
  destination := 48828
  witness := ⟨#[1, 6, 2, 5, 0, 3, 4], #[4, 0, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 566. -/
def maskMove566 : CheckedMaskMove where
  level := 5
  source := 1894681
  destination := 44478
  witness := ⟨#[2, 5, 1, 6, 0, 3, 4], #[4, 2, 0, 5, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 567. -/
def maskMove567 : CheckedMaskMove where
  level := 5
  source := 1894801
  destination := 111990
  witness := ⟨#[6, 1, 3, 4, 2, 0, 5], #[5, 1, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 568. -/
def maskMove568 : CheckedMaskMove where
  level := 5
  source := 1895173
  destination := 114040
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 569. -/
def maskMove569 : CheckedMaskMove where
  level := 5
  source := 1895177
  destination := 44478
  witness := ⟨#[5, 2, 1, 6, 0, 3, 4], #[4, 2, 1, 5, 6, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 570. -/
def maskMove570 : CheckedMaskMove where
  level := 5
  source := 1895297
  destination := 48053
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 571. -/
def maskMove571 : CheckedMaskMove where
  level := 5
  source := 1898517
  destination := 48116
  witness := ⟨#[0, 6, 1, 5, 2, 3, 4], #[0, 2, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 572. -/
def maskMove572 : CheckedMaskMove where
  level := 5
  source := 1898517
  destination := 48116
  witness := ⟨#[0, 6, 2, 5, 1, 3, 4], #[0, 4, 2, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 573. -/
def maskMove573 : CheckedMaskMove where
  level := 5
  source := 1899013
  destination := 113974
  witness := ⟨#[1, 6, 2, 4, 3, 0, 5], #[5, 0, 2, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 574. -/
def maskMove574 : CheckedMaskMove where
  level := 5
  source := 1899013
  destination := 113974
  witness := ⟨#[1, 6, 3, 4, 2, 0, 5], #[5, 0, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 575. -/
def maskMove575 : CheckedMaskMove where
  level := 5
  source := 1899137
  destination := 48116
  witness := ⟨#[6, 0, 1, 5, 2, 3, 4], #[1, 2, 4, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 576. -/
def maskMove576 : CheckedMaskMove where
  level := 5
  source := 1899137
  destination := 48116
  witness := ⟨#[6, 0, 2, 5, 1, 3, 4], #[1, 4, 2, 5, 6, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 577. -/
def maskMove577 : CheckedMaskMove where
  level := 5
  source := 1944853
  destination := 48829
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 578. -/
def maskMove578 : CheckedMaskMove where
  level := 5
  source := 1944869
  destination := 114041
  witness := ⟨#[5, 3, 6, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 579. -/
def maskMove579 : CheckedMaskMove where
  level := 5
  source := 1944873
  destination := 375911
  witness := ⟨#[4, 5, 6, 1, 2, 0, 3], #[5, 3, 4, 6, 0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 580. -/
def maskMove580 : CheckedMaskMove where
  level := 5
  source := 1944873
  destination := 375911
  witness := ⟨#[5, 4, 6, 1, 2, 0, 3], #[5, 3, 4, 6, 1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 581. -/
def maskMove581 : CheckedMaskMove where
  level := 5
  source := 1945349
  destination := 48629
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 582. -/
def maskMove582 : CheckedMaskMove where
  level := 5
  source := 1945353
  destination := 48759
  witness := ⟨#[6, 1, 4, 3, 0, 2, 5], #[4, 1, 5, 3, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 583. -/
def maskMove583 : CheckedMaskMove where
  level := 5
  source := 1945473
  destination := 44015
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 584. -/
def maskMove584 : CheckedMaskMove where
  level := 5
  source := 1960213
  destination := 114042
  witness := ⟨#[1, 6, 3, 4, 0, 2, 5], #[4, 0, 5, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 585. -/
def maskMove585 : CheckedMaskMove where
  level := 5
  source := 1960217
  destination := 59133
  witness := ⟨#[3, 4, 2, 5, 0, 1, 6], #[4, 5, 2, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 586. -/
def maskMove586 : CheckedMaskMove where
  level := 5
  source := 1960217
  destination := 59133
  witness := ⟨#[3, 4, 2, 6, 0, 1, 5], #[4, 5, 2, 0, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 587. -/
def maskMove587 : CheckedMaskMove where
  level := 5
  source := 1960337
  destination := 111998
  witness := ⟨#[6, 1, 3, 4, 2, 0, 5], #[5, 1, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 588. -/
def maskMove588 : CheckedMaskMove where
  level := 5
  source := 1960337
  destination := 111998
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 589. -/
def maskMove589 : CheckedMaskMove where
  level := 5
  source := 1960709
  destination := 114042
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 590. -/
def maskMove590 : CheckedMaskMove where
  level := 5
  source := 1960713
  destination := 59133
  witness := ⟨#[4, 3, 2, 5, 0, 1, 6], #[4, 5, 2, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 591. -/
def maskMove591 : CheckedMaskMove where
  level := 5
  source := 1960713
  destination := 59133
  witness := ⟨#[4, 3, 2, 6, 0, 1, 5], #[4, 5, 2, 1, 0, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 592. -/
def maskMove592 : CheckedMaskMove where
  level := 5
  source := 1960833
  destination := 111595
  witness := ⟨#[6, 0, 3, 4, 2, 1, 5], #[1, 5, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 593. -/
def maskMove593 : CheckedMaskMove where
  level := 5
  source := 1960833
  destination := 111595
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 594. -/
def maskMove594 : CheckedMaskMove where
  level := 5
  source := 1964053
  destination := 113641
  witness := ⟨#[0, 6, 2, 4, 3, 1, 5], #[0, 5, 2, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 595. -/
def maskMove595 : CheckedMaskMove where
  level := 5
  source := 1964053
  destination := 113641
  witness := ⟨#[0, 6, 3, 4, 2, 1, 5], #[0, 5, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 596. -/
def maskMove596 : CheckedMaskMove where
  level := 5
  source := 1964549
  destination := 113982
  witness := ⟨#[1, 6, 2, 4, 3, 0, 5], #[5, 0, 2, 4, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 597. -/
def maskMove597 : CheckedMaskMove where
  level := 5
  source := 1964549
  destination := 113982
  witness := ⟨#[1, 6, 3, 4, 2, 0, 5], #[5, 0, 4, 2, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 598. -/
def maskMove598 : CheckedMaskMove where
  level := 5
  source := 1964673
  destination := 113641
  witness := ⟨#[6, 0, 2, 4, 3, 1, 5], #[1, 5, 2, 4, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 599. -/
def maskMove599 : CheckedMaskMove where
  level := 5
  source := 1964673
  destination := 113641
  witness := ⟨#[6, 0, 3, 4, 2, 1, 5], #[1, 5, 4, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 600. -/
def maskMove600 : CheckedMaskMove where
  level := 5
  source := 2010389
  destination := 49084
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 601. -/
def maskMove601 : CheckedMaskMove where
  level := 5
  source := 2010389
  destination := 49084
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 602. -/
def maskMove602 : CheckedMaskMove where
  level := 5
  source := 2010389
  destination := 49084
  witness := ⟨#[5, 2, 6, 1, 3, 0, 4], #[5, 3, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 603. -/
def maskMove603 : CheckedMaskMove where
  level := 5
  source := 2010389
  destination := 49084
  witness := ⟨#[5, 2, 6, 1, 4, 0, 3], #[5, 3, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 604. -/
def maskMove604 : CheckedMaskMove where
  level := 5
  source := 2010405
  destination := 114042
  witness := ⟨#[5, 3, 6, 0, 4, 1, 2], #[3, 5, 6, 1, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 605. -/
def maskMove605 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[3, 4, 2, 5, 0, 6, 1], #[4, 6, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 606. -/
def maskMove606 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[3, 4, 2, 5, 1, 6, 0], #[6, 4, 2, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 607. -/
def maskMove607 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[3, 4, 2, 6, 0, 5, 1], #[4, 6, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 608. -/
def maskMove608 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[3, 4, 2, 6, 1, 5, 0], #[6, 4, 2, 0, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 609. -/
def maskMove609 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[4, 3, 2, 5, 0, 6, 1], #[4, 6, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 610. -/
def maskMove610 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[4, 3, 2, 5, 1, 6, 0], #[6, 4, 2, 1, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 611. -/
def maskMove611 : CheckedMaskMove where
  level := 5
  source := 2010409
  destination := 59325
  witness := ⟨#[4, 3, 2, 6, 0, 5, 1], #[4, 6, 2, 1, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 612. -/
def maskMove612 : CheckedMaskMove where
  level := 5
  source := 2010885
  destination := 48636
  witness := ⟨#[5, 2, 6, 0, 3, 1, 4], #[3, 5, 1, 4, 6, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 613. -/
def maskMove613 : CheckedMaskMove where
  level := 5
  source := 2010885
  destination := 48636
  witness := ⟨#[5, 2, 6, 0, 4, 1, 3], #[3, 5, 1, 6, 4, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 614. -/
def maskMove614 : CheckedMaskMove where
  level := 5
  source := 2010885
  destination := 48636
  witness := ⟨#[6, 1, 5, 0, 3, 2, 4], #[3, 1, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 615. -/
def maskMove615 : CheckedMaskMove where
  level := 5
  source := 2010885
  destination := 48636
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 616. -/
def maskMove616 : CheckedMaskMove where
  level := 5
  source := 2010889
  destination := 111983
  witness := ⟨#[6, 1, 5, 3, 0, 2, 4], #[4, 1, 5, 3, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 617. -/
def maskMove617 : CheckedMaskMove where
  level := 5
  source := 2011009
  destination := 48047
  witness := ⟨#[6, 0, 5, 1, 3, 2, 4], #[1, 3, 5, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 618. -/
def maskMove618 : CheckedMaskMove where
  level := 5
  source := 2011009
  destination := 48047
  witness := ⟨#[6, 0, 5, 1, 4, 2, 3], #[1, 3, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 619. -/
def maskMove619 : CheckedMaskMove where
  level := 5
  source := 2011009
  destination := 48047
  witness := ⟨#[6, 0, 5, 2, 3, 1, 4], #[1, 5, 3, 4, 6, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 620. -/
def maskMove620 : CheckedMaskMove where
  level := 5
  source := 2011009
  destination := 48047
  witness := ⟨#[6, 0, 5, 2, 4, 1, 3], #[1, 5, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 621. -/
def maskMove621 : CheckedMaskMove where
  level := 5
  source := 2025749
  destination := 114490
  witness := ⟨#[1, 6, 3, 4, 0, 5, 2], #[4, 0, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 622. -/
def maskMove622 : CheckedMaskMove where
  level := 5
  source := 2025749
  destination := 114490
  witness := ⟨#[1, 6, 3, 5, 0, 4, 2], #[4, 0, 6, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 623. -/
def maskMove623 : CheckedMaskMove where
  level := 5
  source := 2025753
  destination := 113979
  witness := ⟨#[1, 6, 3, 5, 0, 4, 2], #[4, 0, 6, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 624. -/
def maskMove624 : CheckedMaskMove where
  level := 5
  source := 2025873
  destination := 114044
  witness := ⟨#[6, 1, 5, 2, 4, 0, 3], #[5, 1, 3, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 625. -/
def maskMove625 : CheckedMaskMove where
  level := 5
  source := 2026245
  destination := 114044
  witness := ⟨#[6, 1, 5, 0, 4, 2, 3], #[3, 1, 5, 6, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 626. -/
def maskMove626 : CheckedMaskMove where
  level := 5
  source := 2026249
  destination := 113979
  witness := ⟨#[6, 1, 3, 5, 0, 4, 2], #[4, 1, 6, 2, 5, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 627. -/
def maskMove627 : CheckedMaskMove where
  level := 5
  source := 2026369
  destination := 111598
  witness := ⟨#[6, 0, 5, 2, 4, 3, 1], #[1, 6, 3, 5, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 628. -/
def maskMove628 : CheckedMaskMove where
  level := 5
  source := 2026369
  destination := 111598
  witness := ⟨#[6, 0, 5, 3, 4, 2, 1], #[1, 6, 5, 3, 4, 2, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 629. -/
def maskMove629 : CheckedMaskMove where
  level := 5
  source := 2029589
  destination := 113656
  witness := ⟨#[0, 6, 1, 4, 2, 5, 3], #[0, 2, 4, 6, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 630. -/
def maskMove630 : CheckedMaskMove where
  level := 5
  source := 2029589
  destination := 113656
  witness := ⟨#[0, 6, 1, 4, 3, 5, 2], #[0, 2, 6, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 631. -/
def maskMove631 : CheckedMaskMove where
  level := 5
  source := 2029589
  destination := 113656
  witness := ⟨#[0, 6, 1, 5, 2, 4, 3], #[0, 2, 4, 6, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 632. -/
def maskMove632 : CheckedMaskMove where
  level := 5
  source := 2029589
  destination := 113656
  witness := ⟨#[0, 6, 2, 4, 3, 5, 1], #[0, 6, 2, 4, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 633. -/
def maskMove633 : CheckedMaskMove where
  level := 5
  source := 2029589
  destination := 113656
  witness := ⟨#[0, 6, 2, 5, 3, 4, 1], #[0, 6, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 634. -/
def maskMove634 : CheckedMaskMove where
  level := 5
  source := 2029589
  destination := 113656
  witness := ⟨#[0, 6, 3, 5, 2, 4, 1], #[0, 6, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 635. -/
def maskMove635 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[1, 6, 3, 2, 4, 0, 5], #[5, 0, 3, 2, 4, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 636. -/
def maskMove636 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[1, 6, 3, 2, 5, 0, 4], #[5, 0, 3, 2, 6, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 637. -/
def maskMove637 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[1, 6, 4, 2, 5, 0, 3], #[5, 0, 3, 6, 2, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 638. -/
def maskMove638 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[1, 6, 5, 2, 4, 0, 3], #[5, 0, 3, 6, 4, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 639. -/
def maskMove639 : CheckedMaskMove where
  level := 5
  source := 2030085
  destination := 375932
  witness := ⟨#[6, 1, 3, 0, 4, 2, 5], #[3, 1, 5, 2, 4, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block058.SharedRowsb657caa4c1b7.MaskMoves.Part0004
end
