/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayMaskMoves

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000


/-- The checked mask and mark relabeling witness at position 0. -/
def maskMove0 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1. -/
def maskMove1 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 2. -/
def maskMove2 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 3. -/
def maskMove3 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 4. -/
def maskMove4 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 5. -/
def maskMove5 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 6. -/
def maskMove6 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 7. -/
def maskMove7 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 8. -/
def maskMove8 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 9. -/
def maskMove9 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 10. -/
def maskMove10 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 11. -/
def maskMove11 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 12. -/
def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 13. -/
def maskMove13 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 14. -/
def maskMove14 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 15. -/
def maskMove15 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 1, 0, 4, 3, 5], #[2, 1, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 16. -/
def maskMove16 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 17. -/
def maskMove17 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 18. -/
def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 19. -/
def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 20. -/
def maskMove20 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 21. -/
def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 22. -/
def maskMove22 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 23. -/
def maskMove23 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 24. -/
def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 25. -/
def maskMove25 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 26. -/
def maskMove26 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 27. -/
def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 28. -/
def maskMove28 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 29. -/
def maskMove29 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 30. -/
def maskMove30 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 31. -/
def maskMove31 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 32. -/
def maskMove32 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 33. -/
def maskMove33 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 34. -/
def maskMove34 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 35. -/
def maskMove35 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 36. -/
def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 37. -/
def maskMove37 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 38. -/
def maskMove38 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 39. -/
def maskMove39 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 40. -/
def maskMove40 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 41. -/
def maskMove41 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 42. -/
def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 43. -/
def maskMove43 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 44. -/
def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 45. -/
def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 46. -/
def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 47. -/
def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 48. -/
def maskMove48 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 49. -/
def maskMove49 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 50. -/
def maskMove50 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 51. -/
def maskMove51 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 52. -/
def maskMove52 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 53. -/
def maskMove53 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 3, 4, 1, 2, 5], #[0, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 54. -/
def maskMove54 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 55. -/
def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 56. -/
def maskMove56 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 5, 1, 4, 2, 3], #[0, 2, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 57. -/
def maskMove57 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 5, 2, 3, 1, 4], #[0, 4, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 58. -/
def maskMove58 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 59. -/
def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 60. -/
def maskMove60 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 61. -/
def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 62. -/
def maskMove62 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 63. -/
def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 64. -/
def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 65. -/
def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 66. -/
def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 67. -/
def maskMove67 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 68. -/
def maskMove68 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 69. -/
def maskMove69 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 70. -/
def maskMove70 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 71. -/
def maskMove71 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 72. -/
def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 73. -/
def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[1, 3, 2, 5, 4, 0], #[5, 0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 74. -/
def maskMove74 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 75. -/
def maskMove75 : CheckedMaskMove where
  level := 5
  source := 2431
  destination := 2431
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 76. -/
def maskMove76 : CheckedMaskMove where
  level := 5
  source := 3423
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 77. -/
def maskMove77 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 78. -/
def maskMove78 : CheckedMaskMove where
  level := 5
  source := 3455
  destination := 2943
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 79. -/
def maskMove79 : CheckedMaskMove where
  level := 5
  source := 3919
  destination := 2555
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 80. -/
def maskMove80 : CheckedMaskMove where
  level := 5
  source := 3919
  destination := 2555
  witness := ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 81. -/
def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3951
  destination := 3067
  witness := ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 82. -/
def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3951
  destination := 3067
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 83. -/
def maskMove83 : CheckedMaskMove where
  level := 5
  source := 3967
  destination := 3967
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 84. -/
def maskMove84 : CheckedMaskMove where
  level := 5
  source := 3967
  destination := 3967
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 85. -/
def maskMove85 : CheckedMaskMove where
  level := 5
  source := 3967
  destination := 3967
  witness := ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 86. -/
def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3967
  destination := 3967
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 87. -/
def maskMove87 : CheckedMaskMove where
  level := 5
  source := 3967
  destination := 3967
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 88. -/
def maskMove88 : CheckedMaskMove where
  level := 5
  source := 3967
  destination := 3967
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 89. -/
def maskMove89 : CheckedMaskMove where
  level := 5
  source := 18783
  destination := 2927
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 90. -/
def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 91. -/
def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18815
  destination := 2943
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 92. -/
def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19279
  destination := 6891
  witness := ⟨#[2, 0, 1, 3, 4, 6, 5], #[1, 2, 0, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 93. -/
def maskMove93 : CheckedMaskMove where
  level := 5
  source := 19279
  destination := 6891
  witness := ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 94. -/
def maskMove94 : CheckedMaskMove where
  level := 5
  source := 19295
  destination := 7155
  witness := ⟨#[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 95. -/
def maskMove95 : CheckedMaskMove where
  level := 5
  source := 19295
  destination := 7155
  witness := ⟨#[1, 2, 0, 5, 4, 3, 6], #[2, 0, 1, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 96. -/
def maskMove96 : CheckedMaskMove where
  level := 5
  source := 19311
  destination := 7155
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 97. -/
def maskMove97 : CheckedMaskMove where
  level := 5
  source := 19311
  destination := 7155
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 98. -/
def maskMove98 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 99. -/
def maskMove99 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 100. -/
def maskMove100 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 101. -/
def maskMove101 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 102. -/
def maskMove102 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 103. -/
def maskMove103 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 2, 1, 5, 4, 3, 6], #[0, 2, 1, 5, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 104. -/
def maskMove104 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 2, 1, 6, 3, 4, 5], #[0, 2, 1, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 105. -/
def maskMove105 : CheckedMaskMove where
  level := 5
  source := 19327
  destination := 7807
  witness := ⟨#[0, 2, 1, 6, 4, 3, 5], #[0, 2, 1, 5, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 106. -/
def maskMove106 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 107. -/
def maskMove107 : CheckedMaskMove where
  level := 5
  source := 19807
  destination := 6907
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 108. -/
def maskMove108 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 109. -/
def maskMove109 : CheckedMaskMove where
  level := 5
  source := 19839
  destination := 6911
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 110. -/
def maskMove110 : CheckedMaskMove where
  level := 5
  source := 20303
  destination := 6907
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 111. -/
def maskMove111 : CheckedMaskMove where
  level := 5
  source := 20303
  destination := 6907
  witness := ⟨#[2, 0, 1, 3, 4, 6, 5], #[1, 2, 0, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 112. -/
def maskMove112 : CheckedMaskMove where
  level := 5
  source := 20319
  destination := 7931
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 113. -/
def maskMove113 : CheckedMaskMove where
  level := 5
  source := 20319
  destination := 7931
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 114. -/
def maskMove114 : CheckedMaskMove where
  level := 5
  source := 20319
  destination := 7931
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 115. -/
def maskMove115 : CheckedMaskMove where
  level := 5
  source := 20319
  destination := 7931
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 116. -/
def maskMove116 : CheckedMaskMove where
  level := 5
  source := 20335
  destination := 7159
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 117. -/
def maskMove117 : CheckedMaskMove where
  level := 5
  source := 20351
  destination := 7935
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 118. -/
def maskMove118 : CheckedMaskMove where
  level := 5
  source := 20351
  destination := 7935
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 119. -/
def maskMove119 : CheckedMaskMove where
  level := 5
  source := 26959
  destination := 2555
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 120. -/
def maskMove120 : CheckedMaskMove where
  level := 5
  source := 26959
  destination := 2555
  witness := ⟨#[1, 2, 0, 4, 3, 6, 5], #[2, 0, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 121. -/
def maskMove121 : CheckedMaskMove where
  level := 5
  source := 27007
  destination := 3967
  witness := ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 122. -/
def maskMove122 : CheckedMaskMove where
  level := 5
  source := 27007
  destination := 3967
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 123. -/
def maskMove123 : CheckedMaskMove where
  level := 5
  source := 28495
  destination := 7931
  witness := ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 124. -/
def maskMove124 : CheckedMaskMove where
  level := 5
  source := 28495
  destination := 7931
  witness := ⟨#[2, 0, 1, 3, 4, 6, 5], #[1, 2, 0, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 125. -/
def maskMove125 : CheckedMaskMove where
  level := 5
  source := 28495
  destination := 7931
  witness := ⟨#[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 126. -/
def maskMove126 : CheckedMaskMove where
  level := 5
  source := 28495
  destination := 7931
  witness := ⟨#[2, 1, 0, 4, 3, 6, 5], #[2, 1, 0, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 127. -/
def maskMove127 : CheckedMaskMove where
  level := 5
  source := 28527
  destination := 15863
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001


/-- The checked mask and mark relabeling witness at position 128. -/
def maskMove128 : CheckedMaskMove where
  level := 5
  source := 28527
  destination := 15863
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 129. -/
def maskMove129 : CheckedMaskMove where
  level := 5
  source := 28527
  destination := 15863
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 130. -/
def maskMove130 : CheckedMaskMove where
  level := 5
  source := 28527
  destination := 15863
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 131. -/
def maskMove131 : CheckedMaskMove where
  level := 5
  source := 28527
  destination := 15863
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 132. -/
def maskMove132 : CheckedMaskMove where
  level := 5
  source := 28527
  destination := 15863
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 133. -/
def maskMove133 : CheckedMaskMove where
  level := 5
  source := 28543
  destination := 15871
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 134. -/
def maskMove134 : CheckedMaskMove where
  level := 5
  source := 28543
  destination := 15871
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 135. -/
def maskMove135 : CheckedMaskMove where
  level := 5
  source := 28543
  destination := 15871
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 136. -/
def maskMove136 : CheckedMaskMove where
  level := 5
  source := 133471
  destination := 6831
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 137. -/
def maskMove137 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 138. -/
def maskMove138 : CheckedMaskMove where
  level := 5
  source := 133503
  destination := 6847
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 139. -/
def maskMove139 : CheckedMaskMove where
  level := 5
  source := 133967
  destination := 6894
  witness := ⟨#[2, 0, 3, 1, 4, 6, 5], #[1, 3, 0, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 140. -/
def maskMove140 : CheckedMaskMove where
  level := 5
  source := 133983
  destination := 7863
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 141. -/
def maskMove141 : CheckedMaskMove where
  level := 5
  source := 133983
  destination := 7863
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 142. -/
def maskMove142 : CheckedMaskMove where
  level := 5
  source := 133999
  destination := 7157
  witness := ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 143. -/
def maskMove143 : CheckedMaskMove where
  level := 5
  source := 134015
  destination := 7871
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 144. -/
def maskMove144 : CheckedMaskMove where
  level := 5
  source := 134015
  destination := 7871
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 145. -/
def maskMove145 : CheckedMaskMove where
  level := 5
  source := 134495
  destination := 7095
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 146. -/
def maskMove146 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 147. -/
def maskMove147 : CheckedMaskMove where
  level := 5
  source := 134527
  destination := 7103
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 148. -/
def maskMove148 : CheckedMaskMove where
  level := 5
  source := 134991
  destination := 6909
  witness := ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 149. -/
def maskMove149 : CheckedMaskMove where
  level := 5
  source := 135007
  destination := 7933
  witness := ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 150. -/
def maskMove150 : CheckedMaskMove where
  level := 5
  source := 135007
  destination := 7933
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 151. -/
def maskMove151 : CheckedMaskMove where
  level := 5
  source := 135023
  destination := 7165
  witness := ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 152. -/
def maskMove152 : CheckedMaskMove where
  level := 5
  source := 135023
  destination := 7165
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 153. -/
def maskMove153 : CheckedMaskMove where
  level := 5
  source := 135039
  destination := 8127
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 154. -/
def maskMove154 : CheckedMaskMove where
  level := 5
  source := 135039
  destination := 8127
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 155. -/
def maskMove155 : CheckedMaskMove where
  level := 5
  source := 135039
  destination := 8127
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 156. -/
def maskMove156 : CheckedMaskMove where
  level := 5
  source := 135039
  destination := 8127
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 157. -/
def maskMove157 : CheckedMaskMove where
  level := 5
  source := 142159
  destination := 44006
  witness := ⟨#[2, 1, 3, 0, 5, 4, 6], #[3, 1, 0, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 158. -/
def maskMove158 : CheckedMaskMove where
  level := 5
  source := 142159
  destination := 44006
  witness := ⟨#[3, 1, 2, 0, 4, 5, 6], #[3, 1, 2, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 159. -/
def maskMove159 : CheckedMaskMove where
  level := 5
  source := 142175
  destination := 44463
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 160. -/
def maskMove160 : CheckedMaskMove where
  level := 5
  source := 142191
  destination := 44471
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 161. -/
def maskMove161 : CheckedMaskMove where
  level := 5
  source := 142207
  destination := 44479
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 162. -/
def maskMove162 : CheckedMaskMove where
  level := 5
  source := 143183
  destination := 44283
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 163. -/
def maskMove163 : CheckedMaskMove where
  level := 5
  source := 143183
  destination := 44283
  witness := ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 164. -/
def maskMove164 : CheckedMaskMove where
  level := 5
  source := 143199
  destination := 44541
  witness := ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 165. -/
def maskMove165 : CheckedMaskMove where
  level := 5
  source := 143215
  destination := 44539
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 166. -/
def maskMove166 : CheckedMaskMove where
  level := 5
  source := 143231
  destination := 44927
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 167. -/
def maskMove167 : CheckedMaskMove where
  level := 5
  source := 149855
  destination := 39543
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 168. -/
def maskMove168 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 169. -/
def maskMove169 : CheckedMaskMove where
  level := 5
  source := 149887
  destination := 39551
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 170. -/
def maskMove170 : CheckedMaskMove where
  level := 5
  source := 150351
  destination := 39667
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 171. -/
def maskMove171 : CheckedMaskMove where
  level := 5
  source := 150367
  destination := 40567
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 172. -/
def maskMove172 : CheckedMaskMove where
  level := 5
  source := 150367
  destination := 40567
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 173. -/
def maskMove173 : CheckedMaskMove where
  level := 5
  source := 150383
  destination := 39923
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 174. -/
def maskMove174 : CheckedMaskMove where
  level := 5
  source := 150383
  destination := 39923
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 175. -/
def maskMove175 : CheckedMaskMove where
  level := 5
  source := 150399
  destination := 40575
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 176. -/
def maskMove176 : CheckedMaskMove where
  level := 5
  source := 150399
  destination := 40575
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 177. -/
def maskMove177 : CheckedMaskMove where
  level := 5
  source := 150399
  destination := 40575
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 178. -/
def maskMove178 : CheckedMaskMove where
  level := 5
  source := 150399
  destination := 40575
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 179. -/
def maskMove179 : CheckedMaskMove where
  level := 5
  source := 150879
  destination := 39675
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 180. -/
def maskMove180 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 181. -/
def maskMove181 : CheckedMaskMove where
  level := 5
  source := 150911
  destination := 39679
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 182. -/
def maskMove182 : CheckedMaskMove where
  level := 5
  source := 151375
  destination := 39675
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 183. -/
def maskMove183 : CheckedMaskMove where
  level := 5
  source := 151391
  destination := 40699
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 184. -/
def maskMove184 : CheckedMaskMove where
  level := 5
  source := 151391
  destination := 40699
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 185. -/
def maskMove185 : CheckedMaskMove where
  level := 5
  source := 151391
  destination := 40699
  witness := ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 186. -/
def maskMove186 : CheckedMaskMove where
  level := 5
  source := 151391
  destination := 40699
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 187. -/
def maskMove187 : CheckedMaskMove where
  level := 5
  source := 151407
  destination := 39927
  witness := ⟨#[1, 0, 2, 4, 5, 6, 3], #[1, 0, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 188. -/
def maskMove188 : CheckedMaskMove where
  level := 5
  source := 151407
  destination := 39927
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 189. -/
def maskMove189 : CheckedMaskMove where
  level := 5
  source := 151423
  destination := 40703
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 190. -/
def maskMove190 : CheckedMaskMove where
  level := 5
  source := 151423
  destination := 40703
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 191. -/
def maskMove191 : CheckedMaskMove where
  level := 5
  source := 151423
  destination := 40703
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 192. -/
def maskMove192 : CheckedMaskMove where
  level := 5
  source := 151423
  destination := 40703
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 193. -/
def maskMove193 : CheckedMaskMove where
  level := 5
  source := 158543
  destination := 44471
  witness := ⟨#[3, 1, 0, 2, 4, 6, 5], #[2, 1, 3, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 194. -/
def maskMove194 : CheckedMaskMove where
  level := 5
  source := 158559
  destination := 48759
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 195. -/
def maskMove195 : CheckedMaskMove where
  level := 5
  source := 158575
  destination := 48627
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 196. -/
def maskMove196 : CheckedMaskMove where
  level := 5
  source := 158575
  destination := 48627
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 197. -/
def maskMove197 : CheckedMaskMove where
  level := 5
  source := 158575
  destination := 48627
  witness := ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 198. -/
def maskMove198 : CheckedMaskMove where
  level := 5
  source := 158575
  destination := 48627
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 199. -/
def maskMove199 : CheckedMaskMove where
  level := 5
  source := 158591
  destination := 48767
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 200. -/
def maskMove200 : CheckedMaskMove where
  level := 5
  source := 158591
  destination := 48767
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 201. -/
def maskMove201 : CheckedMaskMove where
  level := 5
  source := 159567
  destination := 44539
  witness := ⟨#[2, 0, 1, 3, 5, 6, 4], #[1, 2, 0, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 202. -/
def maskMove202 : CheckedMaskMove where
  level := 5
  source := 159583
  destination := 48891
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 203. -/
def maskMove203 : CheckedMaskMove where
  level := 5
  source := 159583
  destination := 48891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 204. -/
def maskMove204 : CheckedMaskMove where
  level := 5
  source := 159599
  destination := 48631
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 205. -/
def maskMove205 : CheckedMaskMove where
  level := 5
  source := 159599
  destination := 48631
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 206. -/
def maskMove206 : CheckedMaskMove where
  level := 5
  source := 159615
  destination := 48895
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 207. -/
def maskMove207 : CheckedMaskMove where
  level := 5
  source := 198991
  destination := 6645
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 208. -/
def maskMove208 : CheckedMaskMove where
  level := 5
  source := 198991
  destination := 6645
  witness := ⟨#[1, 2, 3, 0, 4, 6, 5], #[3, 0, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 209. -/
def maskMove209 : CheckedMaskMove where
  level := 5
  source := 199023
  destination := 7157
  witness := ⟨#[1, 2, 3, 0, 4, 6, 5], #[3, 0, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 210. -/
def maskMove210 : CheckedMaskMove where
  level := 5
  source := 199039
  destination := 7871
  witness := ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 211. -/
def maskMove211 : CheckedMaskMove where
  level := 5
  source := 199039
  destination := 7871
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 212. -/
def maskMove212 : CheckedMaskMove where
  level := 5
  source := 200015
  destination := 7158
  witness := ⟨#[2, 1, 3, 0, 4, 6, 5], #[3, 1, 0, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 213. -/
def maskMove213 : CheckedMaskMove where
  level := 5
  source := 200031
  destination := 15799
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 214. -/
def maskMove214 : CheckedMaskMove where
  level := 5
  source := 200031
  destination := 15799
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 215. -/
def maskMove215 : CheckedMaskMove where
  level := 5
  source := 200047
  destination := 15341
  witness := ⟨#[1, 2, 3, 0, 5, 6, 4], #[3, 0, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 216. -/
def maskMove216 : CheckedMaskMove where
  level := 5
  source := 200047
  destination := 15341
  witness := ⟨#[1, 2, 4, 0, 5, 6, 3], #[3, 0, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 217. -/
def maskMove217 : CheckedMaskMove where
  level := 5
  source := 200063
  destination := 15807
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 218. -/
def maskMove218 : CheckedMaskMove where
  level := 5
  source := 200063
  destination := 15807
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 219. -/
def maskMove219 : CheckedMaskMove where
  level := 5
  source := 200063
  destination := 15807
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 220. -/
def maskMove220 : CheckedMaskMove where
  level := 5
  source := 200063
  destination := 15807
  witness := ⟨#[0, 2, 4, 1, 5, 6, 3], #[0, 3, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 221. -/
def maskMove221 : CheckedMaskMove where
  level := 5
  source := 200527
  destination := 7934
  witness := ⟨#[2, 0, 3, 1, 4, 5, 6], #[1, 3, 0, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 222. -/
def maskMove222 : CheckedMaskMove where
  level := 5
  source := 200527
  destination := 7934
  witness := ⟨#[2, 0, 3, 1, 4, 6, 5], #[1, 3, 0, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 223. -/
def maskMove223 : CheckedMaskMove where
  level := 5
  source := 200559
  destination := 15869
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 224. -/
def maskMove224 : CheckedMaskMove where
  level := 5
  source := 200559
  destination := 15869
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 225. -/
def maskMove225 : CheckedMaskMove where
  level := 5
  source := 200575
  destination := 16319
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 226. -/
def maskMove226 : CheckedMaskMove where
  level := 5
  source := 200575
  destination := 16319
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 227. -/
def maskMove227 : CheckedMaskMove where
  level := 5
  source := 200575
  destination := 16319
  witness := ⟨#[0, 1, 4, 2, 6, 3, 5], #[0, 1, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 228. -/
def maskMove228 : CheckedMaskMove where
  level := 5
  source := 200575
  destination := 16319
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 229. -/
def maskMove229 : CheckedMaskMove where
  level := 5
  source := 200575
  destination := 16319
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 230. -/
def maskMove230 : CheckedMaskMove where
  level := 5
  source := 200575
  destination := 16319
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 231. -/
def maskMove231 : CheckedMaskMove where
  level := 5
  source := 215375
  destination := 39667
  witness := ⟨#[2, 3, 1, 0, 4, 6, 5], #[3, 2, 0, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 232. -/
def maskMove232 : CheckedMaskMove where
  level := 5
  source := 215391
  destination := 44471
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 233. -/
def maskMove233 : CheckedMaskMove where
  level := 5
  source := 215407
  destination := 44013
  witness := ⟨#[1, 2, 3, 0, 5, 6, 4], #[3, 0, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 234. -/
def maskMove234 : CheckedMaskMove where
  level := 5
  source := 215423
  destination := 44479
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 235. -/
def maskMove235 : CheckedMaskMove where
  level := 5
  source := 215887
  destination := 44534
  witness := ⟨#[2, 0, 3, 1, 5, 6, 4], #[1, 3, 0, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 236. -/
def maskMove236 : CheckedMaskMove where
  level := 5
  source := 215887
  destination := 44534
  witness := ⟨#[3, 1, 2, 0, 4, 6, 5], #[3, 1, 2, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 237. -/
def maskMove237 : CheckedMaskMove where
  level := 5
  source := 215903
  destination := 48823
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 238. -/
def maskMove238 : CheckedMaskMove where
  level := 5
  source := 215919
  destination := 48629
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 239. -/
def maskMove239 : CheckedMaskMove where
  level := 5
  source := 215935
  destination := 48831
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 240. -/
def maskMove240 : CheckedMaskMove where
  level := 5
  source := 216399
  destination := 44014
  witness := ⟨#[2, 1, 3, 0, 5, 6, 4], #[3, 1, 0, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 241. -/
def maskMove241 : CheckedMaskMove where
  level := 5
  source := 216415
  destination := 48567
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 242. -/
def maskMove242 : CheckedMaskMove where
  level := 5
  source := 216415
  destination := 48567
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 243. -/
def maskMove243 : CheckedMaskMove where
  level := 5
  source := 216431
  destination := 48109
  witness := ⟨#[1, 2, 3, 0, 5, 6, 4], #[3, 0, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 244. -/
def maskMove244 : CheckedMaskMove where
  level := 5
  source := 216431
  destination := 48109
  witness := ⟨#[1, 2, 4, 0, 5, 6, 3], #[3, 0, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 245. -/
def maskMove245 : CheckedMaskMove where
  level := 5
  source := 216447
  destination := 48575
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 246. -/
def maskMove246 : CheckedMaskMove where
  level := 5
  source := 216447
  destination := 48575
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 247. -/
def maskMove247 : CheckedMaskMove where
  level := 5
  source := 216447
  destination := 48575
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 248. -/
def maskMove248 : CheckedMaskMove where
  level := 5
  source := 216447
  destination := 48575
  witness := ⟨#[0, 2, 4, 1, 5, 6, 3], #[0, 3, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 249. -/
def maskMove249 : CheckedMaskMove where
  level := 5
  source := 216911
  destination := 44542
  witness := ⟨#[2, 0, 3, 1, 5, 6, 4], #[1, 3, 0, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 250. -/
def maskMove250 : CheckedMaskMove where
  level := 5
  source := 216927
  destination := 48893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 251. -/
def maskMove251 : CheckedMaskMove where
  level := 5
  source := 216943
  destination := 48637
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 252. -/
def maskMove252 : CheckedMaskMove where
  level := 5
  source := 216943
  destination := 48637
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 253. -/
def maskMove253 : CheckedMaskMove where
  level := 5
  source := 216959
  destination := 49087
  witness := ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 254. -/
def maskMove254 : CheckedMaskMove where
  level := 5
  source := 216959
  destination := 49087
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 255. -/
def maskMove255 : CheckedMaskMove where
  level := 5
  source := 223567
  destination := 40567
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002


/-- The checked mask and mark relabeling witness at position 256. -/
def maskMove256 : CheckedMaskMove where
  level := 5
  source := 223567
  destination := 40567
  witness := ⟨#[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 257. -/
def maskMove257 : CheckedMaskMove where
  level := 5
  source := 223599
  destination := 48759
  witness := ⟨#[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 258. -/
def maskMove258 : CheckedMaskMove where
  level := 5
  source := 223615
  destination := 59135
  witness := ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 259. -/
def maskMove259 : CheckedMaskMove where
  level := 5
  source := 223615
  destination := 59135
  witness := ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 260. -/
def maskMove260 : CheckedMaskMove where
  level := 5
  source := 224591
  destination := 48823
  witness := ⟨#[3, 2, 0, 1, 4, 6, 5], #[2, 3, 1, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 261. -/
def maskMove261 : CheckedMaskMove where
  level := 5
  source := 224607
  destination := 114039
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 262. -/
def maskMove262 : CheckedMaskMove where
  level := 5
  source := 224623
  destination := 114031
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 263. -/
def maskMove263 : CheckedMaskMove where
  level := 5
  source := 224623
  destination := 114031
  witness := ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 264. -/
def maskMove264 : CheckedMaskMove where
  level := 5
  source := 224639
  destination := 114047
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 265. -/
def maskMove265 : CheckedMaskMove where
  level := 5
  source := 225103
  destination := 61181
  witness := ⟨#[3, 0, 1, 2, 4, 5, 6], #[1, 2, 3, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 266. -/
def maskMove266 : CheckedMaskMove where
  level := 5
  source := 225103
  destination := 61181
  witness := ⟨#[3, 0, 1, 2, 4, 6, 5], #[1, 2, 3, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 267. -/
def maskMove267 : CheckedMaskMove where
  level := 5
  source := 225135
  destination := 114171
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 268. -/
def maskMove268 : CheckedMaskMove where
  level := 5
  source := 225151
  destination := 114559
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 269. -/
def maskMove269 : CheckedMaskMove where
  level := 5
  source := 225151
  destination := 114559
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 270. -/
def maskMove270 : CheckedMaskMove where
  level := 5
  source := 526687
  destination := 6831
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 271. -/
def maskMove271 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 272. -/
def maskMove272 : CheckedMaskMove where
  level := 5
  source := 526719
  destination := 6847
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 273. -/
def maskMove273 : CheckedMaskMove where
  level := 5
  source := 527183
  destination := 39527
  witness := ⟨#[2, 0, 3, 4, 1, 6, 5], #[1, 4, 0, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 274. -/
def maskMove274 : CheckedMaskMove where
  level := 5
  source := 527199
  destination := 42223
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 275. -/
def maskMove275 : CheckedMaskMove where
  level := 5
  source := 527215
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 276. -/
def maskMove276 : CheckedMaskMove where
  level := 5
  source := 527215
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 277. -/
def maskMove277 : CheckedMaskMove where
  level := 5
  source := 527231
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 278. -/
def maskMove278 : CheckedMaskMove where
  level := 5
  source := 527231
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 279. -/
def maskMove279 : CheckedMaskMove where
  level := 5
  source := 527711
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 280. -/
def maskMove280 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 281. -/
def maskMove281 : CheckedMaskMove where
  level := 5
  source := 527743
  destination := 39551
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 282. -/
def maskMove282 : CheckedMaskMove where
  level := 5
  source := 528207
  destination := 39543
  witness := ⟨#[2, 0, 3, 4, 1, 6, 5], #[1, 4, 0, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 283. -/
def maskMove283 : CheckedMaskMove where
  level := 5
  source := 528223
  destination := 42487
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 284. -/
def maskMove284 : CheckedMaskMove where
  level := 5
  source := 528223
  destination := 42487
  witness := ⟨#[1, 0, 3, 4, 2, 6, 5], #[1, 0, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 285. -/
def maskMove285 : CheckedMaskMove where
  level := 5
  source := 528239
  destination := 41967
  witness := ⟨#[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 286. -/
def maskMove286 : CheckedMaskMove where
  level := 5
  source := 528239
  destination := 41967
  witness := ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 287. -/
def maskMove287 : CheckedMaskMove where
  level := 5
  source := 528255
  destination := 42495
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 288. -/
def maskMove288 : CheckedMaskMove where
  level := 5
  source := 528255
  destination := 42495
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 289. -/
def maskMove289 : CheckedMaskMove where
  level := 5
  source := 535375
  destination := 44006
  witness := ⟨#[2, 3, 1, 5, 0, 4, 6], #[4, 2, 0, 1, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 290. -/
def maskMove290 : CheckedMaskMove where
  level := 5
  source := 535375
  destination := 44006
  witness := ⟨#[3, 2, 1, 4, 0, 5, 6], #[4, 2, 1, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 291. -/
def maskMove291 : CheckedMaskMove where
  level := 5
  source := 535391
  destination := 44463
  witness := ⟨#[0, 3, 1, 6, 2, 4, 5], #[0, 2, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 292. -/
def maskMove292 : CheckedMaskMove where
  level := 5
  source := 535407
  destination := 44471
  witness := ⟨#[0, 3, 1, 6, 2, 4, 5], #[0, 2, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 293. -/
def maskMove293 : CheckedMaskMove where
  level := 5
  source := 535423
  destination := 44479
  witness := ⟨#[0, 3, 1, 6, 2, 4, 5], #[0, 2, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 294. -/
def maskMove294 : CheckedMaskMove where
  level := 5
  source := 536399
  destination := 44471
  witness := ⟨#[3, 0, 1, 4, 2, 6, 5], #[1, 2, 4, 0, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 295. -/
def maskMove295 : CheckedMaskMove where
  level := 5
  source := 536415
  destination := 48759
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 296. -/
def maskMove296 : CheckedMaskMove where
  level := 5
  source := 536431
  destination := 48627
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 297. -/
def maskMove297 : CheckedMaskMove where
  level := 5
  source := 536431
  destination := 48627
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 298. -/
def maskMove298 : CheckedMaskMove where
  level := 5
  source := 536431
  destination := 48627
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 299. -/
def maskMove299 : CheckedMaskMove where
  level := 5
  source := 536431
  destination := 48627
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 300. -/
def maskMove300 : CheckedMaskMove where
  level := 5
  source := 536447
  destination := 48767
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 301. -/
def maskMove301 : CheckedMaskMove where
  level := 5
  source := 536447
  destination := 48767
  witness := ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 302. -/
def maskMove302 : CheckedMaskMove where
  level := 5
  source := 543071
  destination := 7095
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 303. -/
def maskMove303 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 304. -/
def maskMove304 : CheckedMaskMove where
  level := 5
  source := 543103
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 305. -/
def maskMove305 : CheckedMaskMove where
  level := 5
  source := 543567
  destination := 43879
  witness := ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 306. -/
def maskMove306 : CheckedMaskMove where
  level := 5
  source := 543583
  destination := 44407
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 307. -/
def maskMove307 : CheckedMaskMove where
  level := 5
  source := 543599
  destination := 44011
  witness := ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 308. -/
def maskMove308 : CheckedMaskMove where
  level := 5
  source := 543615
  destination := 44415
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 309. -/
def maskMove309 : CheckedMaskMove where
  level := 5
  source := 543615
  destination := 44415
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 310. -/
def maskMove310 : CheckedMaskMove where
  level := 5
  source := 544095
  destination := 39675
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 311. -/
def maskMove311 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 312. -/
def maskMove312 : CheckedMaskMove where
  level := 5
  source := 544127
  destination := 39679
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 313. -/
def maskMove313 : CheckedMaskMove where
  level := 5
  source := 544591
  destination := 43887
  witness := ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 314. -/
def maskMove314 : CheckedMaskMove where
  level := 5
  source := 544591
  destination := 43887
  witness := ⟨#[2, 0, 1, 5, 3, 6, 4], #[1, 2, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 315. -/
def maskMove315 : CheckedMaskMove where
  level := 5
  source := 544607
  destination := 44539
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 316. -/
def maskMove316 : CheckedMaskMove where
  level := 5
  source := 544623
  destination := 44015
  witness := ⟨#[1, 0, 2, 5, 4, 6, 3], #[1, 0, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 317. -/
def maskMove317 : CheckedMaskMove where
  level := 5
  source := 544639
  destination := 44543
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 318. -/
def maskMove318 : CheckedMaskMove where
  level := 5
  source := 551759
  destination := 44283
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 319. -/
def maskMove319 : CheckedMaskMove where
  level := 5
  source := 551759
  destination := 44283
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 320. -/
def maskMove320 : CheckedMaskMove where
  level := 5
  source := 551775
  destination := 44541
  witness := ⟨#[1, 3, 0, 6, 2, 4, 5], #[2, 0, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 321. -/
def maskMove321 : CheckedMaskMove where
  level := 5
  source := 551791
  destination := 44539
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 322. -/
def maskMove322 : CheckedMaskMove where
  level := 5
  source := 551807
  destination := 44927
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 323. -/
def maskMove323 : CheckedMaskMove where
  level := 5
  source := 552783
  destination := 44539
  witness := ⟨#[2, 1, 0, 5, 3, 6, 4], #[2, 1, 0, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 324. -/
def maskMove324 : CheckedMaskMove where
  level := 5
  source := 552799
  destination := 48891
  witness := ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 325. -/
def maskMove325 : CheckedMaskMove where
  level := 5
  source := 552799
  destination := 48891
  witness := ⟨#[1, 2, 0, 6, 3, 5, 4], #[2, 0, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 326. -/
def maskMove326 : CheckedMaskMove where
  level := 5
  source := 552815
  destination := 48631
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 327. -/
def maskMove327 : CheckedMaskMove where
  level := 5
  source := 552815
  destination := 48631
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 328. -/
def maskMove328 : CheckedMaskMove where
  level := 5
  source := 552831
  destination := 48895
  witness := ⟨#[0, 2, 1, 6, 4, 5, 3], #[0, 2, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 329. -/
def maskMove329 : CheckedMaskMove where
  level := 5
  source := 592207
  destination := 39658
  witness := ⟨#[2, 3, 4, 0, 1, 6, 5], #[3, 4, 0, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 330. -/
def maskMove330 : CheckedMaskMove where
  level := 5
  source := 592207
  destination := 39658
  witness := ⟨#[2, 4, 3, 1, 0, 5, 6], #[4, 3, 0, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 331. -/
def maskMove331 : CheckedMaskMove where
  level := 5
  source := 592223
  destination := 44009
  witness := ⟨#[1, 4, 3, 2, 0, 5, 6], #[4, 0, 3, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 332. -/
def maskMove332 : CheckedMaskMove where
  level := 5
  source := 592239
  destination := 44009
  witness := ⟨#[1, 3, 4, 0, 2, 6, 5], #[3, 0, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 333. -/
def maskMove333 : CheckedMaskMove where
  level := 5
  source := 592255
  destination := 44351
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 334. -/
def maskMove334 : CheckedMaskMove where
  level := 5
  source := 592255
  destination := 44351
  witness := ⟨#[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 335. -/
def maskMove335 : CheckedMaskMove where
  level := 5
  source := 592719
  destination := 44462
  witness := ⟨#[3, 0, 4, 1, 2, 6, 5], #[1, 3, 4, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 336. -/
def maskMove336 : CheckedMaskMove where
  level := 5
  source := 592735
  destination := 59063
  witness := ⟨#[0, 1, 5, 2, 3, 6, 4], #[0, 1, 3, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 337. -/
def maskMove337 : CheckedMaskMove where
  level := 5
  source := 592735
  destination := 59063
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 338. -/
def maskMove338 : CheckedMaskMove where
  level := 5
  source := 592751
  destination := 48758
  witness := ⟨#[2, 0, 5, 1, 3, 6, 4], #[1, 3, 0, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 339. -/
def maskMove339 : CheckedMaskMove where
  level := 5
  source := 592767
  destination := 59071
  witness := ⟨#[0, 1, 5, 2, 3, 6, 4], #[0, 1, 3, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 340. -/
def maskMove340 : CheckedMaskMove where
  level := 5
  source := 592767
  destination := 59071
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 341. -/
def maskMove341 : CheckedMaskMove where
  level := 5
  source := 593231
  destination := 44012
  witness := ⟨#[3, 1, 4, 0, 2, 6, 5], #[3, 1, 4, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 342. -/
def maskMove342 : CheckedMaskMove where
  level := 5
  source := 593247
  destination := 48695
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 343. -/
def maskMove343 : CheckedMaskMove where
  level := 5
  source := 593263
  destination := 48113
  witness := ⟨#[1, 2, 5, 0, 3, 6, 4], #[3, 0, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 344. -/
def maskMove344 : CheckedMaskMove where
  level := 5
  source := 593263
  destination := 48113
  witness := ⟨#[1, 2, 5, 0, 4, 6, 3], #[3, 0, 1, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 345. -/
def maskMove345 : CheckedMaskMove where
  level := 5
  source := 593279
  destination := 48703
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 346. -/
def maskMove346 : CheckedMaskMove where
  level := 5
  source := 593279
  destination := 48703
  witness := ⟨#[0, 2, 5, 1, 4, 6, 3], #[0, 3, 1, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 347. -/
def maskMove347 : CheckedMaskMove where
  level := 5
  source := 593743
  destination := 44478
  witness := ⟨#[3, 0, 4, 1, 2, 6, 5], #[1, 3, 4, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 348. -/
def maskMove348 : CheckedMaskMove where
  level := 5
  source := 593759
  destination := 59133
  witness := ⟨#[1, 0, 5, 2, 3, 6, 4], #[1, 0, 3, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 349. -/
def maskMove349 : CheckedMaskMove where
  level := 5
  source := 593759
  destination := 59133
  witness := ⟨#[1, 0, 6, 2, 3, 5, 4], #[1, 0, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 350. -/
def maskMove350 : CheckedMaskMove where
  level := 5
  source := 593775
  destination := 48766
  witness := ⟨#[2, 0, 5, 1, 3, 6, 4], #[1, 3, 0, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 351. -/
def maskMove351 : CheckedMaskMove where
  level := 5
  source := 593775
  destination := 48766
  witness := ⟨#[2, 0, 5, 1, 4, 6, 3], #[1, 3, 0, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 352. -/
def maskMove352 : CheckedMaskMove where
  level := 5
  source := 593791
  destination := 59327
  witness := ⟨#[0, 1, 5, 2, 3, 6, 4], #[0, 1, 3, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 353. -/
def maskMove353 : CheckedMaskMove where
  level := 5
  source := 593791
  destination := 59327
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 354. -/
def maskMove354 : CheckedMaskMove where
  level := 5
  source := 593791
  destination := 59327
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 355. -/
def maskMove355 : CheckedMaskMove where
  level := 5
  source := 593791
  destination := 59327
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 356. -/
def maskMove356 : CheckedMaskMove where
  level := 5
  source := 600399
  destination := 44012
  witness := ⟨#[3, 4, 1, 2, 0, 5, 6], #[4, 2, 3, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 357. -/
def maskMove357 : CheckedMaskMove where
  level := 5
  source := 600415
  destination := 48113
  witness := ⟨#[1, 5, 2, 3, 0, 4, 6], #[4, 0, 2, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 358. -/
def maskMove358 : CheckedMaskMove where
  level := 5
  source := 600415
  destination := 48113
  witness := ⟨#[1, 5, 2, 4, 0, 3, 6], #[4, 0, 2, 5, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 359. -/
def maskMove359 : CheckedMaskMove where
  level := 5
  source := 600431
  destination := 48695
  witness := ⟨#[0, 5, 2, 3, 1, 4, 6], #[0, 4, 2, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 360. -/
def maskMove360 : CheckedMaskMove where
  level := 5
  source := 600447
  destination := 48703
  witness := ⟨#[0, 5, 2, 3, 1, 4, 6], #[0, 4, 2, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 361. -/
def maskMove361 : CheckedMaskMove where
  level := 5
  source := 600447
  destination := 48703
  witness := ⟨#[0, 5, 2, 4, 1, 3, 6], #[0, 4, 2, 5, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 362. -/
def maskMove362 : CheckedMaskMove where
  level := 5
  source := 600911
  destination := 111594
  witness := ⟨#[2, 4, 1, 5, 0, 3, 6], #[4, 2, 0, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 363. -/
def maskMove363 : CheckedMaskMove where
  level := 5
  source := 600911
  destination := 111594
  witness := ⟨#[4, 2, 1, 3, 0, 5, 6], #[4, 2, 1, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 364. -/
def maskMove364 : CheckedMaskMove where
  level := 5
  source := 600927
  destination := 113641
  witness := ⟨#[1, 4, 2, 5, 0, 3, 6], #[4, 0, 2, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 365. -/
def maskMove365 : CheckedMaskMove where
  level := 5
  source := 600927
  destination := 113641
  witness := ⟨#[1, 4, 3, 5, 0, 2, 6], #[4, 0, 5, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 366. -/
def maskMove366 : CheckedMaskMove where
  level := 5
  source := 600943
  destination := 113979
  witness := ⟨#[0, 4, 2, 5, 1, 3, 6], #[0, 4, 2, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 367. -/
def maskMove367 : CheckedMaskMove where
  level := 5
  source := 600959
  destination := 113983
  witness := ⟨#[0, 4, 2, 5, 1, 3, 6], #[0, 4, 2, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 368. -/
def maskMove368 : CheckedMaskMove where
  level := 5
  source := 600959
  destination := 113983
  witness := ⟨#[0, 4, 3, 5, 1, 2, 6], #[0, 4, 5, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 369. -/
def maskMove369 : CheckedMaskMove where
  level := 5
  source := 601423
  destination := 113963
  witness := ⟨#[4, 0, 2, 3, 1, 5, 6], #[1, 4, 2, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 370. -/
def maskMove370 : CheckedMaskMove where
  level := 5
  source := 601423
  destination := 113963
  witness := ⟨#[4, 2, 0, 1, 3, 6, 5], #[2, 3, 1, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 371. -/
def maskMove371 : CheckedMaskMove where
  level := 5
  source := 601439
  destination := 375911
  witness := ⟨#[2, 0, 3, 4, 1, 5, 6], #[1, 4, 0, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 372. -/
def maskMove372 : CheckedMaskMove where
  level := 5
  source := 601439
  destination := 375911
  witness := ⟨#[2, 0, 3, 5, 1, 4, 6], #[1, 4, 0, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 373. -/
def maskMove373 : CheckedMaskMove where
  level := 5
  source := 601455
  destination := 375911
  witness := ⟨#[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 374. -/
def maskMove374 : CheckedMaskMove where
  level := 5
  source := 601455
  destination := 375911
  witness := ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 375. -/
def maskMove375 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 376. -/
def maskMove376 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 377. -/
def maskMove377 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 378. -/
def maskMove378 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 379. -/
def maskMove379 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 380. -/
def maskMove380 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 381. -/
def maskMove381 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 3, 1, 6, 4, 2, 5], #[0, 2, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 382. -/
def maskMove382 : CheckedMaskMove where
  level := 5
  source := 601471
  destination := 378111
  witness := ⟨#[0, 3, 1, 6, 5, 2, 4], #[0, 2, 5, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 383. -/
def maskMove383 : CheckedMaskMove where
  level := 5
  source := 601935
  destination := 113979
  witness := ⟨#[4, 0, 2, 3, 1, 5, 6], #[1, 4, 2, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003


/-- The checked mask and mark relabeling witness at position 384. -/
def maskMove384 : CheckedMaskMove where
  level := 5
  source := 601951
  destination := 375919
  witness := ⟨#[2, 0, 3, 5, 1, 4, 6], #[1, 4, 0, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 385. -/
def maskMove385 : CheckedMaskMove where
  level := 5
  source := 601951
  destination := 375919
  witness := ⟨#[2, 0, 4, 5, 1, 3, 6], #[1, 4, 0, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 386. -/
def maskMove386 : CheckedMaskMove where
  level := 5
  source := 601967
  destination := 378359
  witness := ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 387. -/
def maskMove387 : CheckedMaskMove where
  level := 5
  source := 601967
  destination := 378359
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 388. -/
def maskMove388 : CheckedMaskMove where
  level := 5
  source := 601967
  destination := 378359
  witness := ⟨#[1, 0, 3, 4, 2, 5, 6], #[1, 0, 4, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 389. -/
def maskMove389 : CheckedMaskMove where
  level := 5
  source := 601967
  destination := 378359
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 390. -/
def maskMove390 : CheckedMaskMove where
  level := 5
  source := 601983
  destination := 378367
  witness := ⟨#[0, 1, 3, 5, 2, 4, 6], #[0, 1, 4, 2, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 391. -/
def maskMove391 : CheckedMaskMove where
  level := 5
  source := 601983
  destination := 378367
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 392. -/
def maskMove392 : CheckedMaskMove where
  level := 5
  source := 601983
  destination := 378367
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 393. -/
def maskMove393 : CheckedMaskMove where
  level := 5
  source := 601983
  destination := 378367
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 394. -/
def maskMove394 : CheckedMaskMove where
  level := 5
  source := 608591
  destination := 44462
  witness := ⟨#[3, 4, 0, 2, 1, 5, 6], #[2, 4, 3, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 395. -/
def maskMove395 : CheckedMaskMove where
  level := 5
  source := 608607
  destination := 48758
  witness := ⟨#[2, 5, 0, 3, 1, 4, 6], #[2, 4, 0, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 396. -/
def maskMove396 : CheckedMaskMove where
  level := 5
  source := 608623
  destination := 59063
  witness := ⟨#[0, 5, 1, 3, 2, 4, 6], #[0, 2, 4, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 397. -/
def maskMove397 : CheckedMaskMove where
  level := 5
  source := 608623
  destination := 59063
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 398. -/
def maskMove398 : CheckedMaskMove where
  level := 5
  source := 608639
  destination := 59071
  witness := ⟨#[0, 5, 1, 3, 2, 4, 6], #[0, 2, 4, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 399. -/
def maskMove399 : CheckedMaskMove where
  level := 5
  source := 608639
  destination := 59071
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 400. -/
def maskMove400 : CheckedMaskMove where
  level := 5
  source := 609103
  destination := 111982
  witness := ⟨#[4, 0, 2, 1, 3, 6, 5], #[1, 3, 2, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 401. -/
def maskMove401 : CheckedMaskMove where
  level := 5
  source := 609103
  destination := 111982
  witness := ⟨#[4, 2, 0, 3, 1, 5, 6], #[2, 4, 1, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 402. -/
def maskMove402 : CheckedMaskMove where
  level := 5
  source := 609119
  destination := 114042
  witness := ⟨#[2, 4, 0, 5, 1, 3, 6], #[2, 4, 0, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 403. -/
def maskMove403 : CheckedMaskMove where
  level := 5
  source := 609135
  destination := 114042
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 404. -/
def maskMove404 : CheckedMaskMove where
  level := 5
  source := 609151
  destination := 120639
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 405. -/
def maskMove405 : CheckedMaskMove where
  level := 5
  source := 609151
  destination := 120639
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 406. -/
def maskMove406 : CheckedMaskMove where
  level := 5
  source := 609151
  destination := 120639
  witness := ⟨#[0, 4, 1, 5, 2, 3, 6], #[0, 2, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 407. -/
def maskMove407 : CheckedMaskMove where
  level := 5
  source := 609151
  destination := 120639
  witness := ⟨#[0, 4, 1, 6, 3, 2, 5], #[0, 2, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 408. -/
def maskMove408 : CheckedMaskMove where
  level := 5
  source := 609615
  destination := 111594
  witness := ⟨#[2, 1, 4, 0, 5, 6, 3], #[3, 1, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 409. -/
def maskMove409 : CheckedMaskMove where
  level := 5
  source := 609615
  destination := 111594
  witness := ⟨#[4, 1, 2, 0, 3, 6, 5], #[3, 1, 2, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 410. -/
def maskMove410 : CheckedMaskMove where
  level := 5
  source := 609631
  destination := 113979
  witness := ⟨#[0, 2, 4, 1, 5, 6, 3], #[0, 3, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 411. -/
def maskMove411 : CheckedMaskMove where
  level := 5
  source := 609647
  destination := 113641
  witness := ⟨#[1, 2, 4, 0, 5, 6, 3], #[3, 0, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 412. -/
def maskMove412 : CheckedMaskMove where
  level := 5
  source := 609647
  destination := 113641
  witness := ⟨#[1, 3, 4, 0, 5, 6, 2], #[3, 0, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 413. -/
def maskMove413 : CheckedMaskMove where
  level := 5
  source := 609663
  destination := 113983
  witness := ⟨#[0, 2, 4, 1, 5, 6, 3], #[0, 3, 1, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 414. -/
def maskMove414 : CheckedMaskMove where
  level := 5
  source := 609663
  destination := 113983
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 415. -/
def maskMove415 : CheckedMaskMove where
  level := 5
  source := 610127
  destination := 111998
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 416. -/
def maskMove416 : CheckedMaskMove where
  level := 5
  source := 610127
  destination := 111998
  witness := ⟨#[4, 0, 2, 1, 3, 6, 5], #[1, 3, 2, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 417. -/
def maskMove417 : CheckedMaskMove where
  level := 5
  source := 610143
  destination := 120701
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 418. -/
def maskMove418 : CheckedMaskMove where
  level := 5
  source := 610143
  destination := 120701
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 419. -/
def maskMove419 : CheckedMaskMove where
  level := 5
  source := 610159
  destination := 114046
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 420. -/
def maskMove420 : CheckedMaskMove where
  level := 5
  source := 610175
  destination := 120703
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 421. -/
def maskMove421 : CheckedMaskMove where
  level := 5
  source := 616783
  destination := 44478
  witness := ⟨#[3, 4, 0, 2, 1, 5, 6], #[2, 4, 3, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 422. -/
def maskMove422 : CheckedMaskMove where
  level := 5
  source := 616799
  destination := 48766
  witness := ⟨#[2, 5, 0, 3, 1, 4, 6], #[2, 4, 0, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 423. -/
def maskMove423 : CheckedMaskMove where
  level := 5
  source := 616799
  destination := 48766
  witness := ⟨#[2, 5, 0, 4, 1, 3, 6], #[2, 4, 0, 5, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 424. -/
def maskMove424 : CheckedMaskMove where
  level := 5
  source := 616815
  destination := 59133
  witness := ⟨#[1, 5, 0, 3, 2, 4, 6], #[2, 0, 4, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 425. -/
def maskMove425 : CheckedMaskMove where
  level := 5
  source := 616815
  destination := 59133
  witness := ⟨#[1, 6, 0, 3, 2, 4, 5], #[2, 0, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 426. -/
def maskMove426 : CheckedMaskMove where
  level := 5
  source := 616831
  destination := 59327
  witness := ⟨#[0, 5, 1, 3, 2, 4, 6], #[0, 2, 4, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 427. -/
def maskMove427 : CheckedMaskMove where
  level := 5
  source := 616831
  destination := 59327
  witness := ⟨#[0, 5, 1, 4, 2, 3, 6], #[0, 2, 4, 5, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 428. -/
def maskMove428 : CheckedMaskMove where
  level := 5
  source := 616831
  destination := 59327
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 429. -/
def maskMove429 : CheckedMaskMove where
  level := 5
  source := 616831
  destination := 59327
  witness := ⟨#[0, 6, 1, 4, 2, 3, 5], #[0, 2, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 430. -/
def maskMove430 : CheckedMaskMove where
  level := 5
  source := 617295
  destination := 111998
  witness := ⟨#[2, 4, 0, 5, 1, 3, 6], #[2, 4, 0, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 431. -/
def maskMove431 : CheckedMaskMove where
  level := 5
  source := 617295
  destination := 111998
  witness := ⟨#[4, 2, 0, 3, 1, 5, 6], #[2, 4, 1, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 432. -/
def maskMove432 : CheckedMaskMove where
  level := 5
  source := 617311
  destination := 114046
  witness := ⟨#[2, 4, 0, 5, 1, 3, 6], #[2, 4, 0, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 433. -/
def maskMove433 : CheckedMaskMove where
  level := 5
  source := 617327
  destination := 120701
  witness := ⟨#[0, 4, 1, 6, 3, 2, 5], #[0, 2, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 434. -/
def maskMove434 : CheckedMaskMove where
  level := 5
  source := 617327
  destination := 120701
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 435. -/
def maskMove435 : CheckedMaskMove where
  level := 5
  source := 617343
  destination := 120703
  witness := ⟨#[0, 4, 1, 6, 3, 2, 5], #[0, 2, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 436. -/
def maskMove436 : CheckedMaskMove where
  level := 5
  source := 617807
  destination := 113979
  witness := ⟨#[4, 2, 0, 1, 3, 6, 5], #[2, 3, 1, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 437. -/
def maskMove437 : CheckedMaskMove where
  level := 5
  source := 617823
  destination := 378359
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 438. -/
def maskMove438 : CheckedMaskMove where
  level := 5
  source := 617823
  destination := 378359
  witness := ⟨#[0, 3, 1, 6, 5, 2, 4], #[0, 2, 5, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 439. -/
def maskMove439 : CheckedMaskMove where
  level := 5
  source := 617823
  destination := 378359
  witness := ⟨#[1, 3, 0, 2, 4, 6, 5], #[2, 0, 3, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 440. -/
def maskMove440 : CheckedMaskMove where
  level := 5
  source := 617823
  destination := 378359
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 441. -/
def maskMove441 : CheckedMaskMove where
  level := 5
  source := 617839
  destination := 375919
  witness := ⟨#[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 442. -/
def maskMove442 : CheckedMaskMove where
  level := 5
  source := 617839
  destination := 375919
  witness := ⟨#[2, 4, 0, 1, 5, 6, 3], #[2, 3, 0, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 443. -/
def maskMove443 : CheckedMaskMove where
  level := 5
  source := 617855
  destination := 378367
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 444. -/
def maskMove444 : CheckedMaskMove where
  level := 5
  source := 617855
  destination := 378367
  witness := ⟨#[0, 3, 1, 6, 5, 2, 4], #[0, 2, 5, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 445. -/
def maskMove445 : CheckedMaskMove where
  level := 5
  source := 617855
  destination := 378367
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 446. -/
def maskMove446 : CheckedMaskMove where
  level := 5
  source := 617855
  destination := 378367
  witness := ⟨#[0, 4, 1, 6, 5, 2, 3], #[0, 2, 5, 6, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 447. -/
def maskMove447 : CheckedMaskMove where
  level := 5
  source := 618319
  destination := 120701
  witness := ⟨#[4, 0, 1, 2, 3, 6, 5], #[1, 2, 3, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 448. -/
def maskMove448 : CheckedMaskMove where
  level := 5
  source := 618319
  destination := 120701
  witness := ⟨#[4, 1, 0, 3, 2, 5, 6], #[2, 1, 4, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 449. -/
def maskMove449 : CheckedMaskMove where
  level := 5
  source := 618335
  destination := 380407
  witness := ⟨#[0, 3, 1, 6, 5, 2, 4], #[0, 2, 5, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 450. -/
def maskMove450 : CheckedMaskMove where
  level := 5
  source := 618335
  destination := 380407
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 451. -/
def maskMove451 : CheckedMaskMove where
  level := 5
  source := 618351
  destination := 380407
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 452. -/
def maskMove452 : CheckedMaskMove where
  level := 5
  source := 618351
  destination := 380407
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 453. -/
def maskMove453 : CheckedMaskMove where
  level := 5
  source := 618367
  destination := 380415
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 454. -/
def maskMove454 : CheckedMaskMove where
  level := 5
  source := 618367
  destination := 380415
  witness := ⟨#[0, 3, 1, 6, 5, 2, 4], #[0, 2, 5, 1, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 455. -/
def maskMove455 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 456. -/
def maskMove456 : CheckedMaskMove where
  level := 5
  source := 657759
  destination := 43823
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 457. -/
def maskMove457 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 458. -/
def maskMove458 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 459. -/
def maskMove459 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 460. -/
def maskMove460 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 461. -/
def maskMove461 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 462. -/
def maskMove462 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 463. -/
def maskMove463 : CheckedMaskMove where
  level := 5
  source := 657791
  destination := 43839
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 464. -/
def maskMove464 : CheckedMaskMove where
  level := 5
  source := 658255
  destination := 43894
  witness := ⟨#[2, 0, 5, 1, 3, 6, 4], #[1, 3, 0, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 465. -/
def maskMove465 : CheckedMaskMove where
  level := 5
  source := 658271
  destination := 44859
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 466. -/
def maskMove466 : CheckedMaskMove where
  level := 5
  source := 658287
  destination := 44025
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 467. -/
def maskMove467 : CheckedMaskMove where
  level := 5
  source := 658287
  destination := 44025
  witness := ⟨#[1, 0, 5, 2, 4, 6, 3], #[1, 0, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 468. -/
def maskMove468 : CheckedMaskMove where
  level := 5
  source := 658303
  destination := 44863
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 469. -/
def maskMove469 : CheckedMaskMove where
  level := 5
  source := 658303
  destination := 44863
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 470. -/
def maskMove470 : CheckedMaskMove where
  level := 5
  source := 658783
  destination := 43901
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 471. -/
def maskMove471 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 472. -/
def maskMove472 : CheckedMaskMove where
  level := 5
  source := 658815
  destination := 43903
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 473. -/
def maskMove473 : CheckedMaskMove where
  level := 5
  source := 659279
  destination := 43901
  witness := ⟨#[1, 0, 5, 2, 4, 6, 3], #[1, 0, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 474. -/
def maskMove474 : CheckedMaskMove where
  level := 5
  source := 659295
  destination := 44925
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 475. -/
def maskMove475 : CheckedMaskMove where
  level := 5
  source := 659295
  destination := 44925
  witness := ⟨#[1, 0, 5, 2, 4, 6, 3], #[1, 0, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 476. -/
def maskMove476 : CheckedMaskMove where
  level := 5
  source := 659311
  destination := 44027
  witness := ⟨#[1, 0, 4, 3, 5, 6, 2], #[1, 0, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 477. -/
def maskMove477 : CheckedMaskMove where
  level := 5
  source := 659327
  destination := 44927
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 478. -/
def maskMove478 : CheckedMaskMove where
  level := 5
  source := 666447
  destination := 111981
  witness := ⟨#[4, 0, 1, 2, 3, 6, 5], #[1, 2, 3, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 479. -/
def maskMove479 : CheckedMaskMove where
  level := 5
  source := 666447
  destination := 111981
  witness := ⟨#[4, 1, 0, 3, 2, 6, 5], #[2, 1, 4, 3, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 480. -/
def maskMove480 : CheckedMaskMove where
  level := 5
  source := 666463
  destination := 120443
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 481. -/
def maskMove481 : CheckedMaskMove where
  level := 5
  source := 666463
  destination := 120443
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 482. -/
def maskMove482 : CheckedMaskMove where
  level := 5
  source := 666479
  destination := 114035
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 483. -/
def maskMove483 : CheckedMaskMove where
  level := 5
  source := 666479
  destination := 114035
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 484. -/
def maskMove484 : CheckedMaskMove where
  level := 5
  source := 666495
  destination := 120447
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 485. -/
def maskMove485 : CheckedMaskMove where
  level := 5
  source := 666495
  destination := 120447
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 486. -/
def maskMove486 : CheckedMaskMove where
  level := 5
  source := 667471
  destination := 111991
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 487. -/
def maskMove487 : CheckedMaskMove where
  level := 5
  source := 667487
  destination := 120571
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 488. -/
def maskMove488 : CheckedMaskMove where
  level := 5
  source := 667503
  destination := 114039
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 489. -/
def maskMove489 : CheckedMaskMove where
  level := 5
  source := 667519
  destination := 120575
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 490. -/
def maskMove490 : CheckedMaskMove where
  level := 5
  source := 667519
  destination := 120575
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 491. -/
def maskMove491 : CheckedMaskMove where
  level := 5
  source := 674143
  destination := 43901
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 492. -/
def maskMove492 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 493. -/
def maskMove493 : CheckedMaskMove where
  level := 5
  source := 674175
  destination := 43903
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 494. -/
def maskMove494 : CheckedMaskMove where
  level := 5
  source := 674639
  destination := 48053
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 495. -/
def maskMove495 : CheckedMaskMove where
  level := 5
  source := 674655
  destination := 48829
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 496. -/
def maskMove496 : CheckedMaskMove where
  level := 5
  source := 674671
  destination := 48117
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 497. -/
def maskMove497 : CheckedMaskMove where
  level := 5
  source := 674687
  destination := 48831
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 498. -/
def maskMove498 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 499. -/
def maskMove499 : CheckedMaskMove where
  level := 5
  source := 675167
  destination := 44030
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 500. -/
def maskMove500 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 501. -/
def maskMove501 : CheckedMaskMove where
  level := 5
  source := 675199
  destination := 44031
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 502. -/
def maskMove502 : CheckedMaskMove where
  level := 5
  source := 675663
  destination := 48055
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 503. -/
def maskMove503 : CheckedMaskMove where
  level := 5
  source := 675663
  destination := 48055
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 504. -/
def maskMove504 : CheckedMaskMove where
  level := 5
  source := 675679
  destination := 48893
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 505. -/
def maskMove505 : CheckedMaskMove where
  level := 5
  source := 675695
  destination := 48119
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 506. -/
def maskMove506 : CheckedMaskMove where
  level := 5
  source := 675695
  destination := 48119
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 507. -/
def maskMove507 : CheckedMaskMove where
  level := 5
  source := 675711
  destination := 48895
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 508. -/
def maskMove508 : CheckedMaskMove where
  level := 5
  source := 682831
  destination := 111991
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 509. -/
def maskMove509 : CheckedMaskMove where
  level := 5
  source := 682847
  destination := 120571
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 510. -/
def maskMove510 : CheckedMaskMove where
  level := 5
  source := 682863
  destination := 114039
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 511. -/
def maskMove511 : CheckedMaskMove where
  level := 5
  source := 682879
  destination := 120575
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004


/-- The checked mask and mark relabeling witness at position 512. -/
def maskMove512 : CheckedMaskMove where
  level := 5
  source := 682879
  destination := 120575
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 513. -/
def maskMove513 : CheckedMaskMove where
  level := 5
  source := 683855
  destination := 112119
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 514. -/
def maskMove514 : CheckedMaskMove where
  level := 5
  source := 683855
  destination := 112119
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 515. -/
def maskMove515 : CheckedMaskMove where
  level := 5
  source := 683855
  destination := 112119
  witness := ⟨#[3, 0, 1, 4, 5, 6, 2], #[1, 2, 6, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 516. -/
def maskMove516 : CheckedMaskMove where
  level := 5
  source := 683855
  destination := 112119
  witness := ⟨#[3, 1, 0, 5, 4, 6, 2], #[2, 1, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 517. -/
def maskMove517 : CheckedMaskMove where
  level := 5
  source := 683871
  destination := 122619
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 518. -/
def maskMove518 : CheckedMaskMove where
  level := 5
  source := 683871
  destination := 122619
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 519. -/
def maskMove519 : CheckedMaskMove where
  level := 5
  source := 683887
  destination := 114167
  witness := ⟨#[2, 0, 1, 4, 5, 6, 3], #[1, 2, 0, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 520. -/
def maskMove520 : CheckedMaskMove where
  level := 5
  source := 683887
  destination := 114167
  witness := ⟨#[2, 1, 0, 5, 4, 6, 3], #[2, 1, 0, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 521. -/
def maskMove521 : CheckedMaskMove where
  level := 5
  source := 683887
  destination := 114167
  witness := ⟨#[3, 0, 1, 4, 5, 6, 2], #[1, 2, 6, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 522. -/
def maskMove522 : CheckedMaskMove where
  level := 5
  source := 683887
  destination := 114167
  witness := ⟨#[3, 1, 0, 5, 4, 6, 2], #[2, 1, 6, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 523. -/
def maskMove523 : CheckedMaskMove where
  level := 5
  source := 683903
  destination := 122623
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 524. -/
def maskMove524 : CheckedMaskMove where
  level := 5
  source := 683903
  destination := 122623
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 525. -/
def maskMove525 : CheckedMaskMove where
  level := 5
  source := 683903
  destination := 122623
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 526. -/
def maskMove526 : CheckedMaskMove where
  level := 5
  source := 683903
  destination := 122623
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 527. -/
def maskMove527 : CheckedMaskMove where
  level := 5
  source := 683903
  destination := 122623
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 528. -/
def maskMove528 : CheckedMaskMove where
  level := 5
  source := 683903
  destination := 122623
  witness := ⟨#[0, 3, 2, 6, 5, 4, 1], #[0, 6, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 529. -/
def maskMove529 : CheckedMaskMove where
  level := 5
  source := 723279
  destination := 39674
  witness := ⟨#[2, 3, 4, 0, 1, 6, 5], #[3, 4, 0, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 530. -/
def maskMove530 : CheckedMaskMove where
  level := 5
  source := 723295
  destination := 44537
  witness := ⟨#[1, 3, 4, 0, 2, 6, 5], #[3, 0, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 531. -/
def maskMove531 : CheckedMaskMove where
  level := 5
  source := 723311
  destination := 44025
  witness := ⟨#[1, 2, 5, 0, 3, 6, 4], #[3, 0, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 532. -/
def maskMove532 : CheckedMaskMove where
  level := 5
  source := 723311
  destination := 44025
  witness := ⟨#[1, 3, 4, 0, 2, 6, 5], #[3, 0, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 533. -/
def maskMove533 : CheckedMaskMove where
  level := 5
  source := 723327
  destination := 44863
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 534. -/
def maskMove534 : CheckedMaskMove where
  level := 5
  source := 723327
  destination := 44863
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 535. -/
def maskMove535 : CheckedMaskMove where
  level := 5
  source := 723791
  destination := 44540
  witness := ⟨#[3, 1, 4, 0, 2, 6, 5], #[3, 1, 4, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 536. -/
def maskMove536 : CheckedMaskMove where
  level := 5
  source := 723807
  destination := 61177
  witness := ⟨#[1, 2, 5, 0, 3, 6, 4], #[3, 0, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 537. -/
def maskMove537 : CheckedMaskMove where
  level := 5
  source := 723807
  destination := 61177
  witness := ⟨#[1, 2, 6, 0, 3, 5, 4], #[3, 0, 1, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 538. -/
def maskMove538 : CheckedMaskMove where
  level := 5
  source := 723823
  destination := 48890
  witness := ⟨#[2, 0, 5, 1, 4, 6, 3], #[1, 3, 0, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 539. -/
def maskMove539 : CheckedMaskMove where
  level := 5
  source := 723823
  destination := 48890
  witness := ⟨#[2, 1, 5, 0, 3, 6, 4], #[3, 1, 0, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 540. -/
def maskMove540 : CheckedMaskMove where
  level := 5
  source := 723839
  destination := 61247
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 541. -/
def maskMove541 : CheckedMaskMove where
  level := 5
  source := 723839
  destination := 61247
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 542. -/
def maskMove542 : CheckedMaskMove where
  level := 5
  source := 723839
  destination := 61247
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 543. -/
def maskMove543 : CheckedMaskMove where
  level := 5
  source := 723839
  destination := 61247
  witness := ⟨#[0, 2, 6, 1, 3, 5, 4], #[0, 3, 1, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 544. -/
def maskMove544 : CheckedMaskMove where
  level := 5
  source := 724303
  destination := 44026
  witness := ⟨#[2, 1, 5, 0, 3, 6, 4], #[3, 1, 0, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 545. -/
def maskMove545 : CheckedMaskMove where
  level := 5
  source := 724319
  destination := 48827
  witness := ⟨#[0, 2, 5, 1, 4, 6, 3], #[0, 3, 1, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 546. -/
def maskMove546 : CheckedMaskMove where
  level := 5
  source := 724335
  destination := 48117
  witness := ⟨#[1, 2, 5, 0, 4, 6, 3], #[3, 0, 1, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 547. -/
def maskMove547 : CheckedMaskMove where
  level := 5
  source := 724351
  destination := 48831
  witness := ⟨#[0, 2, 5, 1, 4, 6, 3], #[0, 3, 1, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 548. -/
def maskMove548 : CheckedMaskMove where
  level := 5
  source := 724815
  destination := 44926
  witness := ⟨#[2, 0, 5, 1, 3, 6, 4], #[1, 3, 0, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 549. -/
def maskMove549 : CheckedMaskMove where
  level := 5
  source := 724831
  destination := 61309
  witness := ⟨#[1, 0, 5, 2, 4, 6, 3], #[1, 0, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 550. -/
def maskMove550 : CheckedMaskMove where
  level := 5
  source := 724831
  destination := 61309
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 551. -/
def maskMove551 : CheckedMaskMove where
  level := 5
  source := 724847
  destination := 48894
  witness := ⟨#[2, 0, 5, 1, 4, 6, 3], #[1, 3, 0, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 552. -/
def maskMove552 : CheckedMaskMove where
  level := 5
  source := 724863
  destination := 61375
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 553. -/
def maskMove553 : CheckedMaskMove where
  level := 5
  source := 724863
  destination := 61375
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 554. -/
def maskMove554 : CheckedMaskMove where
  level := 5
  source := 731471
  destination := 48565
  witness := ⟨#[3, 4, 1, 0, 2, 6, 5], #[3, 2, 4, 0, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 555. -/
def maskMove555 : CheckedMaskMove where
  level := 5
  source := 731487
  destination := 114038
  witness := ⟨#[2, 4, 3, 0, 1, 5, 6], #[3, 4, 0, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 556. -/
def maskMove556 : CheckedMaskMove where
  level := 5
  source := 731503
  destination := 114035
  witness := ⟨#[2, 4, 1, 0, 3, 6, 5], #[3, 2, 0, 4, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 557. -/
def maskMove557 : CheckedMaskMove where
  level := 5
  source := 731503
  destination := 114035
  witness := ⟨#[2, 5, 0, 1, 3, 6, 4], #[2, 3, 0, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 558. -/
def maskMove558 : CheckedMaskMove where
  level := 5
  source := 731519
  destination := 120447
  witness := ⟨#[0, 4, 2, 1, 3, 6, 5], #[0, 3, 2, 4, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 559. -/
def maskMove559 : CheckedMaskMove where
  level := 5
  source := 731519
  destination := 120447
  witness := ⟨#[0, 5, 1, 2, 3, 6, 4], #[0, 2, 3, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 560. -/
def maskMove560 : CheckedMaskMove where
  level := 5
  source := 731983
  destination := 114044
  witness := ⟨#[4, 2, 3, 0, 1, 5, 6], #[3, 4, 1, 2, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 561. -/
def maskMove561 : CheckedMaskMove where
  level := 5
  source := 731999
  destination := 376058
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 562. -/
def maskMove562 : CheckedMaskMove where
  level := 5
  source := 731999
  destination := 376058
  witness := ⟨#[2, 3, 5, 0, 1, 4, 6], #[3, 4, 0, 1, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 563. -/
def maskMove563 : CheckedMaskMove where
  level := 5
  source := 732015
  destination := 380406
  witness := ⟨#[3, 0, 2, 1, 5, 6, 4], #[1, 3, 2, 0, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 564. -/
def maskMove564 : CheckedMaskMove where
  level := 5
  source := 732015
  destination := 380406
  witness := ⟨#[3, 1, 2, 0, 4, 6, 5], #[3, 1, 2, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 565. -/
def maskMove565 : CheckedMaskMove where
  level := 5
  source := 732031
  destination := 380735
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 566. -/
def maskMove566 : CheckedMaskMove where
  level := 5
  source := 732031
  destination := 380735
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 567. -/
def maskMove567 : CheckedMaskMove where
  level := 5
  source := 732031
  destination := 380735
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 568. -/
def maskMove568 : CheckedMaskMove where
  level := 5
  source := 732031
  destination := 380735
  witness := ⟨#[0, 3, 5, 1, 2, 4, 6], #[0, 3, 4, 1, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 569. -/
def maskMove569 : CheckedMaskMove where
  level := 5
  source := 732495
  destination := 114041
  witness := ⟨#[4, 2, 1, 0, 3, 6, 5], #[3, 2, 1, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 570. -/
def maskMove570 : CheckedMaskMove where
  level := 5
  source := 732511
  destination := 380279
  witness := ⟨#[0, 3, 2, 1, 5, 6, 4], #[0, 3, 2, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 571. -/
def maskMove571 : CheckedMaskMove where
  level := 5
  source := 732527
  destination := 376043
  witness := ⟨#[2, 3, 1, 0, 5, 6, 4], #[3, 2, 0, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 572. -/
def maskMove572 : CheckedMaskMove where
  level := 5
  source := 732527
  destination := 376043
  witness := ⟨#[2, 4, 0, 1, 5, 6, 3], #[2, 3, 0, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 573. -/
def maskMove573 : CheckedMaskMove where
  level := 5
  source := 732543
  destination := 380287
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 574. -/
def maskMove574 : CheckedMaskMove where
  level := 5
  source := 732543
  destination := 380287
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 575. -/
def maskMove575 : CheckedMaskMove where
  level := 5
  source := 732543
  destination := 380287
  witness := ⟨#[0, 3, 2, 1, 5, 6, 4], #[0, 3, 2, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 576. -/
def maskMove576 : CheckedMaskMove where
  level := 5
  source := 732543
  destination := 380287
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 577. -/
def maskMove577 : CheckedMaskMove where
  level := 5
  source := 733007
  destination := 120702
  witness := ⟨#[4, 0, 2, 1, 3, 6, 5], #[1, 3, 2, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 578. -/
def maskMove578 : CheckedMaskMove where
  level := 5
  source := 733023
  destination := 380797
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 579. -/
def maskMove579 : CheckedMaskMove where
  level := 5
  source := 733023
  destination := 380797
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 580. -/
def maskMove580 : CheckedMaskMove where
  level := 5
  source := 733039
  destination := 380411
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 581. -/
def maskMove581 : CheckedMaskMove where
  level := 5
  source := 733055
  destination := 380799
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 582. -/
def maskMove582 : CheckedMaskMove where
  level := 5
  source := 733055
  destination := 380799
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 583. -/
def maskMove583 : CheckedMaskMove where
  level := 5
  source := 739663
  destination := 48053
  witness := ⟨#[3, 4, 1, 0, 2, 6, 5], #[3, 2, 4, 0, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 584. -/
def maskMove584 : CheckedMaskMove where
  level := 5
  source := 739679
  destination := 111991
  witness := ⟨#[0, 5, 2, 1, 3, 6, 4], #[0, 3, 2, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 585. -/
def maskMove585 : CheckedMaskMove where
  level := 5
  source := 739695
  destination := 111595
  witness := ⟨#[1, 3, 4, 0, 5, 6, 2], #[3, 0, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 586. -/
def maskMove586 : CheckedMaskMove where
  level := 5
  source := 739695
  destination := 111595
  witness := ⟨#[1, 5, 2, 0, 3, 6, 4], #[3, 0, 2, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 587. -/
def maskMove587 : CheckedMaskMove where
  level := 5
  source := 739711
  destination := 111999
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 588. -/
def maskMove588 : CheckedMaskMove where
  level := 5
  source := 739711
  destination := 111999
  witness := ⟨#[0, 5, 2, 1, 3, 6, 4], #[0, 3, 2, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 589. -/
def maskMove589 : CheckedMaskMove where
  level := 5
  source := 740175
  destination := 112122
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 590. -/
def maskMove590 : CheckedMaskMove where
  level := 5
  source := 740175
  destination := 112122
  witness := ⟨#[4, 1, 2, 0, 3, 6, 5], #[3, 1, 2, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 591. -/
def maskMove591 : CheckedMaskMove where
  level := 5
  source := 740191
  destination := 122683
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 592. -/
def maskMove592 : CheckedMaskMove where
  level := 5
  source := 740207
  destination := 114170
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 593. -/
def maskMove593 : CheckedMaskMove where
  level := 5
  source := 740223
  destination := 122687
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 594. -/
def maskMove594 : CheckedMaskMove where
  level := 5
  source := 740223
  destination := 122687
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 595. -/
def maskMove595 : CheckedMaskMove where
  level := 5
  source := 740687
  destination := 111598
  witness := ⟨#[2, 1, 4, 0, 5, 6, 3], #[3, 1, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 596. -/
def maskMove596 : CheckedMaskMove where
  level := 5
  source := 740687
  destination := 111598
  witness := ⟨#[3, 1, 4, 0, 5, 6, 2], #[3, 1, 6, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 597. -/
def maskMove597 : CheckedMaskMove where
  level := 5
  source := 740703
  destination := 114045
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 598. -/
def maskMove598 : CheckedMaskMove where
  level := 5
  source := 740719
  destination := 113643
  witness := ⟨#[1, 3, 4, 0, 5, 6, 2], #[3, 0, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 599. -/
def maskMove599 : CheckedMaskMove where
  level := 5
  source := 740719
  destination := 113643
  witness := ⟨#[2, 3, 4, 0, 5, 6, 1], #[3, 6, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 600. -/
def maskMove600 : CheckedMaskMove where
  level := 5
  source := 740735
  destination := 114047
  witness := ⟨#[0, 3, 4, 1, 5, 6, 2], #[0, 3, 6, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 601. -/
def maskMove601 : CheckedMaskMove where
  level := 5
  source := 741199
  destination := 112126
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 602. -/
def maskMove602 : CheckedMaskMove where
  level := 5
  source := 741199
  destination := 112126
  witness := ⟨#[3, 0, 4, 1, 5, 6, 2], #[1, 3, 6, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 603. -/
def maskMove603 : CheckedMaskMove where
  level := 5
  source := 741215
  destination := 122749
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 604. -/
def maskMove604 : CheckedMaskMove where
  level := 5
  source := 741215
  destination := 122749
  witness := ⟨#[1, 0, 4, 2, 5, 6, 3], #[1, 0, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 605. -/
def maskMove605 : CheckedMaskMove where
  level := 5
  source := 741231
  destination := 114174
  witness := ⟨#[2, 0, 4, 1, 5, 6, 3], #[1, 3, 0, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 606. -/
def maskMove606 : CheckedMaskMove where
  level := 5
  source := 741231
  destination := 114174
  witness := ⟨#[3, 0, 4, 1, 5, 6, 2], #[1, 3, 6, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 607. -/
def maskMove607 : CheckedMaskMove where
  level := 5
  source := 741247
  destination := 122751
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 608. -/
def maskMove608 : CheckedMaskMove where
  level := 5
  source := 747855
  destination := 48829
  witness := ⟨#[3, 4, 0, 1, 2, 6, 5], #[2, 3, 4, 0, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 609. -/
def maskMove609 : CheckedMaskMove where
  level := 5
  source := 747871
  destination := 120571
  witness := ⟨#[1, 5, 0, 2, 3, 6, 4], #[2, 0, 3, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 610. -/
def maskMove610 : CheckedMaskMove where
  level := 5
  source := 747887
  destination := 114043
  witness := ⟨#[2, 5, 0, 1, 3, 6, 4], #[2, 3, 0, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 611. -/
def maskMove611 : CheckedMaskMove where
  level := 5
  source := 747903
  destination := 120703
  witness := ⟨#[0, 5, 1, 2, 3, 6, 4], #[0, 2, 3, 4, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 612. -/
def maskMove612 : CheckedMaskMove where
  level := 5
  source := 748367
  destination := 122683
  witness := ⟨#[4, 2, 0, 1, 3, 6, 5], #[2, 3, 1, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 613. -/
def maskMove613 : CheckedMaskMove where
  level := 5
  source := 748383
  destination := 384701
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 614. -/
def maskMove614 : CheckedMaskMove where
  level := 5
  source := 748383
  destination := 384701
  witness := ⟨#[3, 4, 0, 1, 2, 5, 6], #[2, 3, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 615. -/
def maskMove615 : CheckedMaskMove where
  level := 5
  source := 748399
  destination := 384501
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 616. -/
def maskMove616 : CheckedMaskMove where
  level := 5
  source := 748399
  destination := 384501
  witness := ⟨#[3, 0, 1, 2, 5, 6, 4], #[1, 2, 3, 0, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 617. -/
def maskMove617 : CheckedMaskMove where
  level := 5
  source := 748415
  destination := 384703
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 618. -/
def maskMove618 : CheckedMaskMove where
  level := 5
  source := 748415
  destination := 384703
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 619. -/
def maskMove619 : CheckedMaskMove where
  level := 5
  source := 748879
  destination := 114491
  witness := ⟨#[4, 2, 0, 1, 3, 6, 5], #[2, 3, 1, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 620. -/
def maskMove620 : CheckedMaskMove where
  level := 5
  source := 748879
  destination := 114491
  witness := ⟨#[5, 2, 0, 1, 3, 6, 4], #[2, 3, 1, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 621. -/
def maskMove621 : CheckedMaskMove where
  level := 5
  source := 748895
  destination := 380411
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 622. -/
def maskMove622 : CheckedMaskMove where
  level := 5
  source := 748911
  destination := 376047
  witness := ⟨#[2, 4, 0, 1, 5, 6, 3], #[2, 3, 0, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 623. -/
def maskMove623 : CheckedMaskMove where
  level := 5
  source := 748911
  destination := 376047
  witness := ⟨#[3, 4, 0, 1, 5, 6, 2], #[2, 3, 6, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 624. -/
def maskMove624 : CheckedMaskMove where
  level := 5
  source := 748927
  destination := 380415
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 625. -/
def maskMove625 : CheckedMaskMove where
  level := 5
  source := 748927
  destination := 380415
  witness := ⟨#[0, 4, 1, 2, 5, 6, 3], #[0, 2, 3, 6, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 626. -/
def maskMove626 : CheckedMaskMove where
  level := 5
  source := 749391
  destination := 128893
  witness := ⟨#[4, 0, 1, 2, 3, 6, 5], #[1, 2, 3, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 627. -/
def maskMove627 : CheckedMaskMove where
  level := 5
  source := 749391
  destination := 128893
  witness := ⟨#[5, 0, 1, 2, 3, 6, 4], #[1, 2, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 628. -/
def maskMove628 : CheckedMaskMove where
  level := 5
  source := 749407
  destination := 384765
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 629. -/
def maskMove629 : CheckedMaskMove where
  level := 5
  source := 749423
  destination := 384503
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 630. -/
def maskMove630 : CheckedMaskMove where
  level := 5
  source := 749423
  destination := 384503
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 631. -/
def maskMove631 : CheckedMaskMove where
  level := 5
  source := 749439
  destination := 384767
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 632. -/
def maskMove632 : CheckedMaskMove where
  level := 5
  source := 749439
  destination := 384767
  witness := ⟨#[0, 2, 3, 5, 6, 4, 1], #[0, 6, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 633. -/
def maskMove633 : CheckedMaskMove where
  level := 5
  source := 788815
  destination := 6645
  witness := ⟨#[1, 3, 2, 4, 0, 5, 6], #[4, 0, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 634. -/
def maskMove634 : CheckedMaskMove where
  level := 5
  source := 788863
  destination := 7871
  witness := ⟨#[0, 3, 2, 4, 1, 5, 6], #[0, 4, 2, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 635. -/
def maskMove635 : CheckedMaskMove where
  level := 5
  source := 790351
  destination := 40567
  witness := ⟨#[2, 0, 3, 4, 1, 5, 6], #[1, 4, 0, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 636. -/
def maskMove636 : CheckedMaskMove where
  level := 5
  source := 790399
  destination := 59135
  witness := ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 637. -/
def maskMove637 : CheckedMaskMove where
  level := 5
  source := 805711
  destination := 44534
  witness := ⟨#[2, 3, 0, 5, 1, 4, 6], #[2, 4, 0, 1, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 638. -/
def maskMove638 : CheckedMaskMove where
  level := 5
  source := 805711
  destination := 44534
  witness := ⟨#[3, 2, 1, 4, 0, 5, 6], #[4, 2, 1, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 639. -/
def maskMove639 : CheckedMaskMove where
  level := 5
  source := 805727
  destination := 48629
  witness := ⟨#[1, 3, 0, 6, 2, 4, 5], #[2, 0, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005


/-- The checked mask and mark relabeling witness at position 640. -/
def maskMove640 : CheckedMaskMove where
  level := 5
  source := 805743
  destination := 48823
  witness := ⟨#[0, 3, 1, 6, 2, 4, 5], #[0, 2, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 641. -/
def maskMove641 : CheckedMaskMove where
  level := 5
  source := 805759
  destination := 48831
  witness := ⟨#[0, 3, 1, 6, 2, 4, 5], #[0, 2, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 642. -/
def maskMove642 : CheckedMaskMove where
  level := 5
  source := 813391
  destination := 7934
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 643. -/
def maskMove643 : CheckedMaskMove where
  level := 5
  source := 813391
  destination := 7934
  witness := ⟨#[2, 3, 0, 4, 1, 6, 5], #[2, 4, 0, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 644. -/
def maskMove644 : CheckedMaskMove where
  level := 5
  source := 813439
  destination := 16319
  witness := ⟨#[0, 3, 1, 6, 2, 4, 5], #[0, 2, 4, 1, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 645. -/
def maskMove645 : CheckedMaskMove where
  level := 5
  source := 813439
  destination := 16319
  witness := ⟨#[0, 4, 1, 6, 2, 5, 3], #[0, 2, 4, 6, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 646. -/
def maskMove646 : CheckedMaskMove where
  level := 5
  source := 814927
  destination := 61181
  witness := ⟨#[3, 1, 0, 4, 2, 5, 6], #[2, 1, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 647. -/
def maskMove647 : CheckedMaskMove where
  level := 5
  source := 814927
  destination := 61181
  witness := ⟨#[3, 1, 0, 4, 2, 6, 5], #[2, 1, 4, 0, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 648. -/
def maskMove648 : CheckedMaskMove where
  level := 5
  source := 814975
  destination := 114559
  witness := ⟨#[0, 2, 1, 6, 3, 4, 5], #[0, 2, 1, 4, 5, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 649. -/
def maskMove649 : CheckedMaskMove where
  level := 5
  source := 814975
  destination := 114559
  witness := ⟨#[0, 2, 1, 6, 3, 5, 4], #[0, 2, 1, 4, 6, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 650. -/
def maskMove650 : CheckedMaskMove where
  level := 5
  source := 985423
  destination := 40698
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 651. -/
def maskMove651 : CheckedMaskMove where
  level := 5
  source := 985423
  destination := 40698
  witness := ⟨#[2, 3, 4, 0, 1, 6, 5], #[3, 4, 0, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 652. -/
def maskMove652 : CheckedMaskMove where
  level := 5
  source := 985423
  destination := 40698
  witness := ⟨#[2, 4, 3, 1, 0, 5, 6], #[4, 3, 0, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 653. -/
def maskMove653 : CheckedMaskMove where
  level := 5
  source := 985423
  destination := 40698
  witness := ⟨#[2, 4, 3, 1, 0, 6, 5], #[4, 3, 0, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 654. -/
def maskMove654 : CheckedMaskMove where
  level := 5
  source := 985455
  destination := 48890
  witness := ⟨#[2, 3, 4, 0, 1, 6, 5], #[3, 4, 0, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 655. -/
def maskMove655 : CheckedMaskMove where
  level := 5
  source := 985455
  destination := 48890
  witness := ⟨#[2, 4, 3, 1, 0, 6, 5], #[4, 3, 0, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 656. -/
def maskMove656 : CheckedMaskMove where
  level := 5
  source := 985471
  destination := 61247
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 657. -/
def maskMove657 : CheckedMaskMove where
  level := 5
  source := 985471
  destination := 61247
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 658. -/
def maskMove658 : CheckedMaskMove where
  level := 5
  source := 985471
  destination := 61247
  witness := ⟨#[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 659. -/
def maskMove659 : CheckedMaskMove where
  level := 5
  source := 985471
  destination := 61247
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 660. -/
def maskMove660 : CheckedMaskMove where
  level := 5
  source := 986447
  destination := 48892
  witness := ⟨#[3, 2, 4, 0, 1, 6, 5], #[3, 4, 1, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 661. -/
def maskMove661 : CheckedMaskMove where
  level := 5
  source := 986463
  destination := 122617
  witness := ⟨#[1, 2, 6, 0, 3, 5, 4], #[3, 0, 1, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 662. -/
def maskMove662 : CheckedMaskMove where
  level := 5
  source := 986463
  destination := 122617
  witness := ⟨#[1, 3, 5, 0, 2, 6, 4], #[3, 0, 4, 1, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 663. -/
def maskMove663 : CheckedMaskMove where
  level := 5
  source := 986479
  destination := 114170
  witness := ⟨#[2, 3, 5, 0, 1, 6, 4], #[3, 4, 0, 1, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 664. -/
def maskMove664 : CheckedMaskMove where
  level := 5
  source := 986495
  destination := 122687
  witness := ⟨#[0, 2, 6, 1, 3, 5, 4], #[0, 3, 1, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 665. -/
def maskMove665 : CheckedMaskMove where
  level := 5
  source := 986495
  destination := 122687
  witness := ⟨#[0, 3, 5, 1, 2, 6, 4], #[0, 3, 4, 1, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 666. -/
def maskMove666 : CheckedMaskMove where
  level := 5
  source := 986959
  destination := 61374
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 667. -/
def maskMove667 : CheckedMaskMove where
  level := 5
  source := 986959
  destination := 61374
  witness := ⟨#[3, 0, 4, 1, 2, 6, 5], #[1, 3, 4, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 668. -/
def maskMove668 : CheckedMaskMove where
  level := 5
  source := 986991
  destination := 122750
  witness := ⟨#[2, 0, 6, 1, 3, 5, 4], #[1, 3, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 669. -/
def maskMove669 : CheckedMaskMove where
  level := 5
  source := 987007
  destination := 128959
  witness := ⟨#[0, 1, 6, 2, 3, 4, 5], #[0, 1, 3, 4, 5, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 670. -/
def maskMove670 : CheckedMaskMove where
  level := 5
  source := 987007
  destination := 128959
  witness := ⟨#[0, 1, 6, 2, 3, 5, 4], #[0, 1, 3, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 671. -/
def maskMove671 : CheckedMaskMove where
  level := 5
  source := 1001807
  destination := 48892
  witness := ⟨#[3, 4, 2, 1, 0, 6, 5], #[4, 3, 2, 0, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 672. -/
def maskMove672 : CheckedMaskMove where
  level := 5
  source := 1001823
  destination := 122617
  witness := ⟨#[1, 5, 3, 2, 0, 6, 4], #[4, 0, 3, 2, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 673. -/
def maskMove673 : CheckedMaskMove where
  level := 5
  source := 1001823
  destination := 122617
  witness := ⟨#[1, 6, 2, 3, 0, 5, 4], #[4, 0, 2, 3, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 674. -/
def maskMove674 : CheckedMaskMove where
  level := 5
  source := 1001839
  destination := 114170
  witness := ⟨#[2, 5, 3, 1, 0, 6, 4], #[4, 3, 0, 2, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 675. -/
def maskMove675 : CheckedMaskMove where
  level := 5
  source := 1001855
  destination := 122687
  witness := ⟨#[0, 5, 3, 2, 1, 6, 4], #[0, 4, 3, 2, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 676. -/
def maskMove676 : CheckedMaskMove where
  level := 5
  source := 1001855
  destination := 122687
  witness := ⟨#[0, 6, 2, 3, 1, 5, 4], #[0, 4, 2, 3, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 677. -/
def maskMove677 : CheckedMaskMove where
  level := 5
  source := 1002319
  destination := 122748
  witness := ⟨#[4, 2, 3, 0, 1, 6, 5], #[3, 4, 1, 2, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 678. -/
def maskMove678 : CheckedMaskMove where
  level := 5
  source := 1002319
  destination := 122748
  witness := ⟨#[4, 3, 2, 1, 0, 5, 6], #[4, 3, 2, 1, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 679. -/
def maskMove679 : CheckedMaskMove where
  level := 5
  source := 1002335
  destination := 384764
  witness := ⟨#[3, 4, 2, 1, 0, 5, 6], #[4, 3, 2, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 680. -/
def maskMove680 : CheckedMaskMove where
  level := 5
  source := 1002335
  destination := 384764
  witness := ⟨#[3, 5, 1, 2, 0, 4, 6], #[4, 2, 3, 0, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 681. -/
def maskMove681 : CheckedMaskMove where
  level := 5
  source := 1002351
  destination := 384764
  witness := ⟨#[3, 1, 5, 0, 2, 6, 4], #[3, 1, 4, 0, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 682. -/
def maskMove682 : CheckedMaskMove where
  level := 5
  source := 1002351
  destination := 384764
  witness := ⟨#[3, 2, 4, 0, 1, 6, 5], #[3, 4, 1, 0, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 683. -/
def maskMove683 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 1, 6, 2, 4, 5, 3], #[0, 1, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 684. -/
def maskMove684 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 685. -/
def maskMove685 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 686. -/
def maskMove686 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 687. -/
def maskMove687 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 688. -/
def maskMove688 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 689. -/
def maskMove689 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 690. -/
def maskMove690 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 4, 3, 6, 5, 1, 2], #[0, 5, 6, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 691. -/
def maskMove691 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 5, 2, 3, 1, 4, 6], #[0, 4, 2, 3, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 692. -/
def maskMove692 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 5, 2, 6, 4, 1, 3], #[0, 5, 2, 6, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 693. -/
def maskMove693 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 6, 1, 4, 2, 3, 5], #[0, 2, 4, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 694. -/
def maskMove694 : CheckedMaskMove where
  level := 5
  source := 1002367
  destination := 454463
  witness := ⟨#[0, 6, 1, 5, 3, 2, 4], #[0, 2, 5, 4, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 695. -/
def maskMove695 : CheckedMaskMove where
  level := 5
  source := 1002831
  destination := 114556
  witness := ⟨#[4, 2, 3, 0, 1, 6, 5], #[3, 4, 1, 2, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 696. -/
def maskMove696 : CheckedMaskMove where
  level := 5
  source := 1002831
  destination := 114556
  witness := ⟨#[4, 3, 2, 1, 0, 6, 5], #[4, 3, 2, 1, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 697. -/
def maskMove697 : CheckedMaskMove where
  level := 5
  source := 1002831
  destination := 114556
  witness := ⟨#[5, 2, 3, 0, 1, 6, 4], #[3, 4, 1, 2, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 698. -/
def maskMove698 : CheckedMaskMove where
  level := 5
  source := 1002831
  destination := 114556
  witness := ⟨#[5, 3, 2, 1, 0, 6, 4], #[4, 3, 2, 1, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 699. -/
def maskMove699 : CheckedMaskMove where
  level := 5
  source := 1002847
  destination := 384699
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 700. -/
def maskMove700 : CheckedMaskMove where
  level := 5
  source := 1002847
  destination := 384699
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 701. -/
def maskMove701 : CheckedMaskMove where
  level := 5
  source := 1002863
  destination := 376310
  witness := ⟨#[2, 4, 5, 0, 1, 6, 3], #[3, 4, 0, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 702. -/
def maskMove702 : CheckedMaskMove where
  level := 5
  source := 1002863
  destination := 376310
  witness := ⟨#[2, 5, 4, 1, 0, 6, 3], #[4, 3, 0, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 703. -/
def maskMove703 : CheckedMaskMove where
  level := 5
  source := 1002863
  destination := 376310
  witness := ⟨#[3, 4, 5, 0, 1, 6, 2], #[3, 4, 6, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 704. -/
def maskMove704 : CheckedMaskMove where
  level := 5
  source := 1002863
  destination := 376310
  witness := ⟨#[3, 5, 4, 1, 0, 6, 2], #[4, 3, 6, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 705. -/
def maskMove705 : CheckedMaskMove where
  level := 5
  source := 1002879
  destination := 384703
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 706. -/
def maskMove706 : CheckedMaskMove where
  level := 5
  source := 1002879
  destination := 384703
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 707. -/
def maskMove707 : CheckedMaskMove where
  level := 5
  source := 1003343
  destination := 128958
  witness := ⟨#[4, 0, 3, 1, 2, 6, 5], #[1, 3, 4, 2, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 708. -/
def maskMove708 : CheckedMaskMove where
  level := 5
  source := 1003343
  destination := 128958
  witness := ⟨#[5, 0, 3, 1, 2, 6, 4], #[1, 3, 4, 2, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 709. -/
def maskMove709 : CheckedMaskMove where
  level := 5
  source := 1003359
  destination := 454525
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 710. -/
def maskMove710 : CheckedMaskMove where
  level := 5
  source := 1003359
  destination := 454525
  witness := ⟨#[1, 0, 6, 2, 4, 5, 3], #[1, 0, 3, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 711. -/
def maskMove711 : CheckedMaskMove where
  level := 5
  source := 1003375
  destination := 384958
  witness := ⟨#[3, 0, 5, 1, 2, 6, 4], #[1, 3, 4, 0, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 712. -/
def maskMove712 : CheckedMaskMove where
  level := 5
  source := 1003375
  destination := 384958
  witness := ⟨#[4, 0, 5, 1, 2, 6, 3], #[1, 3, 4, 6, 0, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 713. -/
def maskMove713 : CheckedMaskMove where
  level := 5
  source := 1003391
  destination := 454527
  witness := ⟨#[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 714. -/
def maskMove714 : CheckedMaskMove where
  level := 5
  source := 1003391
  destination := 454527
  witness := ⟨#[0, 2, 5, 4, 6, 3, 1], #[0, 6, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 715. -/
def maskMove715 : CheckedMaskMove where
  level := 5
  source := 1009999
  destination := 61374
  witness := ⟨#[3, 4, 0, 2, 1, 5, 6], #[2, 4, 3, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 716. -/
def maskMove716 : CheckedMaskMove where
  level := 5
  source := 1009999
  destination := 61374
  witness := ⟨#[3, 4, 0, 2, 1, 6, 5], #[2, 4, 3, 0, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 717. -/
def maskMove717 : CheckedMaskMove where
  level := 5
  source := 1010047
  destination := 128959
  witness := ⟨#[0, 6, 1, 3, 2, 4, 5], #[0, 2, 4, 3, 5, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 718. -/
def maskMove718 : CheckedMaskMove where
  level := 5
  source := 1010047
  destination := 128959
  witness := ⟨#[0, 6, 1, 3, 2, 5, 4], #[0, 2, 4, 3, 6, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 719. -/
def maskMove719 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[4, 0, 1, 2, 3, 5, 6], #[1, 2, 3, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 720. -/
def maskMove720 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[4, 0, 1, 2, 3, 6, 5], #[1, 2, 3, 4, 0, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 721. -/
def maskMove721 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[4, 1, 0, 3, 2, 5, 6], #[2, 1, 4, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 722. -/
def maskMove722 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[5, 0, 1, 2, 3, 6, 4], #[1, 2, 3, 4, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 723. -/
def maskMove723 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[5, 1, 0, 3, 2, 4, 6], #[2, 1, 4, 3, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 724. -/
def maskMove724 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[5, 1, 0, 3, 2, 6, 4], #[2, 1, 4, 3, 6, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 725. -/
def maskMove725 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[6, 0, 1, 2, 3, 4, 5], #[1, 2, 3, 4, 5, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 726. -/
def maskMove726 : CheckedMaskMove where
  level := 5
  source := 1011535
  destination := 259965
  witness := ⟨#[6, 0, 1, 2, 3, 5, 4], #[1, 2, 3, 4, 6, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 727. -/
def maskMove727 : CheckedMaskMove where
  level := 5
  source := 1011567
  destination := 458685
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 728. -/
def maskMove728 : CheckedMaskMove where
  level := 5
  source := 1011567
  destination := 458685
  witness := ⟨#[0, 4, 3, 6, 5, 2, 1], #[0, 6, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 729. -/
def maskMove729 : CheckedMaskMove where
  level := 5
  source := 1011567
  destination := 458685
  witness := ⟨#[1, 3, 4, 5, 6, 2, 0], #[6, 0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 730. -/
def maskMove730 : CheckedMaskMove where
  level := 5
  source := 1011567
  destination := 458685
  witness := ⟨#[1, 4, 3, 6, 5, 2, 0], #[6, 0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 731. -/
def maskMove731 : CheckedMaskMove where
  level := 5
  source := 1011583
  destination := 458687
  witness := ⟨#[0, 3, 4, 5, 6, 1, 2], #[0, 5, 6, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 732. -/
def maskMove732 : CheckedMaskMove where
  level := 5
  source := 1011583
  destination := 458687
  witness := ⟨#[0, 3, 4, 5, 6, 2, 1], #[0, 6, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 733. -/
def maskMove733 : CheckedMaskMove where
  level := 5
  source := 1011583
  destination := 458687
  witness := ⟨#[0, 4, 3, 6, 5, 2, 1], #[0, 6, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 734. -/
def maskMove734 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 735. -/
def maskMove735 : CheckedMaskMove where
  level := 5
  source := 1051007
  destination := 42111
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 736. -/
def maskMove736 : CheckedMaskMove where
  level := 5
  source := 1051999
  destination := 42235
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 737. -/
def maskMove737 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 738. -/
def maskMove738 : CheckedMaskMove where
  level := 5
  source := 1052031
  destination := 42239
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 739. -/
def maskMove739 : CheckedMaskMove where
  level := 5
  source := 1052495
  destination := 42423
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 740. -/
def maskMove740 : CheckedMaskMove where
  level := 5
  source := 1052495
  destination := 42423
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 741. -/
def maskMove741 : CheckedMaskMove where
  level := 5
  source := 1052527
  destination := 42487
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 742. -/
def maskMove742 : CheckedMaskMove where
  level := 5
  source := 1052527
  destination := 42487
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 743. -/
def maskMove743 : CheckedMaskMove where
  level := 5
  source := 1052543
  destination := 42495
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 744. -/
def maskMove744 : CheckedMaskMove where
  level := 5
  source := 1052543
  destination := 42495
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 745. -/
def maskMove745 : CheckedMaskMove where
  level := 5
  source := 1067359
  destination := 42235
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 746. -/
def maskMove746 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 747. -/
def maskMove747 : CheckedMaskMove where
  level := 5
  source := 1067391
  destination := 42239
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 748. -/
def maskMove748 : CheckedMaskMove where
  level := 5
  source := 1067855
  destination := 44403
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 749. -/
def maskMove749 : CheckedMaskMove where
  level := 5
  source := 1067855
  destination := 44403
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 750. -/
def maskMove750 : CheckedMaskMove where
  level := 5
  source := 1067871
  destination := 44407
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 751. -/
def maskMove751 : CheckedMaskMove where
  level := 5
  source := 1067887
  destination := 44407
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 752. -/
def maskMove752 : CheckedMaskMove where
  level := 5
  source := 1067903
  destination := 44415
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 753. -/
def maskMove753 : CheckedMaskMove where
  level := 5
  source := 1067903
  destination := 44415
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 754. -/
def maskMove754 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 755. -/
def maskMove755 : CheckedMaskMove where
  level := 5
  source := 1068383
  destination := 44283
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 756. -/
def maskMove756 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 757. -/
def maskMove757 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 758. -/
def maskMove758 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 759. -/
def maskMove759 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 760. -/
def maskMove760 : CheckedMaskMove where
  level := 5
  source := 1068415
  destination := 44287
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 761. -/
def maskMove761 : CheckedMaskMove where
  level := 5
  source := 1068879
  destination := 44471
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 762. -/
def maskMove762 : CheckedMaskMove where
  level := 5
  source := 1068895
  destination := 44539
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 763. -/
def maskMove763 : CheckedMaskMove where
  level := 5
  source := 1068911
  destination := 44535
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 764. -/
def maskMove764 : CheckedMaskMove where
  level := 5
  source := 1068911
  destination := 44535
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 765. -/
def maskMove765 : CheckedMaskMove where
  level := 5
  source := 1068927
  destination := 44543
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 766. -/
def maskMove766 : CheckedMaskMove where
  level := 5
  source := 1075535
  destination := 42423
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 767. -/
def maskMove767 : CheckedMaskMove where
  level := 5
  source := 1075535
  destination := 42423
  witness := ⟨#[1, 3, 0, 6, 4, 5, 2], #[2, 0, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006


/-- The checked mask and mark relabeling witness at position 768. -/
def maskMove768 : CheckedMaskMove where
  level := 5
  source := 1075583
  destination := 42495
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 769. -/
def maskMove769 : CheckedMaskMove where
  level := 5
  source := 1075583
  destination := 42495
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 770. -/
def maskMove770 : CheckedMaskMove where
  level := 5
  source := 1077071
  destination := 48627
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 771. -/
def maskMove771 : CheckedMaskMove where
  level := 5
  source := 1077071
  destination := 48627
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 772. -/
def maskMove772 : CheckedMaskMove where
  level := 5
  source := 1077071
  destination := 48627
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 773. -/
def maskMove773 : CheckedMaskMove where
  level := 5
  source := 1077103
  destination := 48631
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 774. -/
def maskMove774 : CheckedMaskMove where
  level := 5
  source := 1077103
  destination := 48631
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 775. -/
def maskMove775 : CheckedMaskMove where
  level := 5
  source := 1077119
  destination := 48639
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 776. -/
def maskMove776 : CheckedMaskMove where
  level := 5
  source := 1077119
  destination := 48639
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 777. -/
def maskMove777 : CheckedMaskMove where
  level := 5
  source := 1077119
  destination := 48639
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 778. -/
def maskMove778 : CheckedMaskMove where
  level := 5
  source := 1182047
  destination := 44349
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 779. -/
def maskMove779 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 780. -/
def maskMove780 : CheckedMaskMove where
  level := 5
  source := 1182079
  destination := 44351
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 781. -/
def maskMove781 : CheckedMaskMove where
  level := 5
  source := 1182543
  destination := 44473
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 782. -/
def maskMove782 : CheckedMaskMove where
  level := 5
  source := 1182559
  destination := 44859
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 783. -/
def maskMove783 : CheckedMaskMove where
  level := 5
  source := 1182575
  destination := 44537
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 784. -/
def maskMove784 : CheckedMaskMove where
  level := 5
  source := 1182591
  destination := 44863
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 785. -/
def maskMove785 : CheckedMaskMove where
  level := 5
  source := 1182591
  destination := 44863
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 786. -/
def maskMove786 : CheckedMaskMove where
  level := 5
  source := 1183071
  destination := 44413
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 787. -/
def maskMove787 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 788. -/
def maskMove788 : CheckedMaskMove where
  level := 5
  source := 1183103
  destination := 44415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 789. -/
def maskMove789 : CheckedMaskMove where
  level := 5
  source := 1183567
  destination := 44475
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 790. -/
def maskMove790 : CheckedMaskMove where
  level := 5
  source := 1183583
  destination := 44925
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 791. -/
def maskMove791 : CheckedMaskMove where
  level := 5
  source := 1183583
  destination := 44925
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 792. -/
def maskMove792 : CheckedMaskMove where
  level := 5
  source := 1183599
  destination := 44539
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 793. -/
def maskMove793 : CheckedMaskMove where
  level := 5
  source := 1183615
  destination := 44927
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 794. -/
def maskMove794 : CheckedMaskMove where
  level := 5
  source := 1190735
  destination := 111981
  witness := ⟨#[0, 1, 4, 3, 6, 2, 5], #[0, 1, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 795. -/
def maskMove795 : CheckedMaskMove where
  level := 5
  source := 1190735
  destination := 111981
  witness := ⟨#[1, 0, 4, 2, 6, 3, 5], #[1, 0, 3, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 796. -/
def maskMove796 : CheckedMaskMove where
  level := 5
  source := 1190751
  destination := 111983
  witness := ⟨#[0, 1, 4, 3, 6, 2, 5], #[0, 1, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 797. -/
def maskMove797 : CheckedMaskMove where
  level := 5
  source := 1190767
  destination := 111991
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 798. -/
def maskMove798 : CheckedMaskMove where
  level := 5
  source := 1190783
  destination := 111999
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 799. -/
def maskMove799 : CheckedMaskMove where
  level := 5
  source := 1190783
  destination := 111999
  witness := ⟨#[0, 1, 4, 3, 6, 2, 5], #[0, 1, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 800. -/
def maskMove800 : CheckedMaskMove where
  level := 5
  source := 1191759
  destination := 111991
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 801. -/
def maskMove801 : CheckedMaskMove where
  level := 5
  source := 1191775
  destination := 112123
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 802. -/
def maskMove802 : CheckedMaskMove where
  level := 5
  source := 1191775
  destination := 112123
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 803. -/
def maskMove803 : CheckedMaskMove where
  level := 5
  source := 1191791
  destination := 112119
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 804. -/
def maskMove804 : CheckedMaskMove where
  level := 5
  source := 1191791
  destination := 112119
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 805. -/
def maskMove805 : CheckedMaskMove where
  level := 5
  source := 1191791
  destination := 112119
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 806. -/
def maskMove806 : CheckedMaskMove where
  level := 5
  source := 1191791
  destination := 112119
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 807. -/
def maskMove807 : CheckedMaskMove where
  level := 5
  source := 1191807
  destination := 112127
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 808. -/
def maskMove808 : CheckedMaskMove where
  level := 5
  source := 1191807
  destination := 112127
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 809. -/
def maskMove809 : CheckedMaskMove where
  level := 5
  source := 1198431
  destination := 44478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 810. -/
def maskMove810 : CheckedMaskMove where
  level := 5
  source := 1198463
  destination := 44479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 811. -/
def maskMove811 : CheckedMaskMove where
  level := 5
  source := 1198927
  destination := 48565
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 812. -/
def maskMove812 : CheckedMaskMove where
  level := 5
  source := 1198943
  destination := 48829
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 813. -/
def maskMove813 : CheckedMaskMove where
  level := 5
  source := 1198959
  destination := 48629
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 814. -/
def maskMove814 : CheckedMaskMove where
  level := 5
  source := 1198975
  destination := 48831
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 815. -/
def maskMove815 : CheckedMaskMove where
  level := 5
  source := 1199455
  destination := 44542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 816. -/
def maskMove816 : CheckedMaskMove where
  level := 5
  source := 1199487
  destination := 44543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 817. -/
def maskMove817 : CheckedMaskMove where
  level := 5
  source := 1199951
  destination := 48567
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 818. -/
def maskMove818 : CheckedMaskMove where
  level := 5
  source := 1199951
  destination := 48567
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 819. -/
def maskMove819 : CheckedMaskMove where
  level := 5
  source := 1199967
  destination := 48893
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 820. -/
def maskMove820 : CheckedMaskMove where
  level := 5
  source := 1199983
  destination := 48631
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 821. -/
def maskMove821 : CheckedMaskMove where
  level := 5
  source := 1199983
  destination := 48631
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 822. -/
def maskMove822 : CheckedMaskMove where
  level := 5
  source := 1199999
  destination := 48895
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 823. -/
def maskMove823 : CheckedMaskMove where
  level := 5
  source := 1207119
  destination := 114035
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 824. -/
def maskMove824 : CheckedMaskMove where
  level := 5
  source := 1207119
  destination := 114035
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 825. -/
def maskMove825 : CheckedMaskMove where
  level := 5
  source := 1207135
  destination := 114043
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 826. -/
def maskMove826 : CheckedMaskMove where
  level := 5
  source := 1207151
  destination := 114039
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 827. -/
def maskMove827 : CheckedMaskMove where
  level := 5
  source := 1207167
  destination := 114047
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 828. -/
def maskMove828 : CheckedMaskMove where
  level := 5
  source := 1208143
  destination := 114039
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 829. -/
def maskMove829 : CheckedMaskMove where
  level := 5
  source := 1208159
  destination := 114171
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 830. -/
def maskMove830 : CheckedMaskMove where
  level := 5
  source := 1208175
  destination := 114167
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 831. -/
def maskMove831 : CheckedMaskMove where
  level := 5
  source := 1208175
  destination := 114167
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 832. -/
def maskMove832 : CheckedMaskMove where
  level := 5
  source := 1208175
  destination := 114167
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 833. -/
def maskMove833 : CheckedMaskMove where
  level := 5
  source := 1208175
  destination := 114167
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 834. -/
def maskMove834 : CheckedMaskMove where
  level := 5
  source := 1208191
  destination := 114175
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 835. -/
def maskMove835 : CheckedMaskMove where
  level := 5
  source := 1208191
  destination := 114175
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 836. -/
def maskMove836 : CheckedMaskMove where
  level := 5
  source := 1247567
  destination := 48691
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 837. -/
def maskMove837 : CheckedMaskMove where
  level := 5
  source := 1247567
  destination := 48691
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 838. -/
def maskMove838 : CheckedMaskMove where
  level := 5
  source := 1247599
  destination := 48695
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 839. -/
def maskMove839 : CheckedMaskMove where
  level := 5
  source := 1247615
  destination := 48703
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 840. -/
def maskMove840 : CheckedMaskMove where
  level := 5
  source := 1247615
  destination := 48703
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 841. -/
def maskMove841 : CheckedMaskMove where
  level := 5
  source := 1248591
  destination := 48757
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 842. -/
def maskMove842 : CheckedMaskMove where
  level := 5
  source := 1248607
  destination := 48827
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 843. -/
def maskMove843 : CheckedMaskMove where
  level := 5
  source := 1248623
  destination := 48823
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 844. -/
def maskMove844 : CheckedMaskMove where
  level := 5
  source := 1248639
  destination := 48831
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 845. -/
def maskMove845 : CheckedMaskMove where
  level := 5
  source := 1249103
  destination := 48765
  witness := ⟨#[1, 0, 5, 2, 6, 3, 4], #[1, 0, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 846. -/
def maskMove846 : CheckedMaskMove where
  level := 5
  source := 1249103
  destination := 48765
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 847. -/
def maskMove847 : CheckedMaskMove where
  level := 5
  source := 1249135
  destination := 48893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 848. -/
def maskMove848 : CheckedMaskMove where
  level := 5
  source := 1249151
  destination := 49087
  witness := ⟨#[0, 1, 5, 2, 6, 3, 4], #[0, 1, 3, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 849. -/
def maskMove849 : CheckedMaskMove where
  level := 5
  source := 1249151
  destination := 49087
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 850. -/
def maskMove850 : CheckedMaskMove where
  level := 5
  source := 1263951
  destination := 113963
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 851. -/
def maskMove851 : CheckedMaskMove where
  level := 5
  source := 1263951
  destination := 113963
  witness := ⟨#[2, 3, 4, 0, 5, 6, 1], #[3, 6, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 852. -/
def maskMove852 : CheckedMaskMove where
  level := 5
  source := 1263967
  destination := 113979
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 853. -/
def maskMove853 : CheckedMaskMove where
  level := 5
  source := 1263983
  destination := 113967
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 854. -/
def maskMove854 : CheckedMaskMove where
  level := 5
  source := 1263983
  destination := 113967
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 855. -/
def maskMove855 : CheckedMaskMove where
  level := 5
  source := 1263999
  destination := 113983
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 856. -/
def maskMove856 : CheckedMaskMove where
  level := 5
  source := 1263999
  destination := 113983
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 857. -/
def maskMove857 : CheckedMaskMove where
  level := 5
  source := 1264463
  destination := 114041
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 858. -/
def maskMove858 : CheckedMaskMove where
  level := 5
  source := 1264479
  destination := 114491
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 859. -/
def maskMove859 : CheckedMaskMove where
  level := 5
  source := 1264479
  destination := 114491
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 860. -/
def maskMove860 : CheckedMaskMove where
  level := 5
  source := 1264495
  destination := 114169
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 861. -/
def maskMove861 : CheckedMaskMove where
  level := 5
  source := 1264495
  destination := 114169
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 862. -/
def maskMove862 : CheckedMaskMove where
  level := 5
  source := 1264511
  destination := 114495
  witness := ⟨#[0, 1, 4, 2, 6, 5, 3], #[0, 1, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 863. -/
def maskMove863 : CheckedMaskMove where
  level := 5
  source := 1264511
  destination := 114495
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 864. -/
def maskMove864 : CheckedMaskMove where
  level := 5
  source := 1264511
  destination := 114495
  witness := ⟨#[0, 1, 5, 2, 6, 4, 3], #[0, 1, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 865. -/
def maskMove865 : CheckedMaskMove where
  level := 5
  source := 1264511
  destination := 114495
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 866. -/
def maskMove866 : CheckedMaskMove where
  level := 5
  source := 1264975
  destination := 114029
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 867. -/
def maskMove867 : CheckedMaskMove where
  level := 5
  source := 1264975
  destination := 114029
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 868. -/
def maskMove868 : CheckedMaskMove where
  level := 5
  source := 1264975
  destination := 114029
  witness := ⟨#[2, 3, 4, 1, 5, 6, 0], #[6, 3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 869. -/
def maskMove869 : CheckedMaskMove where
  level := 5
  source := 1264975
  destination := 114029
  witness := ⟨#[3, 2, 4, 0, 5, 6, 1], #[3, 6, 1, 0, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 870. -/
def maskMove870 : CheckedMaskMove where
  level := 5
  source := 1264991
  destination := 114045
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 871. -/
def maskMove871 : CheckedMaskMove where
  level := 5
  source := 1265007
  destination := 114031
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 872. -/
def maskMove872 : CheckedMaskMove where
  level := 5
  source := 1265007
  destination := 114031
  witness := ⟨#[2, 3, 4, 1, 5, 6, 0], #[6, 3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 873. -/
def maskMove873 : CheckedMaskMove where
  level := 5
  source := 1265023
  destination := 114047
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 874. -/
def maskMove874 : CheckedMaskMove where
  level := 5
  source := 1265487
  destination := 114045
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 875. -/
def maskMove875 : CheckedMaskMove where
  level := 5
  source := 1265503
  destination := 114557
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 876. -/
def maskMove876 : CheckedMaskMove where
  level := 5
  source := 1265503
  destination := 114557
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 877. -/
def maskMove877 : CheckedMaskMove where
  level := 5
  source := 1265503
  destination := 114557
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 878. -/
def maskMove878 : CheckedMaskMove where
  level := 5
  source := 1265503
  destination := 114557
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 879. -/
def maskMove879 : CheckedMaskMove where
  level := 5
  source := 1265519
  destination := 114171
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 880. -/
def maskMove880 : CheckedMaskMove where
  level := 5
  source := 1265535
  destination := 114559
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 881. -/
def maskMove881 : CheckedMaskMove where
  level := 5
  source := 1265535
  destination := 114559
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 882. -/
def maskMove882 : CheckedMaskMove where
  level := 5
  source := 1272143
  destination := 375911
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 883. -/
def maskMove883 : CheckedMaskMove where
  level := 5
  source := 1272143
  destination := 375911
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 884. -/
def maskMove884 : CheckedMaskMove where
  level := 5
  source := 1272175
  destination := 375919
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 885. -/
def maskMove885 : CheckedMaskMove where
  level := 5
  source := 1272175
  destination := 375919
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 886. -/
def maskMove886 : CheckedMaskMove where
  level := 5
  source := 1272191
  destination := 375935
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 887. -/
def maskMove887 : CheckedMaskMove where
  level := 5
  source := 1272191
  destination := 375935
  witness := ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 888. -/
def maskMove888 : CheckedMaskMove where
  level := 5
  source := 1272191
  destination := 375935
  witness := ⟨#[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 889. -/
def maskMove889 : CheckedMaskMove where
  level := 5
  source := 1272191
  destination := 375935
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 890. -/
def maskMove890 : CheckedMaskMove where
  level := 5
  source := 1272191
  destination := 375935
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 891. -/
def maskMove891 : CheckedMaskMove where
  level := 5
  source := 1272191
  destination := 375935
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 892. -/
def maskMove892 : CheckedMaskMove where
  level := 5
  source := 1273167
  destination := 376043
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 893. -/
def maskMove893 : CheckedMaskMove where
  level := 5
  source := 1273167
  destination := 376043
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 894. -/
def maskMove894 : CheckedMaskMove where
  level := 5
  source := 1273183
  destination := 376059
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 895. -/
def maskMove895 : CheckedMaskMove where
  level := 5
  source := 1273183
  destination := 376059
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007


/-- The checked mask and mark relabeling witness at position 896. -/
def maskMove896 : CheckedMaskMove where
  level := 5
  source := 1273199
  destination := 376047
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 897. -/
def maskMove897 : CheckedMaskMove where
  level := 5
  source := 1273199
  destination := 376047
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 898. -/
def maskMove898 : CheckedMaskMove where
  level := 5
  source := 1273215
  destination := 376063
  witness := ⟨#[0, 1, 2, 4, 6, 5, 3], #[0, 1, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 899. -/
def maskMove899 : CheckedMaskMove where
  level := 5
  source := 1273215
  destination := 376063
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 900. -/
def maskMove900 : CheckedMaskMove where
  level := 5
  source := 1273215
  destination := 376063
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 901. -/
def maskMove901 : CheckedMaskMove where
  level := 5
  source := 1273215
  destination := 376063
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 902. -/
def maskMove902 : CheckedMaskMove where
  level := 5
  source := 1273679
  destination := 376059
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 903. -/
def maskMove903 : CheckedMaskMove where
  level := 5
  source := 1273679
  destination := 376059
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 904. -/
def maskMove904 : CheckedMaskMove where
  level := 5
  source := 1273711
  destination := 376311
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 905. -/
def maskMove905 : CheckedMaskMove where
  level := 5
  source := 1273711
  destination := 376311
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 906. -/
def maskMove906 : CheckedMaskMove where
  level := 5
  source := 1273711
  destination := 376311
  witness := ⟨#[1, 0, 2, 4, 6, 5, 3], #[1, 0, 2, 6, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 907. -/
def maskMove907 : CheckedMaskMove where
  level := 5
  source := 1273711
  destination := 376311
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 908. -/
def maskMove908 : CheckedMaskMove where
  level := 5
  source := 1273727
  destination := 376319
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 909. -/
def maskMove909 : CheckedMaskMove where
  level := 5
  source := 1273727
  destination := 376319
  witness := ⟨#[0, 1, 2, 5, 6, 4, 3], #[0, 1, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 910. -/
def maskMove910 : CheckedMaskMove where
  level := 5
  source := 1273727
  destination := 376319
  witness := ⟨#[0, 1, 3, 5, 6, 2, 4], #[0, 1, 5, 2, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 911. -/
def maskMove911 : CheckedMaskMove where
  level := 5
  source := 1273727
  destination := 376319
  witness := ⟨#[0, 1, 3, 5, 6, 4, 2], #[0, 1, 6, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 912. -/
def maskMove912 : CheckedMaskMove where
  level := 5
  source := 1273727
  destination := 376319
  witness := ⟨#[0, 1, 4, 5, 6, 2, 3], #[0, 1, 5, 6, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 913. -/
def maskMove913 : CheckedMaskMove where
  level := 5
  source := 1273727
  destination := 376319
  witness := ⟨#[0, 1, 4, 5, 6, 3, 2], #[0, 1, 6, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 914. -/
def maskMove914 : CheckedMaskMove where
  level := 5
  source := 1575263
  destination := 44349
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 915. -/
def maskMove915 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 916. -/
def maskMove916 : CheckedMaskMove where
  level := 5
  source := 1575295
  destination := 44351
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 917. -/
def maskMove917 : CheckedMaskMove where
  level := 5
  source := 1575759
  destination := 48694
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 918. -/
def maskMove918 : CheckedMaskMove where
  level := 5
  source := 1575775
  destination := 59069
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 919. -/
def maskMove919 : CheckedMaskMove where
  level := 5
  source := 1575775
  destination := 59069
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 920. -/
def maskMove920 : CheckedMaskMove where
  level := 5
  source := 1575791
  destination := 48758
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 921. -/
def maskMove921 : CheckedMaskMove where
  level := 5
  source := 1575807
  destination := 59071
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 922. -/
def maskMove922 : CheckedMaskMove where
  level := 5
  source := 1575807
  destination := 59071
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 923. -/
def maskMove923 : CheckedMaskMove where
  level := 5
  source := 1576287
  destination := 44478
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 924. -/
def maskMove924 : CheckedMaskMove where
  level := 5
  source := 1576319
  destination := 44479
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 925. -/
def maskMove925 : CheckedMaskMove where
  level := 5
  source := 1576783
  destination := 48695
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 926. -/
def maskMove926 : CheckedMaskMove where
  level := 5
  source := 1576799
  destination := 59133
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 927. -/
def maskMove927 : CheckedMaskMove where
  level := 5
  source := 1576799
  destination := 59133
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 928. -/
def maskMove928 : CheckedMaskMove where
  level := 5
  source := 1576815
  destination := 48759
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 929. -/
def maskMove929 : CheckedMaskMove where
  level := 5
  source := 1576831
  destination := 59135
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 930. -/
def maskMove930 : CheckedMaskMove where
  level := 5
  source := 1576831
  destination := 59135
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 931. -/
def maskMove931 : CheckedMaskMove where
  level := 5
  source := 1583951
  destination := 111981
  witness := ⟨#[0, 4, 1, 6, 3, 2, 5], #[0, 2, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 932. -/
def maskMove932 : CheckedMaskMove where
  level := 5
  source := 1583951
  destination := 111981
  witness := ⟨#[1, 4, 0, 6, 2, 3, 5], #[2, 0, 4, 5, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 933. -/
def maskMove933 : CheckedMaskMove where
  level := 5
  source := 1583967
  destination := 111983
  witness := ⟨#[0, 4, 1, 6, 3, 2, 5], #[0, 2, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 934. -/
def maskMove934 : CheckedMaskMove where
  level := 5
  source := 1583983
  destination := 111991
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 935. -/
def maskMove935 : CheckedMaskMove where
  level := 5
  source := 1583999
  destination := 111999
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 936. -/
def maskMove936 : CheckedMaskMove where
  level := 5
  source := 1583999
  destination := 111999
  witness := ⟨#[0, 4, 1, 6, 3, 2, 5], #[0, 2, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 937. -/
def maskMove937 : CheckedMaskMove where
  level := 5
  source := 1584975
  destination := 114035
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 938. -/
def maskMove938 : CheckedMaskMove where
  level := 5
  source := 1584975
  destination := 114035
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 939. -/
def maskMove939 : CheckedMaskMove where
  level := 5
  source := 1584991
  destination := 114043
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 940. -/
def maskMove940 : CheckedMaskMove where
  level := 5
  source := 1585007
  destination := 114039
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 941. -/
def maskMove941 : CheckedMaskMove where
  level := 5
  source := 1585023
  destination := 114047
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 942. -/
def maskMove942 : CheckedMaskMove where
  level := 5
  source := 1591647
  destination := 44413
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 943. -/
def maskMove943 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 944. -/
def maskMove944 : CheckedMaskMove where
  level := 5
  source := 1591679
  destination := 44415
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 945. -/
def maskMove945 : CheckedMaskMove where
  level := 5
  source := 1592143
  destination := 48822
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 946. -/
def maskMove946 : CheckedMaskMove where
  level := 5
  source := 1592159
  destination := 61117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 947. -/
def maskMove947 : CheckedMaskMove where
  level := 5
  source := 1592159
  destination := 61117
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 948. -/
def maskMove948 : CheckedMaskMove where
  level := 5
  source := 1592175
  destination := 48886
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 949. -/
def maskMove949 : CheckedMaskMove where
  level := 5
  source := 1592175
  destination := 48886
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 950. -/
def maskMove950 : CheckedMaskMove where
  level := 5
  source := 1592191
  destination := 61119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 951. -/
def maskMove951 : CheckedMaskMove where
  level := 5
  source := 1592191
  destination := 61119
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 952. -/
def maskMove952 : CheckedMaskMove where
  level := 5
  source := 1592191
  destination := 61119
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 953. -/
def maskMove953 : CheckedMaskMove where
  level := 5
  source := 1592191
  destination := 61119
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 954. -/
def maskMove954 : CheckedMaskMove where
  level := 5
  source := 1592671
  destination := 44542
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 955. -/
def maskMove955 : CheckedMaskMove where
  level := 5
  source := 1592703
  destination := 44543
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 956. -/
def maskMove956 : CheckedMaskMove where
  level := 5
  source := 1593167
  destination := 48823
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 957. -/
def maskMove957 : CheckedMaskMove where
  level := 5
  source := 1593183
  destination := 61181
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 958. -/
def maskMove958 : CheckedMaskMove where
  level := 5
  source := 1593183
  destination := 61181
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 959. -/
def maskMove959 : CheckedMaskMove where
  level := 5
  source := 1593199
  destination := 48887
  witness := ⟨#[2, 0, 3, 4, 5, 6, 1], #[1, 6, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 960. -/
def maskMove960 : CheckedMaskMove where
  level := 5
  source := 1593199
  destination := 48887
  witness := ⟨#[2, 1, 3, 4, 5, 6, 0], #[6, 1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 961. -/
def maskMove961 : CheckedMaskMove where
  level := 5
  source := 1593215
  destination := 61183
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 962. -/
def maskMove962 : CheckedMaskMove where
  level := 5
  source := 1593215
  destination := 61183
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 963. -/
def maskMove963 : CheckedMaskMove where
  level := 5
  source := 1593215
  destination := 61183
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 964. -/
def maskMove964 : CheckedMaskMove where
  level := 5
  source := 1593215
  destination := 61183
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 965. -/
def maskMove965 : CheckedMaskMove where
  level := 5
  source := 1600335
  destination := 111991
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 966. -/
def maskMove966 : CheckedMaskMove where
  level := 5
  source := 1600351
  destination := 112123
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 967. -/
def maskMove967 : CheckedMaskMove where
  level := 5
  source := 1600351
  destination := 112123
  witness := ⟨#[1, 4, 0, 6, 3, 2, 5], #[2, 0, 5, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 968. -/
def maskMove968 : CheckedMaskMove where
  level := 5
  source := 1600367
  destination := 112119
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 969. -/
def maskMove969 : CheckedMaskMove where
  level := 5
  source := 1600367
  destination := 112119
  witness := ⟨#[0, 3, 1, 6, 5, 4, 2], #[0, 2, 6, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 970. -/
def maskMove970 : CheckedMaskMove where
  level := 5
  source := 1600367
  destination := 112119
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 971. -/
def maskMove971 : CheckedMaskMove where
  level := 5
  source := 1600367
  destination := 112119
  witness := ⟨#[1, 3, 0, 6, 4, 5, 2], #[2, 0, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 972. -/
def maskMove972 : CheckedMaskMove where
  level := 5
  source := 1600383
  destination := 112127
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 973. -/
def maskMove973 : CheckedMaskMove where
  level := 5
  source := 1600383
  destination := 112127
  witness := ⟨#[0, 3, 1, 6, 5, 4, 2], #[0, 2, 6, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 974. -/
def maskMove974 : CheckedMaskMove where
  level := 5
  source := 1601359
  destination := 114039
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 975. -/
def maskMove975 : CheckedMaskMove where
  level := 5
  source := 1601375
  destination := 114171
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 976. -/
def maskMove976 : CheckedMaskMove where
  level := 5
  source := 1601391
  destination := 114167
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 977. -/
def maskMove977 : CheckedMaskMove where
  level := 5
  source := 1601391
  destination := 114167
  witness := ⟨#[0, 3, 1, 6, 5, 4, 2], #[0, 2, 6, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 978. -/
def maskMove978 : CheckedMaskMove where
  level := 5
  source := 1601391
  destination := 114167
  witness := ⟨#[1, 2, 0, 6, 4, 5, 3], #[2, 0, 1, 6, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 979. -/
def maskMove979 : CheckedMaskMove where
  level := 5
  source := 1601391
  destination := 114167
  witness := ⟨#[1, 3, 0, 6, 4, 5, 2], #[2, 0, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 980. -/
def maskMove980 : CheckedMaskMove where
  level := 5
  source := 1601407
  destination := 114175
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 981. -/
def maskMove981 : CheckedMaskMove where
  level := 5
  source := 1601407
  destination := 114175
  witness := ⟨#[0, 3, 1, 6, 5, 4, 2], #[0, 2, 6, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 982. -/
def maskMove982 : CheckedMaskMove where
  level := 5
  source := 1640783
  destination := 113970
  witness := ⟨#[2, 3, 5, 0, 4, 6, 1], #[3, 6, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 983. -/
def maskMove983 : CheckedMaskMove where
  level := 5
  source := 1640783
  destination := 113970
  witness := ⟨#[2, 5, 3, 4, 0, 1, 6], #[4, 5, 0, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 984. -/
def maskMove984 : CheckedMaskMove where
  level := 5
  source := 1640799
  destination := 114034
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 985. -/
def maskMove985 : CheckedMaskMove where
  level := 5
  source := 1640799
  destination := 114034
  witness := ⟨#[2, 5, 3, 4, 0, 1, 6], #[4, 5, 0, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 986. -/
def maskMove986 : CheckedMaskMove where
  level := 5
  source := 1640815
  destination := 114034
  witness := ⟨#[2, 3, 4, 1, 5, 6, 0], #[6, 3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 987. -/
def maskMove987 : CheckedMaskMove where
  level := 5
  source := 1640815
  destination := 114034
  witness := ⟨#[2, 3, 5, 0, 4, 6, 1], #[3, 6, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 988. -/
def maskMove988 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 989. -/
def maskMove989 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 990. -/
def maskMove990 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 991. -/
def maskMove991 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 2, 6, 1, 4, 5, 3], #[0, 3, 1, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 992. -/
def maskMove992 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 993. -/
def maskMove993 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 994. -/
def maskMove994 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 4, 2, 6, 3, 1, 5], #[0, 5, 2, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 995. -/
def maskMove995 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 4, 3, 5, 2, 1, 6], #[0, 5, 4, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 996. -/
def maskMove996 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 5, 1, 6, 3, 2, 4], #[0, 2, 5, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 997. -/
def maskMove997 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 5, 3, 4, 1, 2, 6], #[0, 4, 5, 2, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 998. -/
def maskMove998 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 6, 1, 5, 2, 3, 4], #[0, 2, 4, 5, 6, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 999. -/
def maskMove999 : CheckedMaskMove where
  level := 5
  source := 1640831
  destination := 120383
  witness := ⟨#[0, 6, 2, 4, 1, 3, 5], #[0, 4, 2, 5, 3, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1000. -/
def maskMove1000 : CheckedMaskMove where
  level := 5
  source := 1641295
  destination := 114040
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1001. -/
def maskMove1001 : CheckedMaskMove where
  level := 5
  source := 1641311
  destination := 114042
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1002. -/
def maskMove1002 : CheckedMaskMove where
  level := 5
  source := 1641327
  destination := 120569
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1003. -/
def maskMove1003 : CheckedMaskMove where
  level := 5
  source := 1641327
  destination := 120569
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1004. -/
def maskMove1004 : CheckedMaskMove where
  level := 5
  source := 1641343
  destination := 120639
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1005. -/
def maskMove1005 : CheckedMaskMove where
  level := 5
  source := 1641343
  destination := 120639
  witness := ⟨#[0, 1, 6, 2, 5, 4, 3], #[0, 1, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1006. -/
def maskMove1006 : CheckedMaskMove where
  level := 5
  source := 1641343
  destination := 120639
  witness := ⟨#[0, 4, 2, 6, 3, 1, 5], #[0, 5, 2, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1007. -/
def maskMove1007 : CheckedMaskMove where
  level := 5
  source := 1641343
  destination := 120639
  witness := ⟨#[0, 4, 3, 5, 2, 1, 6], #[0, 5, 4, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1008. -/
def maskMove1008 : CheckedMaskMove where
  level := 5
  source := 1641807
  destination := 114036
  witness := ⟨#[2, 3, 4, 1, 5, 6, 0], #[6, 3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1009. -/
def maskMove1009 : CheckedMaskMove where
  level := 5
  source := 1641807
  destination := 114036
  witness := ⟨#[3, 2, 5, 0, 4, 6, 1], #[3, 6, 1, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1010. -/
def maskMove1010 : CheckedMaskMove where
  level := 5
  source := 1641823
  destination := 120445
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1011. -/
def maskMove1011 : CheckedMaskMove where
  level := 5
  source := 1641839
  destination := 114038
  witness := ⟨#[2, 3, 4, 1, 5, 6, 0], #[6, 3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1012. -/
def maskMove1012 : CheckedMaskMove where
  level := 5
  source := 1641855
  destination := 120447
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1013. -/
def maskMove1013 : CheckedMaskMove where
  level := 5
  source := 1641855
  destination := 120447
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1014. -/
def maskMove1014 : CheckedMaskMove where
  level := 5
  source := 1642319
  destination := 120445
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1015. -/
def maskMove1015 : CheckedMaskMove where
  level := 5
  source := 1642335
  destination := 120701
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1016. -/
def maskMove1016 : CheckedMaskMove where
  level := 5
  source := 1642335
  destination := 120701
  witness := ⟨#[1, 0, 6, 2, 5, 4, 3], #[1, 0, 3, 6, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1017. -/
def maskMove1017 : CheckedMaskMove where
  level := 5
  source := 1642351
  destination := 120571
  witness := ⟨#[1, 0, 5, 3, 6, 4, 2], #[1, 0, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1018. -/
def maskMove1018 : CheckedMaskMove where
  level := 5
  source := 1642367
  destination := 120703
  witness := ⟨#[0, 1, 5, 3, 6, 4, 2], #[0, 1, 6, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1019. -/
def maskMove1019 : CheckedMaskMove where
  level := 5
  source := 1648975
  destination := 114036
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1020. -/
def maskMove1020 : CheckedMaskMove where
  level := 5
  source := 1648975
  destination := 114036
  witness := ⟨#[3, 5, 2, 4, 0, 1, 6], #[4, 5, 2, 0, 3, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1021. -/
def maskMove1021 : CheckedMaskMove where
  level := 5
  source := 1648991
  destination := 114038
  witness := ⟨#[2, 4, 3, 5, 1, 0, 6], #[5, 4, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1022. -/
def maskMove1022 : CheckedMaskMove where
  level := 5
  source := 1649007
  destination := 120445
  witness := ⟨#[0, 5, 1, 6, 3, 2, 4], #[0, 2, 5, 4, 6, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1023. -/
def maskMove1023 : CheckedMaskMove where
  level := 5
  source := 1649023
  destination := 120447
  witness := ⟨#[0, 4, 2, 6, 3, 1, 5], #[0, 5, 2, 4, 1, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007
end
