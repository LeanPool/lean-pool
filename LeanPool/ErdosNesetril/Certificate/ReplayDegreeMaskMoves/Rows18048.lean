/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayDegreeMasks

/-! Check relabelling witnesses used in the degree certificate. -/

@[expose] public section

namespace EN.Certificate.ReplayDegreeMaskMoves.Rows18048


/-- The checked mask and mark relabeling witness at position 0. -/
def maskMove0 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 1. -/
def maskMove1 : CheckedMaskMove where
  level := 5
  source := 111614
  destination := 111614
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 2. -/
def maskMove2 : CheckedMaskMove where
  level := 5
  source := 112638
  destination := 112638
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 3. -/
def maskMove3 : CheckedMaskMove where
  level := 5
  source := 127998
  destination := 114557
  witness := ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 4. -/
def maskMove4 : CheckedMaskMove where
  level := 5
  source := 129022
  destination := 129022
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 5. -/
def maskMove5 : CheckedMaskMove where
  level := 5
  source := 242686
  destination := 114557
  witness := ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 6. -/
def maskMove6 : CheckedMaskMove where
  level := 5
  source := 243710
  destination := 129022
  witness := ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 7. -/
def maskMove7 : CheckedMaskMove where
  level := 5
  source := 259070
  destination := 129022
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 8. -/
def maskMove8 : CheckedMaskMove where
  level := 5
  source := 260094
  destination := 260094
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 9. -/
def maskMove9 : CheckedMaskMove where
  level := 5
  source := 635902
  destination := 114557
  witness := ⟨#[0, 2, 4, 5, 1, 3, 6], #[0, 4, 1, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 10. -/
def maskMove10 : CheckedMaskMove where
  level := 5
  source := 636926
  destination := 129022
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 11. -/
def maskMove11 : CheckedMaskMove where
  level := 5
  source := 652286
  destination := 384763
  witness := ⟨#[0, 3, 1, 4, 2, 5, 6], #[0, 2, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 12. -/
def maskMove12 : CheckedMaskMove where
  level := 5
  source := 653310
  destination := 454654
  witness := ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 13. -/
def maskMove13 : CheckedMaskMove where
  level := 5
  source := 766974
  destination := 384763
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 14. -/
def maskMove14 : CheckedMaskMove where
  level := 5
  source := 767998
  destination := 454654
  witness := ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 15. -/
def maskMove15 : CheckedMaskMove where
  level := 5
  source := 783358
  destination := 454654
  witness := ⟨#[2, 4, 0, 1, 3, 5, 6], #[2, 3, 0, 4, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 16. -/
def maskMove16 : CheckedMaskMove where
  level := 5
  source := 784382
  destination := 522238
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 17. -/
def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1160190
  destination := 114557
  witness := ⟨#[0, 2, 4, 5, 3, 1, 6], #[0, 5, 1, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 18. -/
def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1161214
  destination := 129022
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 19. -/
def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1176574
  destination := 384763
  witness := ⟨#[0, 3, 1, 4, 5, 2, 6], #[0, 2, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 20. -/
def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1177598
  destination := 454654
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 21. -/
def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1291262
  destination := 384763
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 22. -/
def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1292286
  destination := 454654
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 23. -/
def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1307646
  destination := 454654
  witness := ⟨#[2, 4, 0, 1, 5, 3, 6], #[2, 3, 0, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 24. -/
def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1308670
  destination := 522238
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 25. -/
def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1684478
  destination := 129022
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 26. -/
def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1685502
  destination := 260094
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 27. -/
def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1700862
  destination := 454654
  witness := ⟨#[2, 4, 3, 5, 0, 1, 6], #[4, 5, 0, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 28. -/
def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1701886
  destination := 522238
  witness := ⟨#[0, 1, 4, 6, 2, 3, 5], #[0, 1, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 29. -/
def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1815550
  destination := 454654
  witness := ⟨#[2, 4, 5, 3, 0, 1, 6], #[4, 5, 0, 3, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 30. -/
def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1816574
  destination := 522238
  witness := ⟨#[0, 1, 6, 4, 2, 3, 5], #[0, 1, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 31. -/
def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1831934
  destination := 522238
  witness := ⟨#[4, 6, 0, 1, 2, 3, 5], #[2, 3, 4, 5, 0, 6, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 32. -/
def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1832958
  destination := 1015743
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 33. -/
def maskMove33 : CheckedMaskMove where
  level := 5
  source := 112606
  destination := 111614
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 34. -/
def maskMove34 : CheckedMaskMove where
  level := 5
  source := 128990
  destination := 114557
  witness := ⟨#[3, 1, 0, 2, 4, 5, 6], #[2, 1, 3, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 35. -/
def maskMove35 : CheckedMaskMove where
  level := 5
  source := 243678
  destination := 114557
  witness := ⟨#[2, 0, 3, 1, 4, 5, 6], #[1, 3, 0, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 36. -/
def maskMove36 : CheckedMaskMove where
  level := 5
  source := 260062
  destination := 129022
  witness := ⟨#[3, 2, 0, 1, 4, 5, 6], #[2, 3, 1, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 37. -/
def maskMove37 : CheckedMaskMove where
  level := 5
  source := 636894
  destination := 114557
  witness := ⟨#[2, 0, 4, 5, 1, 3, 6], #[1, 4, 0, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 38. -/
def maskMove38 : CheckedMaskMove where
  level := 5
  source := 653278
  destination := 384763
  witness := ⟨#[4, 1, 0, 3, 2, 5, 6], #[2, 1, 4, 3, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 39. -/
def maskMove39 : CheckedMaskMove where
  level := 5
  source := 767966
  destination := 384763
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 40. -/
def maskMove40 : CheckedMaskMove where
  level := 5
  source := 784350
  destination := 454654
  witness := ⟨#[4, 2, 0, 1, 3, 5, 6], #[2, 3, 1, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 41. -/
def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1161182
  destination := 114557
  witness := ⟨#[2, 0, 4, 5, 3, 1, 6], #[1, 5, 0, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 42. -/
def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1177566
  destination := 384763
  witness := ⟨#[4, 1, 0, 3, 5, 2, 6], #[2, 1, 5, 3, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 43. -/
def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1292254
  destination := 384763
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 44. -/
def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1308638
  destination := 454654
  witness := ⟨#[4, 2, 0, 1, 5, 3, 6], #[2, 3, 1, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 45. -/
def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1685470
  destination := 129022
  witness := ⟨#[3, 2, 4, 5, 0, 1, 6], #[4, 5, 1, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 46. -/
def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1701854
  destination := 454654
  witness := ⟨#[5, 3, 2, 4, 0, 1, 6], #[4, 5, 2, 1, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 47. -/
def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1816542
  destination := 454654
  witness := ⟨#[4, 2, 5, 3, 0, 1, 6], #[4, 5, 1, 3, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 48. -/
def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1832926
  destination := 522238
  witness := ⟨#[6, 4, 0, 1, 2, 3, 5], #[2, 3, 4, 5, 1, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 49. -/
def maskMove49 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 50. -/
def maskMove50 : CheckedMaskMove where
  level := 5
  source := 635870
  destination := 111614
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 51. -/
def maskMove51 : CheckedMaskMove where
  level := 5
  source := 652254
  destination := 114557
  witness := ⟨#[4, 5, 0, 2, 1, 3, 6], #[2, 4, 3, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 52. -/
def maskMove52 : CheckedMaskMove where
  level := 5
  source := 766942
  destination := 114557
  witness := ⟨#[4, 5, 2, 0, 1, 3, 6], #[3, 4, 2, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 53. -/
def maskMove53 : CheckedMaskMove where
  level := 5
  source := 783326
  destination := 129022
  witness := ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 54. -/
def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1684446
  destination := 112638
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 55. -/
def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1700830
  destination := 129022
  witness := ⟨#[4, 5, 2, 3, 0, 1, 6], #[4, 5, 2, 3, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 56. -/
def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1815518
  destination := 129022
  witness := ⟨#[4, 5, 3, 2, 0, 1, 6], #[4, 5, 3, 2, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 57. -/
def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1831902
  destination := 260094
  witness := ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 58. -/
def maskMove58 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 59. -/
def maskMove59 : CheckedMaskMove where
  level := 5
  source := 243678
  destination := 114557
  witness := ⟨#[3, 1, 2, 0, 4, 5, 6], #[3, 1, 2, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 60. -/
def maskMove60 : CheckedMaskMove where
  level := 5
  source := 767966
  destination := 384763
  witness := ⟨#[4, 1, 3, 0, 2, 5, 6], #[3, 1, 4, 2, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 61. -/
def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1292254
  destination := 384763
  witness := ⟨#[4, 1, 3, 0, 5, 2, 6], #[3, 1, 5, 2, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 62. -/
def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1816542
  destination := 454654
  witness := ⟨#[5, 3, 4, 2, 0, 1, 6], #[4, 5, 3, 1, 2, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 63. -/
def maskMove63 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 64. -/
def maskMove64 : CheckedMaskMove where
  level := 5
  source := 127966
  destination := 111614
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 65. -/
def maskMove65 : CheckedMaskMove where
  level := 5
  source := 259038
  destination := 112638
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 66. -/
def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1176542
  destination := 114557
  witness := ⟨#[4, 5, 0, 2, 3, 1, 6], #[2, 5, 3, 4, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 67. -/
def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1307614
  destination := 129022
  witness := ⟨#[4, 5, 0, 1, 3, 2, 6], #[2, 3, 5, 4, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 68. -/
def maskMove68 : CheckedMaskMove where
  level := 5
  source := 766974
  destination := 384763
  witness := ⟨#[0, 3, 5, 2, 1, 4, 6], #[0, 4, 3, 1, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 69. -/
def maskMove69 : CheckedMaskMove where
  level := 5
  source := 767998
  destination := 454654
  witness := ⟨#[0, 1, 5, 3, 2, 4, 6], #[0, 1, 4, 3, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 70. -/
def maskMove70 : CheckedMaskMove where
  level := 5
  source := 636894
  destination := 114557
  witness := ⟨#[3, 1, 4, 5, 0, 2, 6], #[4, 1, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 71. -/
def maskMove71 : CheckedMaskMove where
  level := 5
  source := 767966
  destination := 384763
  witness := ⟨#[4, 1, 5, 2, 0, 3, 6], #[4, 1, 3, 5, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 72. -/
def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1701854
  destination := 454654
  witness := ⟨#[4, 2, 3, 5, 0, 1, 6], #[4, 5, 1, 2, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 73. -/
def maskMove73 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 74. -/
def maskMove74 : CheckedMaskMove where
  level := 5
  source := 242654
  destination := 111614
  witness := ⟨#[2, 3, 1, 0, 4, 5, 6], #[3, 2, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 75. -/
def maskMove75 : CheckedMaskMove where
  level := 5
  source := 766942
  destination := 114557
  witness := ⟨#[4, 5, 3, 1, 0, 2, 6], #[4, 3, 5, 2, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 76. -/
def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1291230
  destination := 114557
  witness := ⟨#[4, 5, 2, 0, 3, 1, 6], #[3, 5, 2, 4, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 77. -/
def maskMove77 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 78. -/
def maskMove78 : CheckedMaskMove where
  level := 5
  source := 243710
  destination := 129022
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 79. -/
def maskMove79 : CheckedMaskMove where
  level := 5
  source := 767998
  destination := 454654
  witness := ⟨#[1, 0, 4, 2, 3, 5, 6], #[1, 0, 3, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 80. -/
def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1292286
  destination := 454654
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 81. -/
def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1816574
  destination := 522238
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 82. -/
def maskMove82 : CheckedMaskMove where
  level := 5
  source := 636894
  destination := 114557
  witness := ⟨#[2, 0, 5, 4, 1, 3, 6], #[1, 4, 0, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 83. -/
def maskMove83 : CheckedMaskMove where
  level := 5
  source := 653278
  destination := 384763
  witness := ⟨#[3, 0, 1, 4, 2, 5, 6], #[1, 2, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 84. -/
def maskMove84 : CheckedMaskMove where
  level := 5
  source := 766942
  destination := 114557
  witness := ⟨#[5, 4, 2, 0, 1, 3, 6], #[3, 4, 2, 5, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 85. -/
def maskMove85 : CheckedMaskMove where
  level := 5
  source := 784350
  destination := 454654
  witness := ⟨#[4, 2, 1, 0, 3, 5, 6], #[3, 2, 1, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 86. -/
def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1685470
  destination := 129022
  witness := ⟨#[3, 2, 5, 4, 0, 1, 6], #[4, 5, 1, 0, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 87. -/
def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1815518
  destination := 129022
  witness := ⟨#[5, 4, 3, 2, 0, 1, 6], #[4, 5, 3, 2, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 88. -/
def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1832926
  destination := 522238
  witness := ⟨#[6, 4, 1, 0, 2, 3, 5], #[3, 2, 4, 5, 1, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 89. -/
def maskMove89 : CheckedMaskMove where
  level := 4
  source := 15870
  destination := 15870
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 90. -/
def maskMove90 : CheckedMaskMove where
  level := 5
  source := 635902
  destination := 114557
  witness := ⟨#[1, 3, 4, 5, 0, 2, 6], #[4, 0, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 91. -/
def maskMove91 : CheckedMaskMove where
  level := 5
  source := 636926
  destination := 129022
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 92. -/
def maskMove92 : CheckedMaskMove where
  level := 5
  source := 766974
  destination := 384763
  witness := ⟨#[1, 4, 5, 2, 0, 3, 6], #[4, 0, 3, 5, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 93. -/
def maskMove93 : CheckedMaskMove where
  level := 5
  source := 767998
  destination := 454654
  witness := ⟨#[1, 0, 5, 3, 2, 4, 6], #[1, 0, 4, 3, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 94. -/
def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1161214
  destination := 129022
  witness := ⟨#[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 95. -/
def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1685502
  destination := 260094
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 96. -/
def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1701886
  destination := 522238
  witness := ⟨#[1, 0, 4, 6, 2, 3, 5], #[1, 0, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 97. -/
def maskMove97 : CheckedMaskMove where
  level := 5
  source := 653278
  destination := 384763
  witness := ⟨#[3, 0, 2, 5, 1, 4, 6], #[1, 4, 2, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 98. -/
def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1700830
  destination := 129022
  witness := ⟨#[5, 4, 2, 3, 0, 1, 6], #[4, 5, 2, 3, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 99. -/
def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1832926
  destination := 522238
  witness := ⟨#[6, 4, 2, 3, 0, 1, 5], #[4, 5, 2, 3, 1, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 100. -/
def maskMove100 : CheckedMaskMove where
  level := 5
  source := 766942
  destination := 114557
  witness := ⟨#[5, 4, 3, 1, 0, 2, 6], #[4, 3, 5, 2, 1, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 101. -/
def maskMove101 : CheckedMaskMove where
  level := 5
  source := 767966
  destination := 384763
  witness := ⟨#[3, 0, 5, 2, 1, 4, 6], #[1, 4, 3, 0, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 102. -/
def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1292254
  destination := 384763
  witness := ⟨#[3, 0, 5, 2, 4, 1, 6], #[1, 5, 3, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 103. -/
def maskMove103 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 104. -/
def maskMove104 : CheckedMaskMove where
  level := 5
  source := 111615
  destination := 111615
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 105. -/
def maskMove105 : CheckedMaskMove where
  level := 5
  source := 112639
  destination := 112639
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 106. -/
def maskMove106 : CheckedMaskMove where
  level := 5
  source := 127999
  destination := 114559
  witness := ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 107. -/
def maskMove107 : CheckedMaskMove where
  level := 5
  source := 129023
  destination := 129023
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 108. -/
def maskMove108 : CheckedMaskMove where
  level := 5
  source := 242687
  destination := 114559
  witness := ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 109. -/
def maskMove109 : CheckedMaskMove where
  level := 5
  source := 243711
  destination := 129023
  witness := ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 110. -/
def maskMove110 : CheckedMaskMove where
  level := 5
  source := 259071
  destination := 131007
  witness := ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 111. -/
def maskMove111 : CheckedMaskMove where
  level := 5
  source := 260095
  destination := 260095
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 112. -/
def maskMove112 : CheckedMaskMove where
  level := 5
  source := 635903
  destination := 114559
  witness := ⟨#[0, 2, 4, 5, 1, 3, 6], #[0, 4, 1, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 113. -/
def maskMove113 : CheckedMaskMove where
  level := 5
  source := 636927
  destination := 129023
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 114. -/
def maskMove114 : CheckedMaskMove where
  level := 5
  source := 652287
  destination := 384767
  witness := ⟨#[0, 3, 1, 4, 2, 5, 6], #[0, 2, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 115. -/
def maskMove115 : CheckedMaskMove where
  level := 5
  source := 653311
  destination := 454655
  witness := ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 116. -/
def maskMove116 : CheckedMaskMove where
  level := 5
  source := 766975
  destination := 384767
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 117. -/
def maskMove117 : CheckedMaskMove where
  level := 5
  source := 767999
  destination := 454655
  witness := ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 118. -/
def maskMove118 : CheckedMaskMove where
  level := 5
  source := 783359
  destination := 458687
  witness := ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 119. -/
def maskMove119 : CheckedMaskMove where
  level := 5
  source := 784383
  destination := 522239
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 120. -/
def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1160191
  destination := 114559
  witness := ⟨#[0, 2, 4, 5, 3, 1, 6], #[0, 5, 1, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 121. -/
def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1161215
  destination := 129023
  witness := ⟨#[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 122. -/
def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1176575
  destination := 384767
  witness := ⟨#[0, 3, 1, 4, 5, 2, 6], #[0, 2, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 123. -/
def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1177599
  destination := 454655
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 124. -/
def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1291263
  destination := 384767
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 125. -/
def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1292287
  destination := 454655
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 126. -/
def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1307647
  destination := 458687
  witness := ⟨#[0, 3, 1, 2, 6, 4, 5], #[0, 2, 3, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 127. -/
def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1308671
  destination := 522239
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 128. -/
def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1684479
  destination := 131007
  witness := ⟨#[0, 3, 4, 5, 1, 2, 6], #[0, 4, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 129. -/
def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1685503
  destination := 260095
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 130. -/
def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1700863
  destination := 458687
  witness := ⟨#[0, 3, 4, 6, 1, 2, 5], #[0, 4, 5, 1, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 131. -/
def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1701887
  destination := 522239
  witness := ⟨#[0, 1, 4, 6, 2, 3, 5], #[0, 1, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 132. -/
def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1815551
  destination := 458687
  witness := ⟨#[0, 3, 6, 4, 1, 2, 5], #[0, 4, 5, 1, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 133. -/
def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1816575
  destination := 522239
  witness := ⟨#[0, 1, 6, 4, 2, 3, 5], #[0, 1, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 134. -/
def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1831935
  destination := 1015743
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 135. -/
def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1832959
  destination := 1015807
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 136. -/
def maskMove136 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[0, 1, 5, 4, 3, 2], #[0, 1, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 137. -/
def maskMove137 : CheckedMaskMove where
  level := 5
  source := 127967
  destination := 113659
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 138. -/
def maskMove138 : CheckedMaskMove where
  level := 5
  source := 128991
  destination := 114559
  witness := ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 139. -/
def maskMove139 : CheckedMaskMove where
  level := 5
  source := 259039
  destination := 114686
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 140. -/
def maskMove140 : CheckedMaskMove where
  level := 5
  source := 260063
  destination := 131007
  witness := ⟨#[3, 0, 1, 2, 4, 5, 6], #[1, 2, 3, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 141. -/
def maskMove141 : CheckedMaskMove where
  level := 5
  source := 652255
  destination := 376311
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 142. -/
def maskMove142 : CheckedMaskMove where
  level := 5
  source := 653279
  destination := 384767
  witness := ⟨#[3, 0, 1, 4, 2, 5, 6], #[1, 2, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 143. -/
def maskMove143 : CheckedMaskMove where
  level := 5
  source := 783327
  destination := 385022
  witness := ⟨#[3, 4, 0, 1, 2, 5, 6], #[2, 3, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 144. -/
def maskMove144 : CheckedMaskMove where
  level := 5
  source := 784351
  destination := 458687
  witness := ⟨#[3, 0, 1, 2, 4, 6, 5], #[1, 2, 3, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 145. -/
def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1176543
  destination := 376311
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 146. -/
def maskMove146 : CheckedMaskMove where
  level := 5
  source := 1177567
  destination := 384767
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 147. -/
def maskMove147 : CheckedMaskMove where
  level := 5
  source := 1307615
  destination := 385022
  witness := ⟨#[3, 4, 0, 1, 5, 2, 6], #[2, 3, 5, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 148. -/
def maskMove148 : CheckedMaskMove where
  level := 5
  source := 1308639
  destination := 458687
  witness := ⟨#[3, 0, 1, 2, 6, 4, 5], #[1, 2, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 149. -/
def maskMove149 : CheckedMaskMove where
  level := 5
  source := 1700831
  destination := 385022
  witness := ⟨#[3, 4, 2, 5, 0, 1, 6], #[4, 5, 2, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 150. -/
def maskMove150 : CheckedMaskMove where
  level := 5
  source := 1701855
  destination := 458687
  witness := ⟨#[3, 0, 4, 6, 1, 2, 5], #[1, 4, 5, 0, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 151. -/
def maskMove151 : CheckedMaskMove where
  level := 5
  source := 1831903
  destination := 522238
  witness := ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 152. -/
def maskMove152 : CheckedMaskMove where
  level := 5
  source := 1832927
  destination := 1015743
  witness := ⟨#[1, 0, 3, 4, 5, 6, 2], #[1, 0, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 153. -/
def maskMove153 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 154. -/
def maskMove154 : CheckedMaskMove where
  level := 5
  source := 1831935
  destination := 1015743
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 155. -/
def maskMove155 : CheckedMaskMove where
  level := 5
  source := 112607
  destination := 111615
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 156. -/
def maskMove156 : CheckedMaskMove where
  level := 5
  source := 243679
  destination := 114559
  witness := ⟨#[2, 0, 3, 1, 4, 5, 6], #[1, 3, 0, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 157. -/
def maskMove157 : CheckedMaskMove where
  level := 5
  source := 636895
  destination := 114559
  witness := ⟨#[2, 0, 4, 5, 1, 3, 6], #[1, 4, 0, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 158. -/
def maskMove158 : CheckedMaskMove where
  level := 5
  source := 767967
  destination := 384767
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 159. -/
def maskMove159 : CheckedMaskMove where
  level := 5
  source := 1161183
  destination := 114559
  witness := ⟨#[2, 0, 4, 5, 3, 1, 6], #[1, 5, 0, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 160. -/
def maskMove160 : CheckedMaskMove where
  level := 5
  source := 1292255
  destination := 384767
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 161. -/
def maskMove161 : CheckedMaskMove where
  level := 5
  source := 1685471
  destination := 131007
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 162. -/
def maskMove162 : CheckedMaskMove where
  level := 5
  source := 1816543
  destination := 458687
  witness := ⟨#[3, 0, 6, 4, 1, 2, 5], #[1, 4, 5, 0, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 163. -/
def maskMove163 : CheckedMaskMove where
  level := 5
  source := 242655
  destination := 113659
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 164. -/
def maskMove164 : CheckedMaskMove where
  level := 5
  source := 766943
  destination := 376311
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 165. -/
def maskMove165 : CheckedMaskMove where
  level := 5
  source := 1291231
  destination := 376311
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 166. -/
def maskMove166 : CheckedMaskMove where
  level := 5
  source := 1815519
  destination := 385022
  witness := ⟨#[3, 4, 5, 2, 0, 1, 6], #[4, 5, 3, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 167. -/
def maskMove167 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 168. -/
def maskMove168 : CheckedMaskMove where
  level := 5
  source := 635871
  destination := 113659
  witness := ⟨#[1, 2, 4, 5, 0, 3, 6], #[4, 0, 1, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 169. -/
def maskMove169 : CheckedMaskMove where
  level := 5
  source := 1684447
  destination := 114686
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 170. -/
def maskMove170 : CheckedMaskMove where
  level := 5
  source := 766975
  destination := 384767
  witness := ⟨#[0, 3, 5, 2, 1, 4, 6], #[0, 4, 3, 1, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 171. -/
def maskMove171 : CheckedMaskMove where
  level := 5
  source := 767999
  destination := 454655
  witness := ⟨#[0, 1, 5, 3, 2, 4, 6], #[0, 1, 4, 3, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 172. -/
def maskMove172 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 173. -/
def maskMove173 : CheckedMaskMove where
  level := 5
  source := 766943
  destination := 376311
  witness := ⟨#[2, 3, 5, 1, 0, 4, 6], #[4, 3, 0, 1, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 174. -/
def maskMove174 : CheckedMaskMove where
  level := 5
  source := 767967
  destination := 384767
  witness := ⟨#[3, 0, 5, 2, 1, 4, 6], #[1, 4, 3, 0, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 175. -/
def maskMove175 : CheckedMaskMove where
  level := 5
  source := 1700863
  destination := 458687
  witness := ⟨#[0, 4, 3, 5, 1, 2, 6], #[0, 4, 5, 2, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 176. -/
def maskMove176 : CheckedMaskMove where
  level := 5
  source := 1815551
  destination := 458687
  witness := ⟨#[0, 4, 5, 3, 1, 2, 6], #[0, 4, 5, 3, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 177. -/
def maskMove177 : CheckedMaskMove where
  level := 5
  source := 1831935
  destination := 1015743
  witness := ⟨#[0, 5, 1, 2, 3, 4, 6], #[0, 2, 3, 4, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 178. -/
def maskMove178 : CheckedMaskMove where
  level := 5
  source := 1832927
  destination := 1015743
  witness := ⟨#[3, 0, 1, 2, 5, 6, 4], #[1, 2, 3, 0, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 179. -/
def maskMove179 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 180. -/
def maskMove180 : CheckedMaskMove where
  level := 5
  source := 783359
  destination := 458687
  witness := ⟨#[0, 4, 1, 2, 3, 5, 6], #[0, 2, 3, 4, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 181. -/
def maskMove181 : CheckedMaskMove where
  level := 5
  source := 1307647
  destination := 458687
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 182. -/
def maskMove182 : CheckedMaskMove where
  level := 5
  source := 1701855
  destination := 458687
  witness := ⟨#[4, 0, 3, 5, 1, 2, 6], #[1, 4, 5, 2, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 183. -/
def maskMove183 : CheckedMaskMove where
  level := 5
  source := 1816543
  destination := 458687
  witness := ⟨#[4, 0, 5, 3, 1, 2, 6], #[1, 4, 5, 3, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 184. -/
def maskMove184 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 185. -/
def maskMove185 : CheckedMaskMove where
  level := 5
  source := 243711
  destination := 129023
  witness := ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 186. -/
def maskMove186 : CheckedMaskMove where
  level := 5
  source := 767999
  destination := 454655
  witness := ⟨#[1, 0, 4, 2, 3, 5, 6], #[1, 0, 3, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 187. -/
def maskMove187 : CheckedMaskMove where
  level := 5
  source := 1292287
  destination := 454655
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 188. -/
def maskMove188 : CheckedMaskMove where
  level := 5
  source := 1816575
  destination := 522239
  witness := ⟨#[1, 0, 6, 4, 2, 3, 5], #[1, 0, 4, 5, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 189. -/
def maskMove189 : CheckedMaskMove where
  level := 5
  source := 260063
  destination := 131007
  witness := ⟨#[3, 0, 2, 1, 4, 5, 6], #[1, 3, 2, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 190. -/
def maskMove190 : CheckedMaskMove where
  level := 5
  source := 784351
  destination := 458687
  witness := ⟨#[3, 0, 2, 1, 4, 6, 5], #[1, 3, 2, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 191. -/
def maskMove191 : CheckedMaskMove where
  level := 5
  source := 1308639
  destination := 458687
  witness := ⟨#[3, 0, 2, 1, 6, 4, 5], #[1, 3, 2, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 192. -/
def maskMove192 : CheckedMaskMove where
  level := 5
  source := 1832927
  destination := 1015743
  witness := ⟨#[3, 0, 2, 1, 5, 6, 4], #[1, 3, 2, 0, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 193. -/
def maskMove193 : CheckedMaskMove where
  level := 5
  source := 636895
  destination := 114559
  witness := ⟨#[2, 0, 5, 4, 1, 3, 6], #[1, 4, 0, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 194. -/
def maskMove194 : CheckedMaskMove where
  level := 5
  source := 766943
  destination := 376311
  witness := ⟨#[3, 2, 4, 0, 1, 5, 6], #[3, 4, 1, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 195. -/
def maskMove195 : CheckedMaskMove where
  level := 5
  source := 1685471
  destination := 131007
  witness := ⟨#[3, 0, 5, 4, 1, 2, 6], #[1, 4, 5, 0, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 196. -/
def maskMove196 : CheckedMaskMove where
  level := 5
  source := 1815519
  destination := 385022
  witness := ⟨#[4, 3, 5, 2, 0, 1, 6], #[4, 5, 3, 1, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 197. -/
def maskMove197 : CheckedMaskMove where
  level := 4
  source := 15871
  destination := 15871
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 198. -/
def maskMove198 : CheckedMaskMove where
  level := 5
  source := 636927
  destination := 129023
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 199. -/
def maskMove199 : CheckedMaskMove where
  level := 5
  source := 767999
  destination := 454655
  witness := ⟨#[1, 0, 5, 3, 2, 4, 6], #[1, 0, 4, 3, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 200. -/
def maskMove200 : CheckedMaskMove where
  level := 5
  source := 1161215
  destination := 129023
  witness := ⟨#[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 201. -/
def maskMove201 : CheckedMaskMove where
  level := 5
  source := 1685503
  destination := 260095
  witness := ⟨#[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 202. -/
def maskMove202 : CheckedMaskMove where
  level := 5
  source := 1701887
  destination := 522239
  witness := ⟨#[1, 0, 4, 6, 2, 3, 5], #[1, 0, 4, 5, 2, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 203. -/
def maskMove203 : CheckedMaskMove where
  level := 5
  source := 653279
  destination := 384767
  witness := ⟨#[3, 0, 2, 5, 1, 4, 6], #[1, 4, 2, 0, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 204. -/
def maskMove204 : CheckedMaskMove where
  level := 5
  source := 784351
  destination := 458687
  witness := ⟨#[4, 0, 1, 2, 3, 5, 6], #[1, 2, 3, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 205. -/
def maskMove205 : CheckedMaskMove where
  level := 5
  source := 1177567
  destination := 384767
  witness := ⟨#[3, 0, 2, 5, 4, 1, 6], #[1, 5, 2, 0, 4, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 206. -/
def maskMove206 : CheckedMaskMove where
  level := 5
  source := 1308639
  destination := 458687
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 207. -/
def maskMove207 : CheckedMaskMove where
  level := 5
  source := 1700831
  destination := 385022
  witness := ⟨#[4, 3, 2, 5, 0, 1, 6], #[4, 5, 2, 1, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 208. -/
def maskMove208 : CheckedMaskMove where
  level := 5
  source := 1832927
  destination := 1015743
  witness := ⟨#[5, 0, 3, 4, 1, 2, 6], #[1, 4, 5, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 209. -/
def maskMove209 : CheckedMaskMove where
  level := 5
  source := 766943
  destination := 376311
  witness := ⟨#[3, 2, 5, 1, 0, 4, 6], #[4, 3, 1, 0, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 210. -/
def maskMove210 : CheckedMaskMove where
  level := 5
  source := 1292255
  destination := 384767
  witness := ⟨#[3, 0, 5, 2, 4, 1, 6], #[1, 5, 3, 0, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 211. -/
def maskMove211 : CheckedMaskMove where
  level := 5
  source := 1832927
  destination := 1015743
  witness := ⟨#[5, 0, 1, 2, 3, 4, 6], #[1, 2, 3, 4, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 212. -/
def maskMove212 : CheckedMaskMove where
  level := 5
  source := 1160159
  destination := 113659
  witness := ⟨#[1, 2, 4, 5, 3, 0, 6], #[5, 0, 1, 4, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 213. -/
def maskMove213 : CheckedMaskMove where
  level := 5
  source := 783327
  destination := 385022
  witness := ⟨#[3, 4, 1, 0, 2, 5, 6], #[3, 2, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 214. -/
def maskMove214 : CheckedMaskMove where
  level := 5
  source := 1831903
  destination := 522238
  witness := ⟨#[4, 5, 1, 0, 2, 3, 6], #[3, 2, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 215. -/
def maskMove215 : CheckedMaskMove where
  level := 5
  source := 635871
  destination := 113659
  witness := ⟨#[1, 2, 5, 4, 0, 3, 6], #[4, 0, 1, 5, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 216. -/
def maskMove216 : CheckedMaskMove where
  level := 5
  source := 1684447
  destination := 114686
  witness := ⟨#[2, 3, 5, 4, 0, 1, 6], #[4, 5, 0, 1, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 217. -/
def maskMove217 : CheckedMaskMove where
  level := 5
  source := 1291263
  destination := 384767
  witness := ⟨#[0, 3, 5, 2, 4, 1, 6], #[0, 5, 3, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 218. -/
def maskMove218 : CheckedMaskMove where
  level := 5
  source := 1292287
  destination := 454655
  witness := ⟨#[0, 1, 5, 3, 4, 2, 6], #[0, 1, 5, 3, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 219. -/
def maskMove219 : CheckedMaskMove where
  level := 5
  source := 1291231
  destination := 376311
  witness := ⟨#[2, 3, 5, 1, 4, 0, 6], #[5, 3, 0, 1, 4, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 220. -/
def maskMove220 : CheckedMaskMove where
  level := 5
  source := 242687
  destination := 114559
  witness := ⟨#[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 221. -/
def maskMove221 : CheckedMaskMove where
  level := 5
  source := 243711
  destination := 129023
  witness := ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 222. -/
def maskMove222 : CheckedMaskMove where
  level := 5
  source := 1160191
  destination := 114559
  witness := ⟨#[0, 2, 5, 4, 3, 1, 6], #[0, 5, 1, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 223. -/
def maskMove223 : CheckedMaskMove where
  level := 5
  source := 1161215
  destination := 129023
  witness := ⟨#[0, 1, 5, 4, 3, 2, 6], #[0, 1, 5, 4, 3, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 224. -/
def maskMove224 : CheckedMaskMove where
  level := 5
  source := 1307647
  destination := 458687
  witness := ⟨#[0, 4, 2, 1, 5, 3, 6], #[0, 3, 2, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 225. -/
def maskMove225 : CheckedMaskMove where
  level := 5
  source := 1308671
  destination := 522239
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 226. -/
def maskMove226 : CheckedMaskMove where
  level := 5
  source := 1815551
  destination := 458687
  witness := ⟨#[0, 4, 5, 3, 2, 1, 6], #[0, 5, 4, 3, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 227. -/
def maskMove227 : CheckedMaskMove where
  level := 5
  source := 1816575
  destination := 522239
  witness := ⟨#[0, 1, 6, 4, 3, 2, 5], #[0, 1, 5, 4, 3, 6, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 228. -/
def maskMove228 : CheckedMaskMove where
  level := 5
  source := 1307615
  destination := 385022
  witness := ⟨#[3, 4, 1, 0, 5, 2, 6], #[3, 2, 5, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 229. -/
def maskMove229 : CheckedMaskMove where
  level := 5
  source := 1308639
  destination := 458687
  witness := ⟨#[4, 0, 2, 1, 5, 3, 6], #[1, 3, 2, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 230. -/
def maskMove230 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 231. -/
def maskMove231 : CheckedMaskMove where
  level := 5
  source := 113663
  destination := 113663
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 232. -/
def maskMove232 : CheckedMaskMove where
  level := 5
  source := 114687
  destination := 114687
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 233. -/
def maskMove233 : CheckedMaskMove where
  level := 5
  source := 130047
  destination := 114687
  witness := ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 234. -/
def maskMove234 : CheckedMaskMove where
  level := 5
  source := 131071
  destination := 131071
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 235. -/
def maskMove235 : CheckedMaskMove where
  level := 5
  source := 244735
  destination := 114687
  witness := ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 236. -/
def maskMove236 : CheckedMaskMove where
  level := 5
  source := 245759
  destination := 131071
  witness := ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 237. -/
def maskMove237 : CheckedMaskMove where
  level := 5
  source := 261119
  destination := 131071
  witness := ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 238. -/
def maskMove238 : CheckedMaskMove where
  level := 5
  source := 262143
  destination := 262143
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 239. -/
def maskMove239 : CheckedMaskMove where
  level := 5
  source := 637951
  destination := 376319
  witness := ⟨#[0, 2, 3, 4, 1, 5, 6], #[0, 4, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 240. -/
def maskMove240 : CheckedMaskMove where
  level := 5
  source := 638975
  destination := 385023
  witness := ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 241. -/
def maskMove241 : CheckedMaskMove where
  level := 5
  source := 654335
  destination := 385023
  witness := ⟨#[0, 3, 1, 4, 2, 5, 6], #[0, 2, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 242. -/
def maskMove242 : CheckedMaskMove where
  level := 5
  source := 655359
  destination := 458751
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 243. -/
def maskMove243 : CheckedMaskMove where
  level := 5
  source := 769023
  destination := 385023
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 244. -/
def maskMove244 : CheckedMaskMove where
  level := 5
  source := 770047
  destination := 458751
  witness := ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 245. -/
def maskMove245 : CheckedMaskMove where
  level := 5
  source := 785407
  destination := 458751
  witness := ⟨#[0, 3, 1, 2, 4, 6, 5], #[0, 2, 3, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 246. -/
def maskMove246 : CheckedMaskMove where
  level := 5
  source := 786431
  destination := 524287
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 247. -/
def maskMove247 : CheckedMaskMove where
  level := 5
  source := 1162239
  destination := 376319
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 248. -/
def maskMove248 : CheckedMaskMove where
  level := 5
  source := 1163263
  destination := 385023
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 249. -/
def maskMove249 : CheckedMaskMove where
  level := 5
  source := 1178623
  destination := 385023
  witness := ⟨#[0, 3, 1, 4, 5, 2, 6], #[0, 2, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 250. -/
def maskMove250 : CheckedMaskMove where
  level := 5
  source := 1179647
  destination := 458751
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 251. -/
def maskMove251 : CheckedMaskMove where
  level := 5
  source := 1293311
  destination := 385023
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 252. -/
def maskMove252 : CheckedMaskMove where
  level := 5
  source := 1294335
  destination := 458751
  witness := ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3, 2, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 253. -/
def maskMove253 : CheckedMaskMove where
  level := 5
  source := 1309695
  destination := 458751
  witness := ⟨#[0, 3, 1, 2, 6, 4, 5], #[0, 2, 3, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 254. -/
def maskMove254 : CheckedMaskMove where
  level := 5
  source := 1310719
  destination := 524287
  witness := ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 255. -/
def maskMove255 : CheckedMaskMove where
  level := 5
  source := 1686527
  destination := 393151
  witness := ⟨#[0, 3, 4, 5, 1, 2, 6], #[0, 4, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 256. -/
def maskMove256 : CheckedMaskMove where
  level := 5
  source := 1687551
  destination := 522239
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 257. -/
def maskMove257 : CheckedMaskMove where
  level := 5
  source := 1702911
  destination := 522239
  witness := ⟨#[0, 4, 1, 5, 2, 3, 6], #[0, 2, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 258. -/
def maskMove258 : CheckedMaskMove where
  level := 5
  source := 1703935
  destination := 1015807
  witness := ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 259. -/
def maskMove259 : CheckedMaskMove where
  level := 5
  source := 1817599
  destination := 522239
  witness := ⟨#[0, 4, 5, 1, 2, 3, 6], #[0, 3, 4, 5, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 260. -/
def maskMove260 : CheckedMaskMove where
  level := 5
  source := 1818623
  destination := 1015807
  witness := ⟨#[0, 1, 5, 2, 3, 4, 6], #[0, 1, 3, 4, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 261. -/
def maskMove261 : CheckedMaskMove where
  level := 5
  source := 1833983
  destination := 1015807
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 262. -/
def maskMove262 : CheckedMaskMove where
  level := 5
  source := 1835007
  destination := 1048575
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 263. -/
def maskMove263 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 264. -/
def maskMove264 : CheckedMaskMove where
  level := 5
  source := 130015
  destination := 113663
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 265. -/
def maskMove265 : CheckedMaskMove where
  level := 5
  source := 131039
  destination := 114687
  witness := ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 266. -/
def maskMove266 : CheckedMaskMove where
  level := 5
  source := 261087
  destination := 114687
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 267. -/
def maskMove267 : CheckedMaskMove where
  level := 5
  source := 262111
  destination := 131071
  witness := ⟨#[3, 0, 1, 2, 4, 5, 6], #[1, 2, 3, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 268. -/
def maskMove268 : CheckedMaskMove where
  level := 5
  source := 654303
  destination := 376319
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 269. -/
def maskMove269 : CheckedMaskMove where
  level := 5
  source := 655327
  destination := 385023
  witness := ⟨#[3, 0, 1, 4, 2, 5, 6], #[1, 2, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 270. -/
def maskMove270 : CheckedMaskMove where
  level := 5
  source := 785375
  destination := 385023
  witness := ⟨#[3, 4, 0, 1, 2, 5, 6], #[2, 3, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 271. -/
def maskMove271 : CheckedMaskMove where
  level := 5
  source := 786399
  destination := 458751
  witness := ⟨#[3, 0, 1, 2, 4, 6, 5], #[1, 2, 3, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 272. -/
def maskMove272 : CheckedMaskMove where
  level := 5
  source := 1178591
  destination := 376319
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 273. -/
def maskMove273 : CheckedMaskMove where
  level := 5
  source := 1179615
  destination := 385023
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 274. -/
def maskMove274 : CheckedMaskMove where
  level := 5
  source := 1309663
  destination := 385023
  witness := ⟨#[3, 4, 0, 1, 5, 2, 6], #[2, 3, 5, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 275. -/
def maskMove275 : CheckedMaskMove where
  level := 5
  source := 1310687
  destination := 458751
  witness := ⟨#[3, 0, 1, 2, 6, 4, 5], #[1, 2, 3, 0, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 276. -/
def maskMove276 : CheckedMaskMove where
  level := 5
  source := 1702879
  destination := 393151
  witness := ⟨#[3, 4, 0, 5, 1, 2, 6], #[2, 4, 5, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 277. -/
def maskMove277 : CheckedMaskMove where
  level := 5
  source := 1703903
  destination := 522239
  witness := ⟨#[4, 0, 1, 5, 2, 3, 6], #[1, 2, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 278. -/
def maskMove278 : CheckedMaskMove where
  level := 5
  source := 1833951
  destination := 522239
  witness := ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 279. -/
def maskMove279 : CheckedMaskMove where
  level := 5
  source := 1834975
  destination := 1015807
  witness := ⟨#[3, 0, 1, 2, 5, 6, 4], #[1, 2, 3, 0, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 280. -/
def maskMove280 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 281. -/
def maskMove281 : CheckedMaskMove where
  level := 5
  source := 637919
  destination := 375791
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 282. -/
def maskMove282 : CheckedMaskMove where
  level := 5
  source := 638943
  destination := 376319
  witness := ⟨#[2, 0, 3, 4, 1, 5, 6], #[1, 4, 0, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 283. -/
def maskMove283 : CheckedMaskMove where
  level := 5
  source := 768991
  destination := 376319
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 284. -/
def maskMove284 : CheckedMaskMove where
  level := 5
  source := 770015
  destination := 385023
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 285. -/
def maskMove285 : CheckedMaskMove where
  level := 5
  source := 1686495
  destination := 376830
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 286. -/
def maskMove286 : CheckedMaskMove where
  level := 5
  source := 1687519
  destination := 393151
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 287. -/
def maskMove287 : CheckedMaskMove where
  level := 5
  source := 1817567
  destination := 393151
  witness := ⟨#[3, 4, 5, 0, 1, 2, 6], #[3, 4, 5, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 288. -/
def maskMove288 : CheckedMaskMove where
  level := 5
  source := 1818591
  destination := 522239
  witness := ⟨#[4, 0, 5, 1, 2, 3, 6], #[1, 3, 4, 5, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 289. -/
def maskMove289 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 290. -/
def maskMove290 : CheckedMaskMove where
  level := 5
  source := 1818623
  destination := 1015807
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 291. -/
def maskMove291 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 292. -/
def maskMove292 : CheckedMaskMove where
  level := 5
  source := 114655
  destination := 113663
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 293. -/
def maskMove293 : CheckedMaskMove where
  level := 5
  source := 245727
  destination := 114687
  witness := ⟨#[2, 0, 3, 1, 4, 5, 6], #[1, 3, 0, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 294. -/
def maskMove294 : CheckedMaskMove where
  level := 5
  source := 1163231
  destination := 376319
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 295. -/
def maskMove295 : CheckedMaskMove where
  level := 5
  source := 1294303
  destination := 385023
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 296. -/
def maskMove296 : CheckedMaskMove where
  level := 5
  source := 244703
  destination := 113663
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 297. -/
def maskMove297 : CheckedMaskMove where
  level := 5
  source := 1293279
  destination := 376319
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 298. -/
def maskMove298 : CheckedMaskMove where
  level := 5
  source := 655359
  destination := 458751
  witness := ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 299. -/
def maskMove299 : CheckedMaskMove where
  level := 5
  source := 770047
  destination := 458751
  witness := ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 300. -/
def maskMove300 : CheckedMaskMove where
  level := 5
  source := 1179647
  destination := 458751
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 301. -/
def maskMove301 : CheckedMaskMove where
  level := 5
  source := 1294335
  destination := 458751
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 302. -/
def maskMove302 : CheckedMaskMove where
  level := 5
  source := 1833983
  destination := 1015807
  witness := ⟨#[0, 5, 1, 2, 3, 4, 6], #[0, 2, 3, 4, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 303. -/
def maskMove303 : CheckedMaskMove where
  level := 5
  source := 1162207
  destination := 375791
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 304. -/
def maskMove304 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 305. -/
def maskMove305 : CheckedMaskMove where
  level := 5
  source := 261119
  destination := 131071
  witness := ⟨#[2, 3, 1, 0, 4, 5, 6], #[3, 2, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 306. -/
def maskMove306 : CheckedMaskMove where
  level := 5
  source := 785407
  destination := 458751
  witness := ⟨#[2, 3, 1, 0, 4, 6, 5], #[3, 2, 0, 1, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 307. -/
def maskMove307 : CheckedMaskMove where
  level := 5
  source := 1309695
  destination := 458751
  witness := ⟨#[2, 3, 1, 0, 6, 4, 5], #[3, 2, 0, 1, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 308. -/
def maskMove308 : CheckedMaskMove where
  level := 5
  source := 1703935
  destination := 1015807
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 309. -/
def maskMove309 : CheckedMaskMove where
  level := 5
  source := 1833983
  destination := 1015807
  witness := ⟨#[2, 3, 1, 0, 5, 6, 4], #[3, 2, 0, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 310. -/
def maskMove310 : CheckedMaskMove where
  level := 5
  source := 654303
  destination := 376319
  witness := ⟨#[3, 4, 0, 2, 1, 5, 6], #[2, 4, 3, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 311. -/
def maskMove311 : CheckedMaskMove where
  level := 5
  source := 768991
  destination := 376319
  witness := ⟨#[3, 4, 2, 0, 1, 5, 6], #[3, 4, 2, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 312. -/
def maskMove312 : CheckedMaskMove where
  level := 5
  source := 786399
  destination := 458751
  witness := ⟨#[3, 2, 1, 0, 4, 6, 5], #[3, 2, 1, 0, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 313. -/
def maskMove313 : CheckedMaskMove where
  level := 5
  source := 1702879
  destination := 393151
  witness := ⟨#[4, 5, 0, 3, 1, 2, 6], #[2, 4, 5, 3, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 314. -/
def maskMove314 : CheckedMaskMove where
  level := 5
  source := 1817567
  destination := 393151
  witness := ⟨#[4, 5, 3, 0, 1, 2, 6], #[3, 4, 5, 2, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 315. -/
def maskMove315 : CheckedMaskMove where
  level := 5
  source := 1834975
  destination := 1015807
  witness := ⟨#[3, 2, 1, 0, 5, 6, 4], #[3, 2, 1, 0, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 316. -/
def maskMove316 : CheckedMaskMove where
  level := 5
  source := 654335
  destination := 385023
  witness := ⟨#[1, 3, 0, 4, 2, 5, 6], #[2, 0, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 317. -/
def maskMove317 : CheckedMaskMove where
  level := 5
  source := 1702911
  destination := 522239
  witness := ⟨#[1, 4, 0, 5, 2, 3, 6], #[2, 0, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 318. -/
def maskMove318 : CheckedMaskMove where
  level := 5
  source := 655327
  destination := 385023
  witness := ⟨#[3, 1, 0, 4, 2, 5, 6], #[2, 1, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 319. -/
def maskMove319 : CheckedMaskMove where
  level := 5
  source := 1703903
  destination := 522239
  witness := ⟨#[4, 1, 0, 5, 2, 3, 6], #[2, 1, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 320. -/
def maskMove320 : CheckedMaskMove where
  level := 5
  source := 637919
  destination := 375791
  witness := ⟨#[2, 3, 1, 4, 0, 5, 6], #[4, 2, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 321. -/
def maskMove321 : CheckedMaskMove where
  level := 5
  source := 1686495
  destination := 376830
  witness := ⟨#[3, 4, 2, 5, 0, 1, 6], #[4, 5, 2, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 322. -/
def maskMove322 : CheckedMaskMove where
  level := 5
  source := 785407
  destination := 458751
  witness := ⟨#[0, 4, 1, 2, 3, 5, 6], #[0, 2, 3, 4, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 323. -/
def maskMove323 : CheckedMaskMove where
  level := 5
  source := 1309695
  destination := 458751
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 324. -/
def maskMove324 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 325. -/
def maskMove325 : CheckedMaskMove where
  level := 5
  source := 1834975
  destination := 1015807
  witness := ⟨#[5, 0, 1, 2, 3, 4, 6], #[1, 2, 3, 4, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 326. -/
def maskMove326 : CheckedMaskMove where
  level := 5
  source := 786399
  destination := 458751
  witness := ⟨#[4, 0, 1, 2, 3, 5, 6], #[1, 2, 3, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 327. -/
def maskMove327 : CheckedMaskMove where
  level := 5
  source := 1310687
  destination := 458751
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 328. -/
def maskMove328 : CheckedMaskMove where
  level := 4
  source := 16383
  destination := 16383
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 329. -/
def maskMove329 : CheckedMaskMove where
  level := 5
  source := 1163263
  destination := 385023
  witness := ⟨#[1, 0, 3, 4, 5, 2, 6], #[1, 0, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 330. -/
def maskMove330 : CheckedMaskMove where
  level := 5
  source := 1179647
  destination := 458751
  witness := ⟨#[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 331. -/
def maskMove331 : CheckedMaskMove where
  level := 5
  source := 1294335
  destination := 458751
  witness := ⟨#[1, 0, 4, 2, 5, 3, 6], #[1, 0, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 332. -/
def maskMove332 : CheckedMaskMove where
  level := 5
  source := 1310719
  destination := 524287
  witness := ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 333. -/
def maskMove333 : CheckedMaskMove where
  level := 5
  source := 131039
  destination := 114687
  witness := ⟨#[2, 0, 1, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 334. -/
def maskMove334 : CheckedMaskMove where
  level := 5
  source := 262111
  destination := 131071
  witness := ⟨#[3, 0, 1, 2, 5, 4, 6], #[1, 2, 3, 0, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 335. -/
def maskMove335 : CheckedMaskMove where
  level := 5
  source := 1178591
  destination := 376319
  witness := ⟨#[3, 2, 0, 4, 5, 1, 6], #[2, 5, 1, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 336. -/
def maskMove336 : CheckedMaskMove where
  level := 5
  source := 1309663
  destination := 385023
  witness := ⟨#[4, 3, 0, 1, 5, 2, 6], #[2, 3, 5, 1, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 337. -/
def maskMove337 : CheckedMaskMove where
  level := 5
  source := 1703903
  destination := 522239
  witness := ⟨#[4, 0, 1, 5, 3, 2, 6], #[1, 2, 5, 4, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 338. -/
def maskMove338 : CheckedMaskMove where
  level := 5
  source := 1834975
  destination := 1015807
  witness := ⟨#[5, 0, 1, 2, 4, 3, 6], #[1, 2, 3, 5, 4, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 339. -/
def maskMove339 : CheckedMaskMove where
  level := 5
  source := 1687519
  destination := 393151
  witness := ⟨#[3, 0, 4, 5, 2, 1, 6], #[1, 5, 4, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 340. -/
def maskMove340 : CheckedMaskMove where
  level := 5
  source := 1818591
  destination := 522239
  witness := ⟨#[4, 0, 5, 1, 3, 2, 6], #[1, 3, 5, 4, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 341. -/
def maskMove341 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 342. -/
def maskMove342 : CheckedMaskMove where
  level := 5
  source := 375807
  destination := 375807
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 343. -/
def maskMove343 : CheckedMaskMove where
  level := 5
  source := 376831
  destination := 376831
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 344. -/
def maskMove344 : CheckedMaskMove where
  level := 5
  source := 392191
  destination := 376831
  witness := ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 345. -/
def maskMove345 : CheckedMaskMove where
  level := 5
  source := 393215
  destination := 393215
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 346. -/
def maskMove346 : CheckedMaskMove where
  level := 5
  source := 506879
  destination := 376831
  witness := ⟨#[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 347. -/
def maskMove347 : CheckedMaskMove where
  level := 5
  source := 507903
  destination := 393215
  witness := ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 348. -/
def maskMove348 : CheckedMaskMove where
  level := 5
  source := 523263
  destination := 393215
  witness := ⟨#[0, 3, 1, 2, 4, 5, 6], #[0, 2, 3, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 349. -/
def maskMove349 : CheckedMaskMove where
  level := 5
  source := 524287
  destination := 524287
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 350. -/
def maskMove350 : CheckedMaskMove where
  level := 5
  source := 900095
  destination := 376831
  witness := ⟨#[0, 2, 3, 4, 1, 5, 6], #[0, 4, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 351. -/
def maskMove351 : CheckedMaskMove where
  level := 5
  source := 901119
  destination := 393215
  witness := ⟨#[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 352. -/
def maskMove352 : CheckedMaskMove where
  level := 5
  source := 916479
  destination := 393215
  witness := ⟨#[0, 3, 1, 4, 2, 5, 6], #[0, 2, 4, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 353. -/
def maskMove353 : CheckedMaskMove where
  level := 5
  source := 917503
  destination := 524287
  witness := ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 354. -/
def maskMove354 : CheckedMaskMove where
  level := 5
  source := 1031167
  destination := 393215
  witness := ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 355. -/
def maskMove355 : CheckedMaskMove where
  level := 5
  source := 1032191
  destination := 524287
  witness := ⟨#[0, 1, 4, 2, 3, 5, 6], #[0, 1, 3, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 356. -/
def maskMove356 : CheckedMaskMove where
  level := 5
  source := 1047551
  destination := 524287
  witness := ⟨#[0, 4, 1, 2, 3, 5, 6], #[0, 2, 3, 4, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 357. -/
def maskMove357 : CheckedMaskMove where
  level := 5
  source := 1048575
  destination := 1048575
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 358. -/
def maskMove358 : CheckedMaskMove where
  level := 5
  source := 1424383
  destination := 376831
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 359. -/
def maskMove359 : CheckedMaskMove where
  level := 5
  source := 1425407
  destination := 393215
  witness := ⟨#[0, 1, 3, 4, 5, 2, 6], #[0, 1, 5, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 360. -/
def maskMove360 : CheckedMaskMove where
  level := 5
  source := 1440767
  destination := 393215
  witness := ⟨#[0, 3, 1, 4, 5, 2, 6], #[0, 2, 5, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 361. -/
def maskMove361 : CheckedMaskMove where
  level := 5
  source := 1441791
  destination := 524287
  witness := ⟨#[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 362. -/
def maskMove362 : CheckedMaskMove where
  level := 5
  source := 1555455
  destination := 393215
  witness := ⟨#[0, 3, 4, 1, 5, 2, 6], #[0, 3, 5, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 363. -/
def maskMove363 : CheckedMaskMove where
  level := 5
  source := 1556479
  destination := 524287
  witness := ⟨#[0, 1, 4, 2, 5, 3, 6], #[0, 1, 3, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 364. -/
def maskMove364 : CheckedMaskMove where
  level := 5
  source := 1571839
  destination := 524287
  witness := ⟨#[0, 4, 1, 2, 5, 3, 6], #[0, 2, 3, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 365. -/
def maskMove365 : CheckedMaskMove where
  level := 5
  source := 1572863
  destination := 1048575
  witness := ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 366. -/
def maskMove366 : CheckedMaskMove where
  level := 5
  source := 1948671
  destination := 393215
  witness := ⟨#[0, 3, 4, 5, 1, 2, 6], #[0, 4, 5, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 367. -/
def maskMove367 : CheckedMaskMove where
  level := 5
  source := 1949695
  destination := 524287
  witness := ⟨#[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 368. -/
def maskMove368 : CheckedMaskMove where
  level := 5
  source := 1965055
  destination := 524287
  witness := ⟨#[0, 4, 1, 5, 2, 3, 6], #[0, 2, 4, 5, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 369. -/
def maskMove369 : CheckedMaskMove where
  level := 5
  source := 1966079
  destination := 1048575
  witness := ⟨#[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 4, 5, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 370. -/
def maskMove370 : CheckedMaskMove where
  level := 5
  source := 2079743
  destination := 524287
  witness := ⟨#[0, 4, 5, 1, 2, 3, 6], #[0, 3, 4, 5, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 371. -/
def maskMove371 : CheckedMaskMove where
  level := 5
  source := 2080767
  destination := 1048575
  witness := ⟨#[0, 1, 5, 2, 3, 4, 6], #[0, 1, 3, 4, 5, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 372. -/
def maskMove372 : CheckedMaskMove where
  level := 5
  source := 2096127
  destination := 1048575
  witness := ⟨#[0, 5, 1, 2, 3, 4, 6], #[0, 2, 3, 4, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 373. -/
def maskMove373 : CheckedMaskMove where
  level := 5
  source := 2097151
  destination := 2097151
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 374. -/
def maskMove374 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 375. -/
def maskMove375 : CheckedMaskMove where
  level := 5
  source := 392159
  destination := 375807
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 376. -/
def maskMove376 : CheckedMaskMove where
  level := 5
  source := 393183
  destination := 376831
  witness := ⟨#[2, 0, 1, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 377. -/
def maskMove377 : CheckedMaskMove where
  level := 5
  source := 523231
  destination := 376831
  witness := ⟨#[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 378. -/
def maskMove378 : CheckedMaskMove where
  level := 5
  source := 524255
  destination := 393215
  witness := ⟨#[3, 0, 1, 2, 4, 5, 6], #[1, 2, 3, 0, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 379. -/
def maskMove379 : CheckedMaskMove where
  level := 5
  source := 916447
  destination := 376831
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 380. -/
def maskMove380 : CheckedMaskMove where
  level := 5
  source := 917471
  destination := 393215
  witness := ⟨#[3, 0, 1, 4, 2, 5, 6], #[1, 2, 4, 0, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 381. -/
def maskMove381 : CheckedMaskMove where
  level := 5
  source := 1047519
  destination := 393215
  witness := ⟨#[3, 4, 0, 1, 2, 5, 6], #[2, 3, 4, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 382. -/
def maskMove382 : CheckedMaskMove where
  level := 5
  source := 1048543
  destination := 524287
  witness := ⟨#[4, 0, 1, 2, 3, 5, 6], #[1, 2, 3, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 383. -/
def maskMove383 : CheckedMaskMove where
  level := 5
  source := 1440735
  destination := 376831
  witness := ⟨#[2, 3, 0, 4, 5, 1, 6], #[2, 5, 0, 1, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 384. -/
def maskMove384 : CheckedMaskMove where
  level := 5
  source := 1441759
  destination := 393215
  witness := ⟨#[3, 0, 1, 4, 5, 2, 6], #[1, 2, 5, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 385. -/
def maskMove385 : CheckedMaskMove where
  level := 5
  source := 1571807
  destination := 393215
  witness := ⟨#[3, 4, 0, 1, 5, 2, 6], #[2, 3, 5, 0, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 386. -/
def maskMove386 : CheckedMaskMove where
  level := 5
  source := 1572831
  destination := 524287
  witness := ⟨#[4, 0, 1, 2, 5, 3, 6], #[1, 2, 3, 5, 0, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 387. -/
def maskMove387 : CheckedMaskMove where
  level := 5
  source := 1965023
  destination := 393215
  witness := ⟨#[3, 4, 0, 5, 1, 2, 6], #[2, 4, 5, 0, 1, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 388. -/
def maskMove388 : CheckedMaskMove where
  level := 5
  source := 1966047
  destination := 524287
  witness := ⟨#[4, 0, 1, 5, 2, 3, 6], #[1, 2, 4, 5, 0, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 389. -/
def maskMove389 : CheckedMaskMove where
  level := 5
  source := 2096095
  destination := 524287
  witness := ⟨#[4, 5, 0, 1, 2, 3, 6], #[2, 3, 4, 5, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 390. -/
def maskMove390 : CheckedMaskMove where
  level := 5
  source := 2097119
  destination := 1048575
  witness := ⟨#[5, 0, 1, 2, 3, 4, 6], #[1, 2, 3, 4, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 391. -/
def maskMove391 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 392. -/
def maskMove392 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 393. -/
def maskMove393 : CheckedMaskMove where
  level := 5
  source := 376799
  destination := 375807
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 394. -/
def maskMove394 : CheckedMaskMove where
  level := 5
  source := 507871
  destination := 376831
  witness := ⟨#[2, 0, 3, 1, 4, 5, 6], #[1, 3, 0, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 395. -/
def maskMove395 : CheckedMaskMove where
  level := 5
  source := 901087
  destination := 376831
  witness := ⟨#[2, 0, 3, 4, 1, 5, 6], #[1, 4, 0, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 396. -/
def maskMove396 : CheckedMaskMove where
  level := 5
  source := 1032159
  destination := 393215
  witness := ⟨#[3, 0, 4, 1, 2, 5, 6], #[1, 3, 4, 0, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 397. -/
def maskMove397 : CheckedMaskMove where
  level := 5
  source := 1425375
  destination := 376831
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 398. -/
def maskMove398 : CheckedMaskMove where
  level := 5
  source := 1556447
  destination := 393215
  witness := ⟨#[3, 0, 4, 1, 5, 2, 6], #[1, 3, 5, 0, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 399. -/
def maskMove399 : CheckedMaskMove where
  level := 5
  source := 1949663
  destination := 393215
  witness := ⟨#[3, 0, 4, 5, 1, 2, 6], #[1, 4, 5, 0, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 400. -/
def maskMove400 : CheckedMaskMove where
  level := 5
  source := 2080735
  destination := 524287
  witness := ⟨#[4, 0, 5, 1, 2, 3, 6], #[1, 3, 4, 5, 0, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 401. -/
def maskMove401 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[0, 1, 2, 5, 4, 3], #[0, 1, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 402. -/
def maskMove402 : CheckedMaskMove where
  level := 5
  source := 506847
  destination := 375807
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 403. -/
def maskMove403 : CheckedMaskMove where
  level := 5
  source := 1031135
  destination := 376831
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 404. -/
def maskMove404 : CheckedMaskMove where
  level := 5
  source := 1555423
  destination := 376831
  witness := ⟨#[2, 3, 4, 0, 5, 1, 6], #[3, 5, 0, 1, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 405. -/
def maskMove405 : CheckedMaskMove where
  level := 5
  source := 2079711
  destination := 393215
  witness := ⟨#[3, 4, 5, 0, 1, 2, 6], #[3, 4, 5, 0, 1, 2, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 406. -/
def maskMove406 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[3, 2, 1, 0, 4, 5], #[3, 2, 1, 0, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 407. -/
def maskMove407 : CheckedMaskMove where
  level := 5
  source := 523263
  destination := 393215
  witness := ⟨#[2, 3, 1, 0, 4, 5, 6], #[3, 2, 0, 1, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 408. -/
def maskMove408 : CheckedMaskMove where
  level := 5
  source := 1047551
  destination := 524287
  witness := ⟨#[2, 4, 1, 0, 3, 5, 6], #[3, 2, 0, 4, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 409. -/
def maskMove409 : CheckedMaskMove where
  level := 5
  source := 1571839
  destination := 524287
  witness := ⟨#[2, 4, 1, 0, 5, 3, 6], #[3, 2, 0, 5, 1, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 410. -/
def maskMove410 : CheckedMaskMove where
  level := 5
  source := 2096127
  destination := 1048575
  witness := ⟨#[2, 5, 1, 0, 3, 4, 6], #[3, 2, 0, 4, 5, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 411. -/
def maskMove411 : CheckedMaskMove where
  level := 4
  source := 32767
  destination := 32767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 412. -/
def maskMove412 : CheckedMaskMove where
  level := 5
  source := 900063
  destination := 375807
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 413. -/
def maskMove413 : CheckedMaskMove where
  level := 5
  source := 916447
  destination := 376831
  witness := ⟨#[3, 4, 0, 2, 1, 5, 6], #[2, 4, 3, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 414. -/
def maskMove414 : CheckedMaskMove where
  level := 5
  source := 1031135
  destination := 376831
  witness := ⟨#[3, 4, 2, 0, 1, 5, 6], #[3, 4, 2, 0, 1, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 415. -/
def maskMove415 : CheckedMaskMove where
  level := 5
  source := 1048543
  destination := 524287
  witness := ⟨#[4, 2, 1, 0, 3, 5, 6], #[3, 2, 1, 4, 0, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 416. -/
def maskMove416 : CheckedMaskMove where
  level := 5
  source := 1948639
  destination := 376831
  witness := ⟨#[2, 3, 4, 5, 0, 1, 6], #[4, 5, 0, 1, 2, 3, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 417. -/
def maskMove417 : CheckedMaskMove where
  level := 5
  source := 1965023
  destination := 393215
  witness := ⟨#[4, 5, 0, 3, 1, 2, 6], #[2, 4, 5, 3, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 418. -/
def maskMove418 : CheckedMaskMove where
  level := 5
  source := 2079711
  destination := 393215
  witness := ⟨#[4, 5, 3, 0, 1, 2, 6], #[3, 4, 5, 2, 0, 1, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

/-- The checked mask and mark relabeling witness at position 419. -/
def maskMove419 : CheckedMaskMove where
  level := 5
  source := 2097119
  destination := 1048575
  witness := ⟨#[5, 2, 1, 0, 3, 4, 6], #[3, 2, 1, 4, 5, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

end EN.Certificate.ReplayDegreeMaskMoves.Rows18048
