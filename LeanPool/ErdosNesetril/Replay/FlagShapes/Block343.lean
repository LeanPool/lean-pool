/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block343.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Check the shape of rooted flags used in the gluing enumeration for block 343. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block343.ByShape


open EN.Certificate.ReplayGluingRows.Block343

/-- The checked distinguished edge placements for flag position 0. -/
def mark0 : CheckedGluingMark root block.flags[(blockIndex 0).val] where
  cachedShape := (0, 220, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 1. -/
def mark1 : CheckedGluingMark root block.flags[(blockIndex 1).val] where
  cachedShape := (0, 220, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 2. -/
def mark2 : CheckedGluingMark root block.flags[(blockIndex 2).val] where
  cachedShape := (0, 220, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 5. -/
def mark5 : CheckedGluingMark root block.flags[(blockIndex 5).val] where
  cachedShape := (1, 700, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 6. -/
def mark6 : CheckedGluingMark root block.flags[(blockIndex 6).val] where
  cachedShape := (1, 700, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 7. -/
def mark7 : CheckedGluingMark root block.flags[(blockIndex 7).val] where
  cachedShape := (1, 700, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 8. -/
def mark8 : CheckedGluingMark root block.flags[(blockIndex 8).val] where
  cachedShape := (1, 700, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 9. -/
def mark9 : CheckedGluingMark root block.flags[(blockIndex 9).val] where
  cachedShape := (1, 700, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 10. -/
def mark10 : CheckedGluingMark root block.flags[(blockIndex 10).val] where
  cachedShape := (1, 700, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 11. -/
def mark11 : CheckedGluingMark root block.flags[(blockIndex 11).val] where
  cachedShape := (1, 700, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 12. -/
def mark12 : CheckedGluingMark root block.flags[(blockIndex 12).val] where
  cachedShape := (1, 700, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 13. -/
def mark13 : CheckedGluingMark root block.flags[(blockIndex 13).val] where
  cachedShape := (1, 700, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 14. -/
def mark14 : CheckedGluingMark root block.flags[(blockIndex 14).val] where
  cachedShape := (1, 700, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 15. -/
def mark15 : CheckedGluingMark root block.flags[(blockIndex 15).val] where
  cachedShape := (1, 700, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 16. -/
def mark16 : CheckedGluingMark root block.flags[(blockIndex 16).val] where
  cachedShape := (1, 940, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 17. -/
def mark17 : CheckedGluingMark root block.flags[(blockIndex 17).val] where
  cachedShape := (1, 940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 18. -/
def mark18 : CheckedGluingMark root block.flags[(blockIndex 18).val] where
  cachedShape := (1, 940, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 19. -/
def mark19 : CheckedGluingMark root block.flags[(blockIndex 19).val] where
  cachedShape := (1, 940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 20. -/
def mark20 : CheckedGluingMark root block.flags[(blockIndex 20).val] where
  cachedShape := (1, 940, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 21. -/
def mark21 : CheckedGluingMark root block.flags[(blockIndex 21).val] where
  cachedShape := (1, 940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 22. -/
def mark22 : CheckedGluingMark root block.flags[(blockIndex 22).val] where
  cachedShape := (1, 940, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 23. -/
def mark23 : CheckedGluingMark root block.flags[(blockIndex 23).val] where
  cachedShape := (1, 940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 24. -/
def mark24 : CheckedGluingMark root block.flags[(blockIndex 24).val] where
  cachedShape := (1, 940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 25. -/
def mark25 : CheckedGluingMark root block.flags[(blockIndex 25).val] where
  cachedShape := (1, 940, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 26. -/
def mark26 : CheckedGluingMark root block.flags[(blockIndex 26).val] where
  cachedShape := (1, 940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 27. -/
def mark27 : CheckedGluingMark root block.flags[(blockIndex 27).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 28. -/
def mark28 : CheckedGluingMark root block.flags[(blockIndex 28).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 29. -/
def mark29 : CheckedGluingMark root block.flags[(blockIndex 29).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 30. -/
def mark30 : CheckedGluingMark root block.flags[(blockIndex 30).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 31. -/
def mark31 : CheckedGluingMark root block.flags[(blockIndex 31).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 32. -/
def mark32 : CheckedGluingMark root block.flags[(blockIndex 32).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 33. -/
def mark33 : CheckedGluingMark root block.flags[(blockIndex 33).val] where
  cachedShape := (1, 956, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 34. -/
def mark34 : CheckedGluingMark root block.flags[(blockIndex 34).val] where
  cachedShape := (1, 2732, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 35. -/
def mark35 : CheckedGluingMark root block.flags[(blockIndex 35).val] where
  cachedShape := (1, 2732, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 36. -/
def mark36 : CheckedGluingMark root block.flags[(blockIndex 36).val] where
  cachedShape := (1, 2732, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 37. -/
def mark37 : CheckedGluingMark root block.flags[(blockIndex 37).val] where
  cachedShape := (1, 2732, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 38. -/
def mark38 : CheckedGluingMark root block.flags[(blockIndex 38).val] where
  cachedShape := (1, 2732, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 39. -/
def mark39 : CheckedGluingMark root block.flags[(blockIndex 39).val] where
  cachedShape := (1, 2732, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 40. -/
def mark40 : CheckedGluingMark root block.flags[(blockIndex 40).val] where
  cachedShape := (1, 2732, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 41. -/
def mark41 : CheckedGluingMark root block.flags[(blockIndex 41).val] where
  cachedShape := (1, 2732, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 42. -/
def mark42 : CheckedGluingMark root block.flags[(blockIndex 42).val] where
  cachedShape := (1, 2732, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 43. -/
def mark43 : CheckedGluingMark root block.flags[(blockIndex 43).val] where
  cachedShape := (1, 2732, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 44. -/
def mark44 : CheckedGluingMark root block.flags[(blockIndex 44).val] where
  cachedShape := (1, 2732, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 45. -/
def mark45 : CheckedGluingMark root block.flags[(blockIndex 45).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 46. -/
def mark46 : CheckedGluingMark root block.flags[(blockIndex 46).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 47. -/
def mark47 : CheckedGluingMark root block.flags[(blockIndex 47).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 48. -/
def mark48 : CheckedGluingMark root block.flags[(blockIndex 48).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 49. -/
def mark49 : CheckedGluingMark root block.flags[(blockIndex 49).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 50. -/
def mark50 : CheckedGluingMark root block.flags[(blockIndex 50).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 51. -/
def mark51 : CheckedGluingMark root block.flags[(blockIndex 51).val] where
  cachedShape := (1, 2748, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 52. -/
def mark52 : CheckedGluingMark root block.flags[(blockIndex 52).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 53. -/
def mark53 : CheckedGluingMark root block.flags[(blockIndex 53).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 54. -/
def mark54 : CheckedGluingMark root block.flags[(blockIndex 54).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 55. -/
def mark55 : CheckedGluingMark root block.flags[(blockIndex 55).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 56. -/
def mark56 : CheckedGluingMark root block.flags[(blockIndex 56).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 57. -/
def mark57 : CheckedGluingMark root block.flags[(blockIndex 57).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 58. -/
def mark58 : CheckedGluingMark root block.flags[(blockIndex 58).val] where
  cachedShape := (1, 2988, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 59. -/
def mark59 : CheckedGluingMark root block.flags[(blockIndex 59).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 60. -/
def mark60 : CheckedGluingMark root block.flags[(blockIndex 60).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 61. -/
def mark61 : CheckedGluingMark root block.flags[(blockIndex 61).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 62. -/
def mark62 : CheckedGluingMark root block.flags[(blockIndex 62).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 63. -/
def mark63 : CheckedGluingMark root block.flags[(blockIndex 63).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 64. -/
def mark64 : CheckedGluingMark root block.flags[(blockIndex 64).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 65. -/
def mark65 : CheckedGluingMark root block.flags[(blockIndex 65).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 66. -/
def mark66 : CheckedGluingMark root block.flags[(blockIndex 66).val] where
  cachedShape := (1, 3004, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 67. -/
def mark67 : CheckedGluingMark root block.flags[(blockIndex 67).val] where
  cachedShape := (1, 8876, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 68. -/
def mark68 : CheckedGluingMark root block.flags[(blockIndex 68).val] where
  cachedShape := (1, 8876, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 69. -/
def mark69 : CheckedGluingMark root block.flags[(blockIndex 69).val] where
  cachedShape := (1, 8876, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 70. -/
def mark70 : CheckedGluingMark root block.flags[(blockIndex 70).val] where
  cachedShape := (1, 8876, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 71. -/
def mark71 : CheckedGluingMark root block.flags[(blockIndex 71).val] where
  cachedShape := (1, 8876, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 72. -/
def mark72 : CheckedGluingMark root block.flags[(blockIndex 72).val] where
  cachedShape := (1, 8876, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 73. -/
def mark73 : CheckedGluingMark root block.flags[(blockIndex 73).val] where
  cachedShape := (1, 8876, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 74. -/
def mark74 : CheckedGluingMark root block.flags[(blockIndex 74).val] where
  cachedShape := (1, 8876, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 75. -/
def mark75 : CheckedGluingMark root block.flags[(blockIndex 75).val] where
  cachedShape := (1, 8876, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 76. -/
def mark76 : CheckedGluingMark root block.flags[(blockIndex 76).val] where
  cachedShape := (1, 8876, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 77. -/
def mark77 : CheckedGluingMark root block.flags[(blockIndex 77).val] where
  cachedShape := (1, 8876, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 78. -/
def mark78 : CheckedGluingMark root block.flags[(blockIndex 78).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 79. -/
def mark79 : CheckedGluingMark root block.flags[(blockIndex 79).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 80. -/
def mark80 : CheckedGluingMark root block.flags[(blockIndex 80).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 81. -/
def mark81 : CheckedGluingMark root block.flags[(blockIndex 81).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 82. -/
def mark82 : CheckedGluingMark root block.flags[(blockIndex 82).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 83. -/
def mark83 : CheckedGluingMark root block.flags[(blockIndex 83).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 84. -/
def mark84 : CheckedGluingMark root block.flags[(blockIndex 84).val] where
  cachedShape := (1, 8892, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 85. -/
def mark85 : CheckedGluingMark root block.flags[(blockIndex 85).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 86. -/
def mark86 : CheckedGluingMark root block.flags[(blockIndex 86).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 87. -/
def mark87 : CheckedGluingMark root block.flags[(blockIndex 87).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 88. -/
def mark88 : CheckedGluingMark root block.flags[(blockIndex 88).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 89. -/
def mark89 : CheckedGluingMark root block.flags[(blockIndex 89).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 90. -/
def mark90 : CheckedGluingMark root block.flags[(blockIndex 90).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 91. -/
def mark91 : CheckedGluingMark root block.flags[(blockIndex 91).val] where
  cachedShape := (1, 9132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 92. -/
def mark92 : CheckedGluingMark root block.flags[(blockIndex 92).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 93. -/
def mark93 : CheckedGluingMark root block.flags[(blockIndex 93).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 94. -/
def mark94 : CheckedGluingMark root block.flags[(blockIndex 94).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 95. -/
def mark95 : CheckedGluingMark root block.flags[(blockIndex 95).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 96. -/
def mark96 : CheckedGluingMark root block.flags[(blockIndex 96).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 97. -/
def mark97 : CheckedGluingMark root block.flags[(blockIndex 97).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 98. -/
def mark98 : CheckedGluingMark root block.flags[(blockIndex 98).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 99. -/
def mark99 : CheckedGluingMark root block.flags[(blockIndex 99).val] where
  cachedShape := (1, 9148, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 100. -/
def mark100 : CheckedGluingMark root block.flags[(blockIndex 100).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 101. -/
def mark101 : CheckedGluingMark root block.flags[(blockIndex 101).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 102. -/
def mark102 : CheckedGluingMark root block.flags[(blockIndex 102).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 103. -/
def mark103 : CheckedGluingMark root block.flags[(blockIndex 103).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 104. -/
def mark104 : CheckedGluingMark root block.flags[(blockIndex 104).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 105. -/
def mark105 : CheckedGluingMark root block.flags[(blockIndex 105).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 106. -/
def mark106 : CheckedGluingMark root block.flags[(blockIndex 106).val] where
  cachedShape := (1, 10924, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 107. -/
def mark107 : CheckedGluingMark root block.flags[(blockIndex 107).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 108. -/
def mark108 : CheckedGluingMark root block.flags[(blockIndex 108).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 109. -/
def mark109 : CheckedGluingMark root block.flags[(blockIndex 109).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 110. -/
def mark110 : CheckedGluingMark root block.flags[(blockIndex 110).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 111. -/
def mark111 : CheckedGluingMark root block.flags[(blockIndex 111).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 112. -/
def mark112 : CheckedGluingMark root block.flags[(blockIndex 112).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 113. -/
def mark113 : CheckedGluingMark root block.flags[(blockIndex 113).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 114. -/
def mark114 : CheckedGluingMark root block.flags[(blockIndex 114).val] where
  cachedShape := (1, 10940, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 115. -/
def mark115 : CheckedGluingMark root block.flags[(blockIndex 115).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 116. -/
def mark116 : CheckedGluingMark root block.flags[(blockIndex 116).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 117. -/
def mark117 : CheckedGluingMark root block.flags[(blockIndex 117).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 118. -/
def mark118 : CheckedGluingMark root block.flags[(blockIndex 118).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 119. -/
def mark119 : CheckedGluingMark root block.flags[(blockIndex 119).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 120. -/
def mark120 : CheckedGluingMark root block.flags[(blockIndex 120).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 121. -/
def mark121 : CheckedGluingMark root block.flags[(blockIndex 121).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 122. -/
def mark122 : CheckedGluingMark root block.flags[(blockIndex 122).val] where
  cachedShape := (1, 11180, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 123. -/
def mark123 : CheckedGluingMark root block.flags[(blockIndex 123).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 124. -/
def mark124 : CheckedGluingMark root block.flags[(blockIndex 124).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 125. -/
def mark125 : CheckedGluingMark root block.flags[(blockIndex 125).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 126. -/
def mark126 : CheckedGluingMark root block.flags[(blockIndex 126).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 127. -/
def mark127 : CheckedGluingMark root block.flags[(blockIndex 127).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 128. -/
def mark128 : CheckedGluingMark root block.flags[(blockIndex 128).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 129. -/
def mark129 : CheckedGluingMark root block.flags[(blockIndex 129).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 130. -/
def mark130 : CheckedGluingMark root block.flags[(blockIndex 130).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 131. -/
def mark131 : CheckedGluingMark root block.flags[(blockIndex 131).val] where
  cachedShape := (1, 11196, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 132. -/
def mark132 : CheckedGluingMark root block.flags[(blockIndex 132).val] where
  cachedShape := (1, 17068, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 133. -/
def mark133 : CheckedGluingMark root block.flags[(blockIndex 133).val] where
  cachedShape := (1, 17068, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 135. -/
def mark135 : CheckedGluingMark root block.flags[(blockIndex 135).val] where
  cachedShape := (1, 17068, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 136. -/
def mark136 : CheckedGluingMark root block.flags[(blockIndex 136).val] where
  cachedShape := (1, 17068, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 137. -/
def mark137 : CheckedGluingMark root block.flags[(blockIndex 137).val] where
  cachedShape := (1, 17068, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 138. -/
def mark138 : CheckedGluingMark root block.flags[(blockIndex 138).val] where
  cachedShape := (1, 17068, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 139. -/
def mark139 : CheckedGluingMark root block.flags[(blockIndex 139).val] where
  cachedShape := (1, 17068, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 140. -/
def mark140 : CheckedGluingMark root block.flags[(blockIndex 140).val] where
  cachedShape := (1, 17068, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 141. -/
def mark141 : CheckedGluingMark root block.flags[(blockIndex 141).val] where
  cachedShape := (1, 17068, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 142. -/
def mark142 : CheckedGluingMark root block.flags[(blockIndex 142).val] where
  cachedShape := (1, 17068, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 143. -/
def mark143 : CheckedGluingMark root block.flags[(blockIndex 143).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 144. -/
def mark144 : CheckedGluingMark root block.flags[(blockIndex 144).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 145. -/
def mark145 : CheckedGluingMark root block.flags[(blockIndex 145).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 146. -/
def mark146 : CheckedGluingMark root block.flags[(blockIndex 146).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 147. -/
def mark147 : CheckedGluingMark root block.flags[(blockIndex 147).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 148. -/
def mark148 : CheckedGluingMark root block.flags[(blockIndex 148).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 149. -/
def mark149 : CheckedGluingMark root block.flags[(blockIndex 149).val] where
  cachedShape := (1, 17084, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 150. -/
def mark150 : CheckedGluingMark root block.flags[(blockIndex 150).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 151. -/
def mark151 : CheckedGluingMark root block.flags[(blockIndex 151).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 152. -/
def mark152 : CheckedGluingMark root block.flags[(blockIndex 152).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 153. -/
def mark153 : CheckedGluingMark root block.flags[(blockIndex 153).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 154. -/
def mark154 : CheckedGluingMark root block.flags[(blockIndex 154).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 155. -/
def mark155 : CheckedGluingMark root block.flags[(blockIndex 155).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 156. -/
def mark156 : CheckedGluingMark root block.flags[(blockIndex 156).val] where
  cachedShape := (1, 17324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 157. -/
def mark157 : CheckedGluingMark root block.flags[(blockIndex 157).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 158. -/
def mark158 : CheckedGluingMark root block.flags[(blockIndex 158).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 159. -/
def mark159 : CheckedGluingMark root block.flags[(blockIndex 159).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 160. -/
def mark160 : CheckedGluingMark root block.flags[(blockIndex 160).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 161. -/
def mark161 : CheckedGluingMark root block.flags[(blockIndex 161).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 162. -/
def mark162 : CheckedGluingMark root block.flags[(blockIndex 162).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 163. -/
def mark163 : CheckedGluingMark root block.flags[(blockIndex 163).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 164. -/
def mark164 : CheckedGluingMark root block.flags[(blockIndex 164).val] where
  cachedShape := (1, 17340, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 165. -/
def mark165 : CheckedGluingMark root block.flags[(blockIndex 165).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 166. -/
def mark166 : CheckedGluingMark root block.flags[(blockIndex 166).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 167. -/
def mark167 : CheckedGluingMark root block.flags[(blockIndex 167).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 168. -/
def mark168 : CheckedGluingMark root block.flags[(blockIndex 168).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 169. -/
def mark169 : CheckedGluingMark root block.flags[(blockIndex 169).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 170. -/
def mark170 : CheckedGluingMark root block.flags[(blockIndex 170).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 171. -/
def mark171 : CheckedGluingMark root block.flags[(blockIndex 171).val] where
  cachedShape := (1, 19116, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 172. -/
def mark172 : CheckedGluingMark root block.flags[(blockIndex 172).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 173. -/
def mark173 : CheckedGluingMark root block.flags[(blockIndex 173).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 174. -/
def mark174 : CheckedGluingMark root block.flags[(blockIndex 174).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 175. -/
def mark175 : CheckedGluingMark root block.flags[(blockIndex 175).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 176. -/
def mark176 : CheckedGluingMark root block.flags[(blockIndex 176).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 177. -/
def mark177 : CheckedGluingMark root block.flags[(blockIndex 177).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 178. -/
def mark178 : CheckedGluingMark root block.flags[(blockIndex 178).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 179. -/
def mark179 : CheckedGluingMark root block.flags[(blockIndex 179).val] where
  cachedShape := (1, 19132, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 180. -/
def mark180 : CheckedGluingMark root block.flags[(blockIndex 180).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 181. -/
def mark181 : CheckedGluingMark root block.flags[(blockIndex 181).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 182. -/
def mark182 : CheckedGluingMark root block.flags[(blockIndex 182).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 183. -/
def mark183 : CheckedGluingMark root block.flags[(blockIndex 183).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 184. -/
def mark184 : CheckedGluingMark root block.flags[(blockIndex 184).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 185. -/
def mark185 : CheckedGluingMark root block.flags[(blockIndex 185).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 186. -/
def mark186 : CheckedGluingMark root block.flags[(blockIndex 186).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 187. -/
def mark187 : CheckedGluingMark root block.flags[(blockIndex 187).val] where
  cachedShape := (1, 19372, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 188. -/
def mark188 : CheckedGluingMark root block.flags[(blockIndex 188).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 189. -/
def mark189 : CheckedGluingMark root block.flags[(blockIndex 189).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 190. -/
def mark190 : CheckedGluingMark root block.flags[(blockIndex 190).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 191. -/
def mark191 : CheckedGluingMark root block.flags[(blockIndex 191).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 192. -/
def mark192 : CheckedGluingMark root block.flags[(blockIndex 192).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 193. -/
def mark193 : CheckedGluingMark root block.flags[(blockIndex 193).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 194. -/
def mark194 : CheckedGluingMark root block.flags[(blockIndex 194).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 195. -/
def mark195 : CheckedGluingMark root block.flags[(blockIndex 195).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 196. -/
def mark196 : CheckedGluingMark root block.flags[(blockIndex 196).val] where
  cachedShape := (1, 19388, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 197. -/
def mark197 : CheckedGluingMark root block.flags[(blockIndex 197).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 198. -/
def mark198 : CheckedGluingMark root block.flags[(blockIndex 198).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 199. -/
def mark199 : CheckedGluingMark root block.flags[(blockIndex 199).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 200. -/
def mark200 : CheckedGluingMark root block.flags[(blockIndex 200).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 201. -/
def mark201 : CheckedGluingMark root block.flags[(blockIndex 201).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 202. -/
def mark202 : CheckedGluingMark root block.flags[(blockIndex 202).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 203. -/
def mark203 : CheckedGluingMark root block.flags[(blockIndex 203).val] where
  cachedShape := (1, 25260, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 204. -/
def mark204 : CheckedGluingMark root block.flags[(blockIndex 204).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 205. -/
def mark205 : CheckedGluingMark root block.flags[(blockIndex 205).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 206. -/
def mark206 : CheckedGluingMark root block.flags[(blockIndex 206).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 207. -/
def mark207 : CheckedGluingMark root block.flags[(blockIndex 207).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 208. -/
def mark208 : CheckedGluingMark root block.flags[(blockIndex 208).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 209. -/
def mark209 : CheckedGluingMark root block.flags[(blockIndex 209).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 210. -/
def mark210 : CheckedGluingMark root block.flags[(blockIndex 210).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 211. -/
def mark211 : CheckedGluingMark root block.flags[(blockIndex 211).val] where
  cachedShape := (1, 25276, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 212. -/
def mark212 : CheckedGluingMark root block.flags[(blockIndex 212).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 213. -/
def mark213 : CheckedGluingMark root block.flags[(blockIndex 213).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 214. -/
def mark214 : CheckedGluingMark root block.flags[(blockIndex 214).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 215. -/
def mark215 : CheckedGluingMark root block.flags[(blockIndex 215).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 216. -/
def mark216 : CheckedGluingMark root block.flags[(blockIndex 216).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 217. -/
def mark217 : CheckedGluingMark root block.flags[(blockIndex 217).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 218. -/
def mark218 : CheckedGluingMark root block.flags[(blockIndex 218).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 219. -/
def mark219 : CheckedGluingMark root block.flags[(blockIndex 219).val] where
  cachedShape := (1, 25516, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 220. -/
def mark220 : CheckedGluingMark root block.flags[(blockIndex 220).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 221. -/
def mark221 : CheckedGluingMark root block.flags[(blockIndex 221).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 222. -/
def mark222 : CheckedGluingMark root block.flags[(blockIndex 222).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 223. -/
def mark223 : CheckedGluingMark root block.flags[(blockIndex 223).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 224. -/
def mark224 : CheckedGluingMark root block.flags[(blockIndex 224).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 225. -/
def mark225 : CheckedGluingMark root block.flags[(blockIndex 225).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 226. -/
def mark226 : CheckedGluingMark root block.flags[(blockIndex 226).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 227. -/
def mark227 : CheckedGluingMark root block.flags[(blockIndex 227).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 228. -/
def mark228 : CheckedGluingMark root block.flags[(blockIndex 228).val] where
  cachedShape := (1, 25532, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 229. -/
def mark229 : CheckedGluingMark root block.flags[(blockIndex 229).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 230. -/
def mark230 : CheckedGluingMark root block.flags[(blockIndex 230).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 231. -/
def mark231 : CheckedGluingMark root block.flags[(blockIndex 231).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 232. -/
def mark232 : CheckedGluingMark root block.flags[(blockIndex 232).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 233. -/
def mark233 : CheckedGluingMark root block.flags[(blockIndex 233).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 234. -/
def mark234 : CheckedGluingMark root block.flags[(blockIndex 234).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 235. -/
def mark235 : CheckedGluingMark root block.flags[(blockIndex 235).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 236. -/
def mark236 : CheckedGluingMark root block.flags[(blockIndex 236).val] where
  cachedShape := (1, 27308, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 237. -/
def mark237 : CheckedGluingMark root block.flags[(blockIndex 237).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 238. -/
def mark238 : CheckedGluingMark root block.flags[(blockIndex 238).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 239. -/
def mark239 : CheckedGluingMark root block.flags[(blockIndex 239).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 240. -/
def mark240 : CheckedGluingMark root block.flags[(blockIndex 240).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 241. -/
def mark241 : CheckedGluingMark root block.flags[(blockIndex 241).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 242. -/
def mark242 : CheckedGluingMark root block.flags[(blockIndex 242).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 243. -/
def mark243 : CheckedGluingMark root block.flags[(blockIndex 243).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 244. -/
def mark244 : CheckedGluingMark root block.flags[(blockIndex 244).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 245. -/
def mark245 : CheckedGluingMark root block.flags[(blockIndex 245).val] where
  cachedShape := (1, 27324, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 246. -/
def mark246 : CheckedGluingMark root block.flags[(blockIndex 246).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 247. -/
def mark247 : CheckedGluingMark root block.flags[(blockIndex 247).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 248. -/
def mark248 : CheckedGluingMark root block.flags[(blockIndex 248).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 249. -/
def mark249 : CheckedGluingMark root block.flags[(blockIndex 249).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 250. -/
def mark250 : CheckedGluingMark root block.flags[(blockIndex 250).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 251. -/
def mark251 : CheckedGluingMark root block.flags[(blockIndex 251).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 252. -/
def mark252 : CheckedGluingMark root block.flags[(blockIndex 252).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 253. -/
def mark253 : CheckedGluingMark root block.flags[(blockIndex 253).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 254. -/
def mark254 : CheckedGluingMark root block.flags[(blockIndex 254).val] where
  cachedShape := (1, 27564, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 255. -/
def mark255 : CheckedGluingMark root block.flags[(blockIndex 255).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 256. -/
def mark256 : CheckedGluingMark root block.flags[(blockIndex 256).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 257. -/
def mark257 : CheckedGluingMark root block.flags[(blockIndex 257).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 258. -/
def mark258 : CheckedGluingMark root block.flags[(blockIndex 258).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 259. -/
def mark259 : CheckedGluingMark root block.flags[(blockIndex 259).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 260. -/
def mark260 : CheckedGluingMark root block.flags[(blockIndex 260).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 261. -/
def mark261 : CheckedGluingMark root block.flags[(blockIndex 261).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 262. -/
def mark262 : CheckedGluingMark root block.flags[(blockIndex 262).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 263. -/
def mark263 : CheckedGluingMark root block.flags[(blockIndex 263).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 264. -/
def mark264 : CheckedGluingMark root block.flags[(blockIndex 264).val] where
  cachedShape := (1, 27580, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 0. -/
def template0 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 0).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [940], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [956], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2732], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2748], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2988], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3004], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8892], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9148], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10924], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10940], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11180], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11196], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19116], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19132], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19372], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19388], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27324], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27580], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [940], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [956], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[1, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2732], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2748], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2988], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3004], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[1, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8876], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8892], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 36. -/
def template36 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9132], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 37. -/
def template37 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9148], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 38. -/
def template38 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10924], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 39. -/
def template39 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10940], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 40. -/
def template40 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11180], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 41. -/
def template41 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11196], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 42. -/
def template42 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [220], #[1, 0, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 43. -/
def template43 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17068], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 44. -/
def template44 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17084], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 45. -/
def template45 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17324], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 46. -/
def template46 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17340], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 47. -/
def template47 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19116], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 48. -/
def template48 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19132], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 49. -/
def template49 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19372], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 50. -/
def template50 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [19388], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 51. -/
def template51 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [25260], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 52. -/
def template52 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [25276], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 53. -/
def template53 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [25516], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 54. -/
def template54 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [25532], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 55. -/
def template55 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27308], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 56. -/
def template56 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27324], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 57. -/
def template57 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27564], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 58. -/
def template58 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27580], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 59. -/
def template59 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [2428, 1051004], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 60. -/
def template60 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 61. -/
def template61 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 62. -/
def template62 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [3420, 1051996], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 63. -/
def template63 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [3452, 1052028], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 64. -/
def template64 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 65. -/
def template65 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18780, 1067356], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 66. -/
def template66 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18812, 1067388], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 67. -/
def template67 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [19804, 1068380], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 68. -/
def template68 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [19836, 1068412], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 69. -/
def template69 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [133468, 1182044], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 70. -/
def template70 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 71. -/
def template71 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [133500, 1182076], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 72. -/
def template72 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [134492, 1183068], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 73. -/
def template73 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [134524, 1183100], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 74. -/
def template74 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149852, 1198428], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 75. -/
def template75 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149884, 1198460], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 76. -/
def template76 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [150876, 1199452], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 77. -/
def template77 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [150908, 1199484], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 78. -/
def template78 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [700], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 79. -/
def template79 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [526684, 1575260], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 80. -/
def template80 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [526716, 1575292], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 81. -/
def template81 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [527708, 1576284], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 82. -/
def template82 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [527740, 1576316], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 83. -/
def template83 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [543068, 1591644], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 84. -/
def template84 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [543100, 1591676], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 85. -/
def template85 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [544092, 1592668], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 86. -/
def template86 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [544124, 1592700], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 87. -/
def template87 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [657756, 1706332], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 88. -/
def template88 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [657788, 1706364], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 89. -/
def template89 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [658780, 1707356], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 90. -/
def template90 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [658812, 1707388], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 91. -/
def template91 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [674140, 1722716], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 92. -/
def template92 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [674172, 1722748], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 93. -/
def template93 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [675164, 1723740], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 94. -/
def template94 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [675196, 1723772], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 95. -/
def template95 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [3964, 1052540], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 96. -/
def template96 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [19324, 1067900], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 97. -/
def template97 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [20316, 1068892], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 98. -/
def template98 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [20348, 1068924], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 99. -/
def template99 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [134012, 1182588], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 100. -/
def template100 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [135004, 1183580], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 101. -/
def template101 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [135036, 1183612], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 102. -/
def template102 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [150364, 1198940], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 103. -/
def template103 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [150396, 1198972], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 104. -/
def template104 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [151388, 1199964], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 105. -/
def template105 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [151420, 1199996], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 106. -/
def template106 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [527228, 1575804], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 107. -/
def template107 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [528220, 1576796], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 108. -/
def template108 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [528252, 1576828], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 109. -/
def template109 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [543580, 1592156], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 110. -/
def template110 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [543612, 1592188], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 111. -/
def template111 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [544604, 1593180], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 112. -/
def template112 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [544636, 1593212], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 113. -/
def template113 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [658268, 1706844], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 114. -/
def template114 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [658300, 1706876], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 115. -/
def template115 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [659292, 1707868], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 116. -/
def template116 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [659324, 1707900], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 117. -/
def template117 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [674652, 1723228], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 118. -/
def template118 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [674684, 1723260], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 119. -/
def template119 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [675676, 1724252], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 120. -/
def template120 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [675708, 1724284], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 121. -/
def template121 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [28492, 1077068], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 122. -/
def template122 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [28524, 1077100], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 123. -/
def template123 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [142188, 1190764], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 124. -/
def template124 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [143212, 1191788], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 125. -/
def template125 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [158540, 1207116], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 126. -/
def template126 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [158572, 1207148], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 127. -/
def template127 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [159564, 1208140], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 128. -/
def template128 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [159596, 1208172], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 129. -/
def template129 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [535404, 1583980], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 130. -/
def template130 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [536396, 1584972], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 131. -/
def template131 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [536428, 1585004], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 132. -/
def template132 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [551788, 1600364], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 133. -/
def template133 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [552780, 1601356], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 134. -/
def template134 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [552812, 1601388], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 135. -/
def template135 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [666476, 1715052], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 136. -/
def template136 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [667468, 1716044], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 137. -/
def template137 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [667500, 1716076], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 138. -/
def template138 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [682828, 1731404], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 139. -/
def template139 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [682860, 1731436], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 140. -/
def template140 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [683852, 1732428], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 141. -/
def template141 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [683884, 1732460], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 142. -/
def template142 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [28540, 1077116], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 143. -/
def template143 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [143228, 1191804], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 144. -/
def template144 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [158588, 1207164], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 145. -/
def template145 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [159580, 1208156], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 146. -/
def template146 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [159612, 1208188], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 147. -/
def template147 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [536444, 1585020], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 148. -/
def template148 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [551804, 1600380], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 149. -/
def template149 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [552796, 1601372], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 150. -/
def template150 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [552828, 1601404], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 151. -/
def template151 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [666492, 1715068], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 152. -/
def template152 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [667484, 1716060], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 153. -/
def template153 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [667516, 1716092], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 154. -/
def template154 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [682844, 1731420], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 155. -/
def template155 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [682876, 1731452], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 156. -/
def template156 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [683868, 1732444], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 157. -/
def template157 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [683900, 1732476], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 158. -/
def template158 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [223612, 1272188], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 159. -/
def template159 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [224604, 1273180], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 160. -/
def template160 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [224636, 1273212], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 161. -/
def template161 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [601468, 1650044], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 162. -/
def template162 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [617820, 1666396], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 163. -/
def template163 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [617852, 1666428], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 164. -/
def template164 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [731516, 1780092], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 165. -/
def template165 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [732540, 1781116], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 166. -/
def template166 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747900, 1796476], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 167. -/
def template167 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [748892, 1797468], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 168. -/
def template168 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [748924, 1797500], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 169. -/
def template169 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [225148, 1273724], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 170. -/
def template170 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [618364, 1666940], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 171. -/
def template171 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [733052, 1781628], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 172. -/
def template172 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [748412, 1796988], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 173. -/
def template173 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [749404, 1797980], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 174. -/
def template174 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [749436, 1798012], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 175. -/
def template175 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 255).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1011580, 2060156], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block343.ByShape
