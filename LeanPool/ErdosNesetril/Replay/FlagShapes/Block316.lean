/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block316.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Check the shape of rooted flags used in the gluing enumeration for block 316. -/

@[expose] public section

namespace EN.Certificate.ReplayFlagActions.Block316.ByShape


open EN.Certificate.ReplayGluingRows.Block316

/-- The checked distinguished edge placements for flag position 0. -/
def mark0 : CheckedGluingMark root block.flags[(blockIndex 0).val] where
  cachedShape := (0, 31, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 1. -/
def mark1 : CheckedGluingMark root block.flags[(blockIndex 1).val] where
  cachedShape := (0, 31, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 2. -/
def mark2 : CheckedGluingMark root block.flags[(blockIndex 2).val] where
  cachedShape := (0, 31, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 3. -/
def mark3 : CheckedGluingMark root block.flags[(blockIndex 3).val] where
  cachedShape := (0, 31, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 4. -/
def mark4 : CheckedGluingMark root block.flags[(blockIndex 4).val] where
  cachedShape := (0, 31, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 5. -/
def mark5 : CheckedGluingMark root block.flags[(blockIndex 5).val] where
  cachedShape := (1, 63, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 6. -/
def mark6 : CheckedGluingMark root block.flags[(blockIndex 6).val] where
  cachedShape := (1, 63, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 7. -/
def mark7 : CheckedGluingMark root block.flags[(blockIndex 7).val] where
  cachedShape := (1, 63, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 8. -/
def mark8 : CheckedGluingMark root block.flags[(blockIndex 8).val] where
  cachedShape := (1, 63, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 9. -/
def mark9 : CheckedGluingMark root block.flags[(blockIndex 9).val] where
  cachedShape := (1, 63, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 10. -/
def mark10 : CheckedGluingMark root block.flags[(blockIndex 10).val] where
  cachedShape := (1, 63, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 11. -/
def mark11 : CheckedGluingMark root block.flags[(blockIndex 11).val] where
  cachedShape := (1, 63, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 12. -/
def mark12 : CheckedGluingMark root block.flags[(blockIndex 12).val] where
  cachedShape := (1, 63, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 13. -/
def mark13 : CheckedGluingMark root block.flags[(blockIndex 13).val] where
  cachedShape := (1, 63, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 14. -/
def mark14 : CheckedGluingMark root block.flags[(blockIndex 14).val] where
  cachedShape := (1, 63, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 15. -/
def mark15 : CheckedGluingMark root block.flags[(blockIndex 15).val] where
  cachedShape := (1, 63, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 16. -/
def mark16 : CheckedGluingMark root block.flags[(blockIndex 16).val] where
  cachedShape := (1, 303, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 17. -/
def mark17 : CheckedGluingMark root block.flags[(blockIndex 17).val] where
  cachedShape := (1, 303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 18. -/
def mark18 : CheckedGluingMark root block.flags[(blockIndex 18).val] where
  cachedShape := (1, 303, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 19. -/
def mark19 : CheckedGluingMark root block.flags[(blockIndex 19).val] where
  cachedShape := (1, 303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 20. -/
def mark20 : CheckedGluingMark root block.flags[(blockIndex 20).val] where
  cachedShape := (1, 303, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 21. -/
def mark21 : CheckedGluingMark root block.flags[(blockIndex 21).val] where
  cachedShape := (1, 303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 22. -/
def mark22 : CheckedGluingMark root block.flags[(blockIndex 22).val] where
  cachedShape := (1, 303, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 23. -/
def mark23 : CheckedGluingMark root block.flags[(blockIndex 23).val] where
  cachedShape := (1, 303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 24. -/
def mark24 : CheckedGluingMark root block.flags[(blockIndex 24).val] where
  cachedShape := (1, 303, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 25. -/
def mark25 : CheckedGluingMark root block.flags[(blockIndex 25).val] where
  cachedShape := (1, 303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 26. -/
def mark26 : CheckedGluingMark root block.flags[(blockIndex 26).val] where
  cachedShape := (1, 303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 27. -/
def mark27 : CheckedGluingMark root block.flags[(blockIndex 27).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 28. -/
def mark28 : CheckedGluingMark root block.flags[(blockIndex 28).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 29. -/
def mark29 : CheckedGluingMark root block.flags[(blockIndex 29).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 30. -/
def mark30 : CheckedGluingMark root block.flags[(blockIndex 30).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 31. -/
def mark31 : CheckedGluingMark root block.flags[(blockIndex 31).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 32. -/
def mark32 : CheckedGluingMark root block.flags[(blockIndex 32).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 33. -/
def mark33 : CheckedGluingMark root block.flags[(blockIndex 33).val] where
  cachedShape := (1, 319, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 34. -/
def mark34 : CheckedGluingMark root block.flags[(blockIndex 34).val] where
  cachedShape := (1, 2095, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 35. -/
def mark35 : CheckedGluingMark root block.flags[(blockIndex 35).val] where
  cachedShape := (1, 2095, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 36. -/
def mark36 : CheckedGluingMark root block.flags[(blockIndex 36).val] where
  cachedShape := (1, 2095, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 37. -/
def mark37 : CheckedGluingMark root block.flags[(blockIndex 37).val] where
  cachedShape := (1, 2095, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 38. -/
def mark38 : CheckedGluingMark root block.flags[(blockIndex 38).val] where
  cachedShape := (1, 2095, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 39. -/
def mark39 : CheckedGluingMark root block.flags[(blockIndex 39).val] where
  cachedShape := (1, 2095, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 40. -/
def mark40 : CheckedGluingMark root block.flags[(blockIndex 40).val] where
  cachedShape := (1, 2095, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 41. -/
def mark41 : CheckedGluingMark root block.flags[(blockIndex 41).val] where
  cachedShape := (1, 2095, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 42. -/
def mark42 : CheckedGluingMark root block.flags[(blockIndex 42).val] where
  cachedShape := (1, 2095, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 43. -/
def mark43 : CheckedGluingMark root block.flags[(blockIndex 43).val] where
  cachedShape := (1, 2095, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 44. -/
def mark44 : CheckedGluingMark root block.flags[(blockIndex 44).val] where
  cachedShape := (1, 2095, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 45. -/
def mark45 : CheckedGluingMark root block.flags[(blockIndex 45).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 46. -/
def mark46 : CheckedGluingMark root block.flags[(blockIndex 46).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 47. -/
def mark47 : CheckedGluingMark root block.flags[(blockIndex 47).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 48. -/
def mark48 : CheckedGluingMark root block.flags[(blockIndex 48).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 49. -/
def mark49 : CheckedGluingMark root block.flags[(blockIndex 49).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 50. -/
def mark50 : CheckedGluingMark root block.flags[(blockIndex 50).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 51. -/
def mark51 : CheckedGluingMark root block.flags[(blockIndex 51).val] where
  cachedShape := (1, 2111, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 52. -/
def mark52 : CheckedGluingMark root block.flags[(blockIndex 52).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 53. -/
def mark53 : CheckedGluingMark root block.flags[(blockIndex 53).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 54. -/
def mark54 : CheckedGluingMark root block.flags[(blockIndex 54).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 55. -/
def mark55 : CheckedGluingMark root block.flags[(blockIndex 55).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 56. -/
def mark56 : CheckedGluingMark root block.flags[(blockIndex 56).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 57. -/
def mark57 : CheckedGluingMark root block.flags[(blockIndex 57).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 58. -/
def mark58 : CheckedGluingMark root block.flags[(blockIndex 58).val] where
  cachedShape := (1, 2351, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 59. -/
def mark59 : CheckedGluingMark root block.flags[(blockIndex 59).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 60. -/
def mark60 : CheckedGluingMark root block.flags[(blockIndex 60).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 61. -/
def mark61 : CheckedGluingMark root block.flags[(blockIndex 61).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 62. -/
def mark62 : CheckedGluingMark root block.flags[(blockIndex 62).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 63. -/
def mark63 : CheckedGluingMark root block.flags[(blockIndex 63).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 64. -/
def mark64 : CheckedGluingMark root block.flags[(blockIndex 64).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 65. -/
def mark65 : CheckedGluingMark root block.flags[(blockIndex 65).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 66. -/
def mark66 : CheckedGluingMark root block.flags[(blockIndex 66).val] where
  cachedShape := (1, 2367, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 67. -/
def mark67 : CheckedGluingMark root block.flags[(blockIndex 67).val] where
  cachedShape := (1, 8239, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 68. -/
def mark68 : CheckedGluingMark root block.flags[(blockIndex 68).val] where
  cachedShape := (1, 8239, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 69. -/
def mark69 : CheckedGluingMark root block.flags[(blockIndex 69).val] where
  cachedShape := (1, 8239, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 70. -/
def mark70 : CheckedGluingMark root block.flags[(blockIndex 70).val] where
  cachedShape := (1, 8239, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 71. -/
def mark71 : CheckedGluingMark root block.flags[(blockIndex 71).val] where
  cachedShape := (1, 8239, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 72. -/
def mark72 : CheckedGluingMark root block.flags[(blockIndex 72).val] where
  cachedShape := (1, 8239, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 73. -/
def mark73 : CheckedGluingMark root block.flags[(blockIndex 73).val] where
  cachedShape := (1, 8239, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 74. -/
def mark74 : CheckedGluingMark root block.flags[(blockIndex 74).val] where
  cachedShape := (1, 8239, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 75. -/
def mark75 : CheckedGluingMark root block.flags[(blockIndex 75).val] where
  cachedShape := (1, 8239, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 76. -/
def mark76 : CheckedGluingMark root block.flags[(blockIndex 76).val] where
  cachedShape := (1, 8239, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 77. -/
def mark77 : CheckedGluingMark root block.flags[(blockIndex 77).val] where
  cachedShape := (1, 8239, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 78. -/
def mark78 : CheckedGluingMark root block.flags[(blockIndex 78).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 79. -/
def mark79 : CheckedGluingMark root block.flags[(blockIndex 79).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 80. -/
def mark80 : CheckedGluingMark root block.flags[(blockIndex 80).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 81. -/
def mark81 : CheckedGluingMark root block.flags[(blockIndex 81).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 82. -/
def mark82 : CheckedGluingMark root block.flags[(blockIndex 82).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 83. -/
def mark83 : CheckedGluingMark root block.flags[(blockIndex 83).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 84. -/
def mark84 : CheckedGluingMark root block.flags[(blockIndex 84).val] where
  cachedShape := (1, 8255, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 85. -/
def mark85 : CheckedGluingMark root block.flags[(blockIndex 85).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 86. -/
def mark86 : CheckedGluingMark root block.flags[(blockIndex 86).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 87. -/
def mark87 : CheckedGluingMark root block.flags[(blockIndex 87).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 88. -/
def mark88 : CheckedGluingMark root block.flags[(blockIndex 88).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 89. -/
def mark89 : CheckedGluingMark root block.flags[(blockIndex 89).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 90. -/
def mark90 : CheckedGluingMark root block.flags[(blockIndex 90).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 91. -/
def mark91 : CheckedGluingMark root block.flags[(blockIndex 91).val] where
  cachedShape := (1, 8495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 92. -/
def mark92 : CheckedGluingMark root block.flags[(blockIndex 92).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 93. -/
def mark93 : CheckedGluingMark root block.flags[(blockIndex 93).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 94. -/
def mark94 : CheckedGluingMark root block.flags[(blockIndex 94).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 95. -/
def mark95 : CheckedGluingMark root block.flags[(blockIndex 95).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 96. -/
def mark96 : CheckedGluingMark root block.flags[(blockIndex 96).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 97. -/
def mark97 : CheckedGluingMark root block.flags[(blockIndex 97).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 98. -/
def mark98 : CheckedGluingMark root block.flags[(blockIndex 98).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 99. -/
def mark99 : CheckedGluingMark root block.flags[(blockIndex 99).val] where
  cachedShape := (1, 8511, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 100. -/
def mark100 : CheckedGluingMark root block.flags[(blockIndex 100).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 101. -/
def mark101 : CheckedGluingMark root block.flags[(blockIndex 101).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 102. -/
def mark102 : CheckedGluingMark root block.flags[(blockIndex 102).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 103. -/
def mark103 : CheckedGluingMark root block.flags[(blockIndex 103).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 104. -/
def mark104 : CheckedGluingMark root block.flags[(blockIndex 104).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 105. -/
def mark105 : CheckedGluingMark root block.flags[(blockIndex 105).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 106. -/
def mark106 : CheckedGluingMark root block.flags[(blockIndex 106).val] where
  cachedShape := (1, 10287, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 107. -/
def mark107 : CheckedGluingMark root block.flags[(blockIndex 107).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 108. -/
def mark108 : CheckedGluingMark root block.flags[(blockIndex 108).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 109. -/
def mark109 : CheckedGluingMark root block.flags[(blockIndex 109).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 110. -/
def mark110 : CheckedGluingMark root block.flags[(blockIndex 110).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 111. -/
def mark111 : CheckedGluingMark root block.flags[(blockIndex 111).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 112. -/
def mark112 : CheckedGluingMark root block.flags[(blockIndex 112).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 113. -/
def mark113 : CheckedGluingMark root block.flags[(blockIndex 113).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 114. -/
def mark114 : CheckedGluingMark root block.flags[(blockIndex 114).val] where
  cachedShape := (1, 10303, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 115. -/
def mark115 : CheckedGluingMark root block.flags[(blockIndex 115).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 116. -/
def mark116 : CheckedGluingMark root block.flags[(blockIndex 116).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 117. -/
def mark117 : CheckedGluingMark root block.flags[(blockIndex 117).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 118. -/
def mark118 : CheckedGluingMark root block.flags[(blockIndex 118).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 119. -/
def mark119 : CheckedGluingMark root block.flags[(blockIndex 119).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 120. -/
def mark120 : CheckedGluingMark root block.flags[(blockIndex 120).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 121. -/
def mark121 : CheckedGluingMark root block.flags[(blockIndex 121).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 122. -/
def mark122 : CheckedGluingMark root block.flags[(blockIndex 122).val] where
  cachedShape := (1, 10543, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 123. -/
def mark123 : CheckedGluingMark root block.flags[(blockIndex 123).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 124. -/
def mark124 : CheckedGluingMark root block.flags[(blockIndex 124).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 125. -/
def mark125 : CheckedGluingMark root block.flags[(blockIndex 125).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 126. -/
def mark126 : CheckedGluingMark root block.flags[(blockIndex 126).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 127. -/
def mark127 : CheckedGluingMark root block.flags[(blockIndex 127).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 128. -/
def mark128 : CheckedGluingMark root block.flags[(blockIndex 128).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 129. -/
def mark129 : CheckedGluingMark root block.flags[(blockIndex 129).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 130. -/
def mark130 : CheckedGluingMark root block.flags[(blockIndex 130).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 131. -/
def mark131 : CheckedGluingMark root block.flags[(blockIndex 131).val] where
  cachedShape := (1, 10559, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 132. -/
def mark132 : CheckedGluingMark root block.flags[(blockIndex 132).val] where
  cachedShape := (1, 16431, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 133. -/
def mark133 : CheckedGluingMark root block.flags[(blockIndex 133).val] where
  cachedShape := (1, 16431, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 134. -/
def mark134 : CheckedGluingMark root block.flags[(blockIndex 134).val] where
  cachedShape := (1, 16431, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 135. -/
def mark135 : CheckedGluingMark root block.flags[(blockIndex 135).val] where
  cachedShape := (1, 16431, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 136. -/
def mark136 : CheckedGluingMark root block.flags[(blockIndex 136).val] where
  cachedShape := (1, 16431, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 137. -/
def mark137 : CheckedGluingMark root block.flags[(blockIndex 137).val] where
  cachedShape := (1, 16431, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 138. -/
def mark138 : CheckedGluingMark root block.flags[(blockIndex 138).val] where
  cachedShape := (1, 16431, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 139. -/
def mark139 : CheckedGluingMark root block.flags[(blockIndex 139).val] where
  cachedShape := (1, 16431, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 140. -/
def mark140 : CheckedGluingMark root block.flags[(blockIndex 140).val] where
  cachedShape := (1, 16431, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 141. -/
def mark141 : CheckedGluingMark root block.flags[(blockIndex 141).val] where
  cachedShape := (1, 16431, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 142. -/
def mark142 : CheckedGluingMark root block.flags[(blockIndex 142).val] where
  cachedShape := (1, 16431, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 143. -/
def mark143 : CheckedGluingMark root block.flags[(blockIndex 143).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 144. -/
def mark144 : CheckedGluingMark root block.flags[(blockIndex 144).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 145. -/
def mark145 : CheckedGluingMark root block.flags[(blockIndex 145).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 146. -/
def mark146 : CheckedGluingMark root block.flags[(blockIndex 146).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 147. -/
def mark147 : CheckedGluingMark root block.flags[(blockIndex 147).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 148. -/
def mark148 : CheckedGluingMark root block.flags[(blockIndex 148).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 149. -/
def mark149 : CheckedGluingMark root block.flags[(blockIndex 149).val] where
  cachedShape := (1, 16447, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 150. -/
def mark150 : CheckedGluingMark root block.flags[(blockIndex 150).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 151. -/
def mark151 : CheckedGluingMark root block.flags[(blockIndex 151).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 152. -/
def mark152 : CheckedGluingMark root block.flags[(blockIndex 152).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 153. -/
def mark153 : CheckedGluingMark root block.flags[(blockIndex 153).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 154. -/
def mark154 : CheckedGluingMark root block.flags[(blockIndex 154).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 155. -/
def mark155 : CheckedGluingMark root block.flags[(blockIndex 155).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 156. -/
def mark156 : CheckedGluingMark root block.flags[(blockIndex 156).val] where
  cachedShape := (1, 16687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 157. -/
def mark157 : CheckedGluingMark root block.flags[(blockIndex 157).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 158. -/
def mark158 : CheckedGluingMark root block.flags[(blockIndex 158).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 159. -/
def mark159 : CheckedGluingMark root block.flags[(blockIndex 159).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 160. -/
def mark160 : CheckedGluingMark root block.flags[(blockIndex 160).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 161. -/
def mark161 : CheckedGluingMark root block.flags[(blockIndex 161).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 162. -/
def mark162 : CheckedGluingMark root block.flags[(blockIndex 162).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 163. -/
def mark163 : CheckedGluingMark root block.flags[(blockIndex 163).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 164. -/
def mark164 : CheckedGluingMark root block.flags[(blockIndex 164).val] where
  cachedShape := (1, 16703, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 165. -/
def mark165 : CheckedGluingMark root block.flags[(blockIndex 165).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 166. -/
def mark166 : CheckedGluingMark root block.flags[(blockIndex 166).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 167. -/
def mark167 : CheckedGluingMark root block.flags[(blockIndex 167).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 168. -/
def mark168 : CheckedGluingMark root block.flags[(blockIndex 168).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 169. -/
def mark169 : CheckedGluingMark root block.flags[(blockIndex 169).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 170. -/
def mark170 : CheckedGluingMark root block.flags[(blockIndex 170).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 171. -/
def mark171 : CheckedGluingMark root block.flags[(blockIndex 171).val] where
  cachedShape := (1, 18479, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 172. -/
def mark172 : CheckedGluingMark root block.flags[(blockIndex 172).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 173. -/
def mark173 : CheckedGluingMark root block.flags[(blockIndex 173).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 174. -/
def mark174 : CheckedGluingMark root block.flags[(blockIndex 174).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 175. -/
def mark175 : CheckedGluingMark root block.flags[(blockIndex 175).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 176. -/
def mark176 : CheckedGluingMark root block.flags[(blockIndex 176).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 177. -/
def mark177 : CheckedGluingMark root block.flags[(blockIndex 177).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 178. -/
def mark178 : CheckedGluingMark root block.flags[(blockIndex 178).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 179. -/
def mark179 : CheckedGluingMark root block.flags[(blockIndex 179).val] where
  cachedShape := (1, 18495, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 180. -/
def mark180 : CheckedGluingMark root block.flags[(blockIndex 180).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 181. -/
def mark181 : CheckedGluingMark root block.flags[(blockIndex 181).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 182. -/
def mark182 : CheckedGluingMark root block.flags[(blockIndex 182).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 183. -/
def mark183 : CheckedGluingMark root block.flags[(blockIndex 183).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 184. -/
def mark184 : CheckedGluingMark root block.flags[(blockIndex 184).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 185. -/
def mark185 : CheckedGluingMark root block.flags[(blockIndex 185).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 186. -/
def mark186 : CheckedGluingMark root block.flags[(blockIndex 186).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 187. -/
def mark187 : CheckedGluingMark root block.flags[(blockIndex 187).val] where
  cachedShape := (1, 18735, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 188. -/
def mark188 : CheckedGluingMark root block.flags[(blockIndex 188).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 189. -/
def mark189 : CheckedGluingMark root block.flags[(blockIndex 189).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 190. -/
def mark190 : CheckedGluingMark root block.flags[(blockIndex 190).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 191. -/
def mark191 : CheckedGluingMark root block.flags[(blockIndex 191).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 192. -/
def mark192 : CheckedGluingMark root block.flags[(blockIndex 192).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 193. -/
def mark193 : CheckedGluingMark root block.flags[(blockIndex 193).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 194. -/
def mark194 : CheckedGluingMark root block.flags[(blockIndex 194).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 195. -/
def mark195 : CheckedGluingMark root block.flags[(blockIndex 195).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 196. -/
def mark196 : CheckedGluingMark root block.flags[(blockIndex 196).val] where
  cachedShape := (1, 18751, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 197. -/
def mark197 : CheckedGluingMark root block.flags[(blockIndex 197).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 198. -/
def mark198 : CheckedGluingMark root block.flags[(blockIndex 198).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 199. -/
def mark199 : CheckedGluingMark root block.flags[(blockIndex 199).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 200. -/
def mark200 : CheckedGluingMark root block.flags[(blockIndex 200).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 201. -/
def mark201 : CheckedGluingMark root block.flags[(blockIndex 201).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 202. -/
def mark202 : CheckedGluingMark root block.flags[(blockIndex 202).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 203. -/
def mark203 : CheckedGluingMark root block.flags[(blockIndex 203).val] where
  cachedShape := (1, 24623, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 204. -/
def mark204 : CheckedGluingMark root block.flags[(blockIndex 204).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 205. -/
def mark205 : CheckedGluingMark root block.flags[(blockIndex 205).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 206. -/
def mark206 : CheckedGluingMark root block.flags[(blockIndex 206).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 207. -/
def mark207 : CheckedGluingMark root block.flags[(blockIndex 207).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 208. -/
def mark208 : CheckedGluingMark root block.flags[(blockIndex 208).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 209. -/
def mark209 : CheckedGluingMark root block.flags[(blockIndex 209).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 210. -/
def mark210 : CheckedGluingMark root block.flags[(blockIndex 210).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 211. -/
def mark211 : CheckedGluingMark root block.flags[(blockIndex 211).val] where
  cachedShape := (1, 24639, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 212. -/
def mark212 : CheckedGluingMark root block.flags[(blockIndex 212).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 213. -/
def mark213 : CheckedGluingMark root block.flags[(blockIndex 213).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 214. -/
def mark214 : CheckedGluingMark root block.flags[(blockIndex 214).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 215. -/
def mark215 : CheckedGluingMark root block.flags[(blockIndex 215).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 216. -/
def mark216 : CheckedGluingMark root block.flags[(blockIndex 216).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 217. -/
def mark217 : CheckedGluingMark root block.flags[(blockIndex 217).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 218. -/
def mark218 : CheckedGluingMark root block.flags[(blockIndex 218).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 219. -/
def mark219 : CheckedGluingMark root block.flags[(blockIndex 219).val] where
  cachedShape := (1, 24879, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 220. -/
def mark220 : CheckedGluingMark root block.flags[(blockIndex 220).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 221. -/
def mark221 : CheckedGluingMark root block.flags[(blockIndex 221).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 222. -/
def mark222 : CheckedGluingMark root block.flags[(blockIndex 222).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 223. -/
def mark223 : CheckedGluingMark root block.flags[(blockIndex 223).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 224. -/
def mark224 : CheckedGluingMark root block.flags[(blockIndex 224).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 225. -/
def mark225 : CheckedGluingMark root block.flags[(blockIndex 225).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 226. -/
def mark226 : CheckedGluingMark root block.flags[(blockIndex 226).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 227. -/
def mark227 : CheckedGluingMark root block.flags[(blockIndex 227).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 228. -/
def mark228 : CheckedGluingMark root block.flags[(blockIndex 228).val] where
  cachedShape := (1, 24895, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 229. -/
def mark229 : CheckedGluingMark root block.flags[(blockIndex 229).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 230. -/
def mark230 : CheckedGluingMark root block.flags[(blockIndex 230).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 231. -/
def mark231 : CheckedGluingMark root block.flags[(blockIndex 231).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 232. -/
def mark232 : CheckedGluingMark root block.flags[(blockIndex 232).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 233. -/
def mark233 : CheckedGluingMark root block.flags[(blockIndex 233).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 234. -/
def mark234 : CheckedGluingMark root block.flags[(blockIndex 234).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 235. -/
def mark235 : CheckedGluingMark root block.flags[(blockIndex 235).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 236. -/
def mark236 : CheckedGluingMark root block.flags[(blockIndex 236).val] where
  cachedShape := (1, 26671, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 237. -/
def mark237 : CheckedGluingMark root block.flags[(blockIndex 237).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 238. -/
def mark238 : CheckedGluingMark root block.flags[(blockIndex 238).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 239. -/
def mark239 : CheckedGluingMark root block.flags[(blockIndex 239).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 240. -/
def mark240 : CheckedGluingMark root block.flags[(blockIndex 240).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 241. -/
def mark241 : CheckedGluingMark root block.flags[(blockIndex 241).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 242. -/
def mark242 : CheckedGluingMark root block.flags[(blockIndex 242).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 243. -/
def mark243 : CheckedGluingMark root block.flags[(blockIndex 243).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 244. -/
def mark244 : CheckedGluingMark root block.flags[(blockIndex 244).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 245. -/
def mark245 : CheckedGluingMark root block.flags[(blockIndex 245).val] where
  cachedShape := (1, 26687, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 246. -/
def mark246 : CheckedGluingMark root block.flags[(blockIndex 246).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 247. -/
def mark247 : CheckedGluingMark root block.flags[(blockIndex 247).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 248. -/
def mark248 : CheckedGluingMark root block.flags[(blockIndex 248).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 249. -/
def mark249 : CheckedGluingMark root block.flags[(blockIndex 249).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 250. -/
def mark250 : CheckedGluingMark root block.flags[(blockIndex 250).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 251. -/
def mark251 : CheckedGluingMark root block.flags[(blockIndex 251).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 252. -/
def mark252 : CheckedGluingMark root block.flags[(blockIndex 252).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 253. -/
def mark253 : CheckedGluingMark root block.flags[(blockIndex 253).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 254. -/
def mark254 : CheckedGluingMark root block.flags[(blockIndex 254).val] where
  cachedShape := (1, 26927, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (4, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 255. -/
def mark255 : CheckedGluingMark root block.flags[(blockIndex 255).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 256. -/
def mark256 : CheckedGluingMark root block.flags[(blockIndex 256).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 257. -/
def mark257 : CheckedGluingMark root block.flags[(blockIndex 257).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 258. -/
def mark258 : CheckedGluingMark root block.flags[(blockIndex 258).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 259. -/
def mark259 : CheckedGluingMark root block.flags[(blockIndex 259).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (0, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 260. -/
def mark260 : CheckedGluingMark root block.flags[(blockIndex 260).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 261. -/
def mark261 : CheckedGluingMark root block.flags[(blockIndex 261).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (1, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 262. -/
def mark262 : CheckedGluingMark root block.flags[(blockIndex 262).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (2, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 263. -/
def mark263 : CheckedGluingMark root block.flags[(blockIndex 263).val] where
  cachedShape := (1, 26943, 63)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨5, 1, (3, 5)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 264. -/
def mark264 : CheckedGluingMark root block.flags[(blockIndex 264).val] where
  cachedShape := (1, 26943, 63)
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
  data := ⟨3, [31], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [319], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2095], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2111], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2351], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2367], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8239], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8255], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8495], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8511], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10287], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10303], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10543], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10559], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24623], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24639], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24879], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24895], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26671], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26687], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26927], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26943], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 0, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16431], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16447], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16687], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16703], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18735], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 2).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18751], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 36. -/
def template36 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 37. -/
def template37 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 38. -/
def template38 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 39. -/
def template39 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [319], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 40. -/
def template40 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[1, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 41. -/
def template41 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2095], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 42. -/
def template42 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2111], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 43. -/
def template43 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2351], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 44. -/
def template44 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2367], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 45. -/
def template45 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[1, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 46. -/
def template46 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8239], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 47. -/
def template47 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8255], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 48. -/
def template48 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8495], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 49. -/
def template49 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8511], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 50. -/
def template50 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10287], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 51. -/
def template51 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10303], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 52. -/
def template52 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10543], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 53. -/
def template53 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10559], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 54. -/
def template54 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24623], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 55. -/
def template55 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24639], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 56. -/
def template56 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24879], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 57. -/
def template57 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24895], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 58. -/
def template58 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26671], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 59. -/
def template59 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26687], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 60. -/
def template60 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26927], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 61. -/
def template61 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26943], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 62. -/
def template62 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [127, 1048703], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 63. -/
def template63 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 9).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 64. -/
def template64 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 65. -/
def template65 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1119, 1049695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 66. -/
def template66 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1151, 1049727], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 67. -/
def template67 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 68. -/
def template68 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [16479, 1065055], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 69. -/
def template69 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [16511, 1065087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 70. -/
def template70 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17503, 1066079], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 71. -/
def template71 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17535, 1066111], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 72. -/
def template72 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 73. -/
def template73 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131167, 1179743], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 74. -/
def template74 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131199, 1179775], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 75. -/
def template75 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132191, 1180767], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 76. -/
def template76 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132223, 1180799], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 77. -/
def template77 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147551, 1196127], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 78. -/
def template78 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147583, 1196159], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 79. -/
def template79 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148575, 1197151], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 80. -/
def template80 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148607, 1197183], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 81. -/
def template81 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655455, 1704031], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 82. -/
def template82 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655487, 1704063], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 83. -/
def template83 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656479, 1705055], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 84. -/
def template84 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656511, 1705087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 85. -/
def template85 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671839, 1720415], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 86. -/
def template86 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671871, 1720447], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 87. -/
def template87 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672863, 1721439], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 88. -/
def template88 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672895, 1721471], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 89. -/
def template89 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[1, 0, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 90. -/
def template90 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16431], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 91. -/
def template91 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16447], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 92. -/
def template92 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16687], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 93. -/
def template93 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16703], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 94. -/
def template94 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18735], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 95. -/
def template95 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18751], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 96. -/
def template96 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 209).val]
  right := block.flags[(blockIndex 213).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984159, 2032735], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 97. -/
def template97 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 209).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984191, 2032767], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 98. -/
def template98 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 209).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000543, 2049119], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 99. -/
def template99 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 209).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000575, 2049151], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 100. -/
def template100 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 210).val]
  right := block.flags[(blockIndex 210).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [983167, 2031743], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 101. -/
def template101 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 212).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984655, 2033231], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 102. -/
def template102 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 212).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984687, 2033263], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 103. -/
def template103 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 212).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000015, 2048591], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 104. -/
def template104 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 212).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000047, 2048623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 105. -/
def template105 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 212).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1001039, 2049615], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 106. -/
def template106 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 212).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1001071, 2049647], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 107. -/
def template107 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [63], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 108. -/
def template108 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524383, 1572959], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 109. -/
def template109 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524415, 1572991], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 110. -/
def template110 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525407, 1573983], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 111. -/
def template111 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525439, 1574015], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 112. -/
def template112 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984703, 2033279], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 113. -/
def template113 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000063, 2048639], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 114. -/
def template114 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1001055, 2049631], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 115. -/
def template115 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1001087, 2049663], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 116. -/
def template116 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 246).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1009231, 2057807], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 117. -/
def template117 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 246).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1009263, 2057839], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 118. -/
def template118 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 255).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1009279, 2057855], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 119. -/
def template119 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541791, 1590367], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 120. -/
def template120 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541823, 1590399], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 121. -/
def template121 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 122. -/
def template122 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 123. -/
def template123 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [319], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 124. -/
def template124 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 1, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 125. -/
def template125 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2095], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 126. -/
def template126 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2111], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 127. -/
def template127 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2351], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 128. -/
def template128 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2367], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 129. -/
def template129 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 1, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 130. -/
def template130 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8239], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 131. -/
def template131 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8255], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 132. -/
def template132 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8495], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 133. -/
def template133 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8511], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 134. -/
def template134 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10287], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 135. -/
def template135 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10303], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 136. -/
def template136 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10543], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 137. -/
def template137 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10559], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 138. -/
def template138 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24623], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 139. -/
def template139 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24639], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 140. -/
def template140 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24879], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 141. -/
def template141 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24895], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 142. -/
def template142 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26671], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 143. -/
def template143 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26687], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 144. -/
def template144 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26927], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 145. -/
def template145 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 16).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26943], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 146. -/
def template146 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1615, 1050191], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 147. -/
def template147 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 18).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 148. -/
def template148 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1647, 1050223], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 149. -/
def template149 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 150. -/
def template150 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [16975, 1065551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 151. -/
def template151 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17007, 1065583], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 152. -/
def template152 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17999, 1066575], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 153. -/
def template153 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18031, 1066607], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 154. -/
def template154 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 155. -/
def template155 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131663, 1180239], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 156. -/
def template156 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131695, 1180271], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 157. -/
def template157 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132687, 1181263], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 158. -/
def template158 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132719, 1181295], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 159. -/
def template159 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148047, 1196623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 160. -/
def template160 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148079, 1196655], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 161. -/
def template161 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149071, 1197647], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 162. -/
def template162 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149103, 1197679], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 163. -/
def template163 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655951, 1704527], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 164. -/
def template164 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655983, 1704559], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 165. -/
def template165 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656975, 1705551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 166. -/
def template166 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [657007, 1705583], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 167. -/
def template167 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672335, 1720911], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 168. -/
def template168 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672367, 1720943], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 169. -/
def template169 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673359, 1721935], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 170. -/
def template170 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673391, 1721967], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 171. -/
def template171 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 1, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 172. -/
def template172 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16431], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 173. -/
def template173 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16447], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 174. -/
def template174 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16687], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 175. -/
def template175 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16703], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 176. -/
def template176 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18479], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 177. -/
def template177 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18495], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 178. -/
def template178 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18735], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 179. -/
def template179 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18751], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 180. -/
def template180 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [303], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 181. -/
def template181 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524879, 1573455], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 182. -/
def template182 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524911, 1573487], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 183. -/
def template183 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525903, 1574479], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 184. -/
def template184 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525935, 1574511], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 185. -/
def template185 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541263, 1589839], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 186. -/
def template186 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541295, 1589871], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 187. -/
def template187 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [542287, 1590863], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 188. -/
def template188 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [542319, 1590895], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 189. -/
def template189 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1663, 1050239], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 190. -/
def template190 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17023, 1065599], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 191. -/
def template191 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18015, 1066591], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 192. -/
def template192 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18047, 1066623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 193. -/
def template193 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [319], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 194. -/
def template194 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131679, 1180255], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 195. -/
def template195 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131711, 1180287], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 196. -/
def template196 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132703, 1181279], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 197. -/
def template197 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132735, 1181311], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 198. -/
def template198 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148063, 1196639], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 199. -/
def template199 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148095, 1196671], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 200. -/
def template200 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149087, 1197663], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 201. -/
def template201 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149119, 1197695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 202. -/
def template202 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655967, 1704543], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 203. -/
def template203 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655999, 1704575], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 204. -/
def template204 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656991, 1705567], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 205. -/
def template205 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [657023, 1705599], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 206. -/
def template206 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672351, 1720927], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 207. -/
def template207 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672383, 1720959], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 208. -/
def template208 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673375, 1721951], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 209. -/
def template209 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673407, 1721983], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 210. -/
def template210 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [319], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 211. -/
def template211 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524895, 1573471], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 212. -/
def template212 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524927, 1573503], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 213. -/
def template213 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525919, 1574495], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 214. -/
def template214 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525951, 1574527], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 215. -/
def template215 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541279, 1589855], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 216. -/
def template216 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541311, 1589887], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 217. -/
def template217 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [542303, 1590879], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 218. -/
def template218 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [542335, 1590911], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 219. -/
def template219 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [26191, 1074767], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 220. -/
def template220 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [26223, 1074799], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 221. -/
def template221 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2351], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 222. -/
def template222 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139855, 1188431], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 223. -/
def template223 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139887, 1188463], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 224. -/
def template224 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140879, 1189455], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 225. -/
def template225 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140911, 1189487], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 226. -/
def template226 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156239, 1204815], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 227. -/
def template227 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156271, 1204847], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 228. -/
def template228 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [157263, 1205839], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 229. -/
def template229 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [157295, 1205871], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 230. -/
def template230 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664143, 1712719], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 231. -/
def template231 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664175, 1712751], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 232. -/
def template232 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [665167, 1713743], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 233. -/
def template233 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [665199, 1713775], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 234. -/
def template234 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680527, 1729103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 235. -/
def template235 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680559, 1729135], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 236. -/
def template236 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681551, 1730127], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 237. -/
def template237 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 52).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681583, 1730159], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 238. -/
def template238 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2351], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 239. -/
def template239 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533071, 1581647], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 240. -/
def template240 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533103, 1581679], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 241. -/
def template241 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [534095, 1582671], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 242. -/
def template242 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [534127, 1582703], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 243. -/
def template243 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550479, 1599055], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 244. -/
def template244 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 54).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550511, 1599087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 245. -/
def template245 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [26239, 1074815], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 246. -/
def template246 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2367], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 247. -/
def template247 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139871, 1188447], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 248. -/
def template248 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139903, 1188479], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 249. -/
def template249 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140895, 1189471], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 250. -/
def template250 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140927, 1189503], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 251. -/
def template251 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156255, 1204831], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 252. -/
def template252 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156287, 1204863], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 253. -/
def template253 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [157279, 1205855], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 254. -/
def template254 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [157311, 1205887], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 255. -/
def template255 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664159, 1712735], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 256. -/
def template256 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664191, 1712767], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 257. -/
def template257 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [665183, 1713759], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 258. -/
def template258 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [665215, 1713791], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 259. -/
def template259 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680543, 1729119], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 260. -/
def template260 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680575, 1729151], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 261. -/
def template261 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681567, 1730143], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 262. -/
def template262 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681599, 1730175], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 263. -/
def template263 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2367], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 264. -/
def template264 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533087, 1581663], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 265. -/
def template265 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533119, 1581695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 266. -/
def template266 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [534111, 1582687], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 267. -/
def template267 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [534143, 1582719], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 268. -/
def template268 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550495, 1599071], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 269. -/
def template269 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550527, 1599103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 270. -/
def template270 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 0, 0, 2, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 271. -/
def template271 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8239], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 272. -/
def template272 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8255], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 273. -/
def template273 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8495], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 274. -/
def template274 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8511], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 275. -/
def template275 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10287], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 276. -/
def template276 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10303], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 277. -/
def template277 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10543], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 278. -/
def template278 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10559], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 279. -/
def template279 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31], #[0, 0, 0, 1, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 280. -/
def template280 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16431], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 281. -/
def template281 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16447], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 282. -/
def template282 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16687], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 283. -/
def template283 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16703], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 284. -/
def template284 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18479], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 285. -/
def template285 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18495], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 286. -/
def template286 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18735], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 287. -/
def template287 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18751], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 288. -/
def template288 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24623], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 289. -/
def template289 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24639], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 290. -/
def template290 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24879], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 291. -/
def template291 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24895], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 292. -/
def template292 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26671], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 293. -/
def template293 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26687], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 294. -/
def template294 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26927], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 295. -/
def template295 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26943], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 296. -/
def template296 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [196687, 1245263], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 297. -/
def template297 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 71).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8239], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 298. -/
def template298 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [196719, 1245295], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 299. -/
def template299 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197711, 1246287], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 300. -/
def template300 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197743, 1246319], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 301. -/
def template301 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213071, 1261647], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 302. -/
def template302 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213103, 1261679], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 303. -/
def template303 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214095, 1262671], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 304. -/
def template304 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214127, 1262703], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 305. -/
def template305 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [589903, 1638479], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 306. -/
def template306 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 136).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8239], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 307. -/
def template307 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [589935, 1638511], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 308. -/
def template308 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590927, 1639503], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 309. -/
def template309 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590959, 1639535], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 310. -/
def template310 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606287, 1654863], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 311. -/
def template311 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606319, 1654895], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 312. -/
def template312 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607311, 1655887], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 313. -/
def template313 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607343, 1655919], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 314. -/
def template314 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [720975, 1769551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 315. -/
def template315 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721007, 1769583], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 316. -/
def template316 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721999, 1770575], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 317. -/
def template317 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722031, 1770607], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 318. -/
def template318 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737359, 1785935], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 319. -/
def template319 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737391, 1785967], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 320. -/
def template320 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738383, 1786959], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 321. -/
def template321 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738415, 1786991], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 322. -/
def template322 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [196735, 1245311], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 323. -/
def template323 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197727, 1246303], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 324. -/
def template324 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197759, 1246335], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 325. -/
def template325 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213087, 1261663], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 326. -/
def template326 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213119, 1261695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 327. -/
def template327 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214111, 1262687], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 328. -/
def template328 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214143, 1262719], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 329. -/
def template329 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [589951, 1638527], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 330. -/
def template330 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590943, 1639519], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 331. -/
def template331 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590975, 1639551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 332. -/
def template332 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606303, 1654879], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 333. -/
def template333 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606335, 1654911], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 334. -/
def template334 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607327, 1655903], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 335. -/
def template335 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607359, 1655935], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 336. -/
def template336 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [720991, 1769567], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 337. -/
def template337 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721023, 1769599], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 338. -/
def template338 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722015, 1770591], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 339. -/
def template339 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722047, 1770623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 340. -/
def template340 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737375, 1785951], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 341. -/
def template341 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737407, 1785983], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 342. -/
def template342 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738399, 1786975], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 343. -/
def template343 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738431, 1787007], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 344. -/
def template344 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [198223, 1246799], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 345. -/
def template345 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [198255, 1246831], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 346. -/
def template346 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213583, 1262159], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 347. -/
def template347 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213615, 1262191], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 348. -/
def template348 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214607, 1263183], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 349. -/
def template349 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214639, 1263215], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 350. -/
def template350 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591439, 1640015], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 351. -/
def template351 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591471, 1640047], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 352. -/
def template352 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606799, 1655375], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 353. -/
def template353 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606831, 1655407], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 354. -/
def template354 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607823, 1656399], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 355. -/
def template355 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607855, 1656431], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 356. -/
def template356 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721487, 1770063], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 357. -/
def template357 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721519, 1770095], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 358. -/
def template358 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722511, 1771087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 359. -/
def template359 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722543, 1771119], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 360. -/
def template360 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737871, 1786447], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 361. -/
def template361 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737903, 1786479], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 362. -/
def template362 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738895, 1787471], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 363. -/
def template363 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738927, 1787503], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 364. -/
def template364 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [198271, 1246847], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 365. -/
def template365 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213631, 1262207], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 366. -/
def template366 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214623, 1263199], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 367. -/
def template367 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214655, 1263231], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 368. -/
def template368 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591487, 1640063], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 369. -/
def template369 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606847, 1655423], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 370. -/
def template370 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607839, 1656415], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 371. -/
def template371 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607871, 1656447], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 372. -/
def template372 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721503, 1770079], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 373. -/
def template373 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721535, 1770111], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 374. -/
def template374 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722527, 1771103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 375. -/
def template375 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722559, 1771135], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 376. -/
def template376 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737887, 1786463], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 377. -/
def template377 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737919, 1786495], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 378. -/
def template378 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738911, 1787487], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 379. -/
def template379 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738943, 1787519], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 380. -/
def template380 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222799, 1271375], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 381. -/
def template381 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222831, 1271407], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 382. -/
def template382 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [616015, 1664591], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 383. -/
def template383 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [616047, 1664623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 384. -/
def template384 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729679, 1778255], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 385. -/
def template385 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729711, 1778287], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 386. -/
def template386 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730703, 1779279], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 387. -/
def template387 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730735, 1779311], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 388. -/
def template388 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746063, 1794639], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 389. -/
def template389 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746095, 1794671], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 390. -/
def template390 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747087, 1795663], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 391. -/
def template391 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747119, 1795695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 392. -/
def template392 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222847, 1271423], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 393. -/
def template393 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [616063, 1664639], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 394. -/
def template394 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729695, 1778271], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 395. -/
def template395 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729727, 1778303], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 396. -/
def template396 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730719, 1779295], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 397. -/
def template397 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730751, 1779327], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 398. -/
def template398 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746079, 1794655], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 399. -/
def template399 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746111, 1794687], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 400. -/
def template400 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747103, 1795679], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 401. -/
def template401 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747135, 1795711], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 402. -/
def template402 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [983119, 2031695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 403. -/
def template403 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [983151, 2031727], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 404. -/
def template404 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984143, 2032719], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 405. -/
def template405 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984175, 2032751], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 406. -/
def template406 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999503, 2048079], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 407. -/
def template407 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999535, 2048111], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 408. -/
def template408 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000527, 2049103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 409. -/
def template409 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000559, 2049135], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 410. -/
def template410 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999519, 2048095], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 411. -/
def template411 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999551, 2048127], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block316.ByShape
