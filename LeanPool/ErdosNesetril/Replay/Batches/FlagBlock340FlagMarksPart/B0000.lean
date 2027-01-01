/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block340.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 0. -/
def mark0 : CheckedGluingMark root block.flags[(blockIndex 0).val] where
  cachedShape := (0, 191, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 1. -/
def mark1 : CheckedGluingMark root block.flags[(blockIndex 1).val] where
  cachedShape := (0, 191, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 3. -/
def mark3 : CheckedGluingMark root block.flags[(blockIndex 3).val] where
  cachedShape := (0, 191, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 4. -/
def mark4 : CheckedGluingMark root block.flags[(blockIndex 4).val] where
  cachedShape := (0, 191, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 5. -/
def mark5 : CheckedGluingMark root block.flags[(blockIndex 5).val] where
  cachedShape := (0, 191, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 6. -/
def mark6 : CheckedGluingMark root block.flags[(blockIndex 6).val] where
  cachedShape := (1, 639, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 7. -/
def mark7 : CheckedGluingMark root block.flags[(blockIndex 7).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 8. -/
def mark8 : CheckedGluingMark root block.flags[(blockIndex 8).val] where
  cachedShape := (1, 639, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 9. -/
def mark9 : CheckedGluingMark root block.flags[(blockIndex 9).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 10. -/
def mark10 : CheckedGluingMark root block.flags[(blockIndex 10).val] where
  cachedShape := (1, 639, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 11. -/
def mark11 : CheckedGluingMark root block.flags[(blockIndex 11).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 12. -/
def mark12 : CheckedGluingMark root block.flags[(blockIndex 12).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 13. -/
def mark13 : CheckedGluingMark root block.flags[(blockIndex 13).val] where
  cachedShape := (1, 639, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 14. -/
def mark14 : CheckedGluingMark root block.flags[(blockIndex 14).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 15. -/
def mark15 : CheckedGluingMark root block.flags[(blockIndex 15).val] where
  cachedShape := (1, 639, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 16. -/
def mark16 : CheckedGluingMark root block.flags[(blockIndex 16).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 17. -/
def mark17 : CheckedGluingMark root block.flags[(blockIndex 17).val] where
  cachedShape := (1, 639, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 18. -/
def mark18 : CheckedGluingMark root block.flags[(blockIndex 18).val] where
  cachedShape := (1, 639, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 19. -/
def mark19 : CheckedGluingMark root block.flags[(blockIndex 19).val] where
  cachedShape := (1, 879, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 20. -/
def mark20 : CheckedGluingMark root block.flags[(blockIndex 20).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 21. -/
def mark21 : CheckedGluingMark root block.flags[(blockIndex 21).val] where
  cachedShape := (1, 879, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 22. -/
def mark22 : CheckedGluingMark root block.flags[(blockIndex 22).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 23. -/
def mark23 : CheckedGluingMark root block.flags[(blockIndex 23).val] where
  cachedShape := (1, 879, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 3)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part000
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 24. -/
def mark24 : CheckedGluingMark root block.flags[(blockIndex 24).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 25. -/
def mark25 : CheckedGluingMark root block.flags[(blockIndex 25).val] where
  cachedShape := (1, 879, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 26. -/
def mark26 : CheckedGluingMark root block.flags[(blockIndex 26).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 27. -/
def mark27 : CheckedGluingMark root block.flags[(blockIndex 27).val] where
  cachedShape := (1, 879, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 28. -/
def mark28 : CheckedGluingMark root block.flags[(blockIndex 28).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 29. -/
def mark29 : CheckedGluingMark root block.flags[(blockIndex 29).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 30. -/
def mark30 : CheckedGluingMark root block.flags[(blockIndex 30).val] where
  cachedShape := (1, 879, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 31. -/
def mark31 : CheckedGluingMark root block.flags[(blockIndex 31).val] where
  cachedShape := (1, 879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 32. -/
def mark32 : CheckedGluingMark root block.flags[(blockIndex 32).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 33. -/
def mark33 : CheckedGluingMark root block.flags[(blockIndex 33).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 34. -/
def mark34 : CheckedGluingMark root block.flags[(blockIndex 34).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 35. -/
def mark35 : CheckedGluingMark root block.flags[(blockIndex 35).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 36. -/
def mark36 : CheckedGluingMark root block.flags[(blockIndex 36).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 37. -/
def mark37 : CheckedGluingMark root block.flags[(blockIndex 37).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 38. -/
def mark38 : CheckedGluingMark root block.flags[(blockIndex 38).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 39. -/
def mark39 : CheckedGluingMark root block.flags[(blockIndex 39).val] where
  cachedShape := (1, 895, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 40. -/
def mark40 : CheckedGluingMark root block.flags[(blockIndex 40).val] where
  cachedShape := (1, 2671, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 41. -/
def mark41 : CheckedGluingMark root block.flags[(blockIndex 41).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 42. -/
def mark42 : CheckedGluingMark root block.flags[(blockIndex 42).val] where
  cachedShape := (1, 2671, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 43. -/
def mark43 : CheckedGluingMark root block.flags[(blockIndex 43).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 44. -/
def mark44 : CheckedGluingMark root block.flags[(blockIndex 44).val] where
  cachedShape := (1, 2671, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 45. -/
def mark45 : CheckedGluingMark root block.flags[(blockIndex 45).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 46. -/
def mark46 : CheckedGluingMark root block.flags[(blockIndex 46).val] where
  cachedShape := (1, 2671, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 47. -/
def mark47 : CheckedGluingMark root block.flags[(blockIndex 47).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part001
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 48. -/
def mark48 : CheckedGluingMark root block.flags[(blockIndex 48).val] where
  cachedShape := (1, 2671, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 49. -/
def mark49 : CheckedGluingMark root block.flags[(blockIndex 49).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 50. -/
def mark50 : CheckedGluingMark root block.flags[(blockIndex 50).val] where
  cachedShape := (1, 2671, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 51. -/
def mark51 : CheckedGluingMark root block.flags[(blockIndex 51).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 52. -/
def mark52 : CheckedGluingMark root block.flags[(blockIndex 52).val] where
  cachedShape := (1, 2671, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 53. -/
def mark53 : CheckedGluingMark root block.flags[(blockIndex 53).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 54. -/
def mark54 : CheckedGluingMark root block.flags[(blockIndex 54).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 55. -/
def mark55 : CheckedGluingMark root block.flags[(blockIndex 55).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 56. -/
def mark56 : CheckedGluingMark root block.flags[(blockIndex 56).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 57. -/
def mark57 : CheckedGluingMark root block.flags[(blockIndex 57).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 58. -/
def mark58 : CheckedGluingMark root block.flags[(blockIndex 58).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 59. -/
def mark59 : CheckedGluingMark root block.flags[(blockIndex 59).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 60. -/
def mark60 : CheckedGluingMark root block.flags[(blockIndex 60).val] where
  cachedShape := (1, 2687, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 61. -/
def mark61 : CheckedGluingMark root block.flags[(blockIndex 61).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 62. -/
def mark62 : CheckedGluingMark root block.flags[(blockIndex 62).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 63. -/
def mark63 : CheckedGluingMark root block.flags[(blockIndex 63).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 64. -/
def mark64 : CheckedGluingMark root block.flags[(blockIndex 64).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 65. -/
def mark65 : CheckedGluingMark root block.flags[(blockIndex 65).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 66. -/
def mark66 : CheckedGluingMark root block.flags[(blockIndex 66).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 67. -/
def mark67 : CheckedGluingMark root block.flags[(blockIndex 67).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 68. -/
def mark68 : CheckedGluingMark root block.flags[(blockIndex 68).val] where
  cachedShape := (1, 2927, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 69. -/
def mark69 : CheckedGluingMark root block.flags[(blockIndex 69).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 70. -/
def mark70 : CheckedGluingMark root block.flags[(blockIndex 70).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 71. -/
def mark71 : CheckedGluingMark root block.flags[(blockIndex 71).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part002
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 72. -/
def mark72 : CheckedGluingMark root block.flags[(blockIndex 72).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 73. -/
def mark73 : CheckedGluingMark root block.flags[(blockIndex 73).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 74. -/
def mark74 : CheckedGluingMark root block.flags[(blockIndex 74).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 75. -/
def mark75 : CheckedGluingMark root block.flags[(blockIndex 75).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 76. -/
def mark76 : CheckedGluingMark root block.flags[(blockIndex 76).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 77. -/
def mark77 : CheckedGluingMark root block.flags[(blockIndex 77).val] where
  cachedShape := (1, 2943, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 78. -/
def mark78 : CheckedGluingMark root block.flags[(blockIndex 78).val] where
  cachedShape := (1, 8815, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 79. -/
def mark79 : CheckedGluingMark root block.flags[(blockIndex 79).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 80. -/
def mark80 : CheckedGluingMark root block.flags[(blockIndex 80).val] where
  cachedShape := (1, 8815, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 81. -/
def mark81 : CheckedGluingMark root block.flags[(blockIndex 81).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 82. -/
def mark82 : CheckedGluingMark root block.flags[(blockIndex 82).val] where
  cachedShape := (1, 8815, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 83. -/
def mark83 : CheckedGluingMark root block.flags[(blockIndex 83).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 84. -/
def mark84 : CheckedGluingMark root block.flags[(blockIndex 84).val] where
  cachedShape := (1, 8815, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 85. -/
def mark85 : CheckedGluingMark root block.flags[(blockIndex 85).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 86. -/
def mark86 : CheckedGluingMark root block.flags[(blockIndex 86).val] where
  cachedShape := (1, 8815, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 87. -/
def mark87 : CheckedGluingMark root block.flags[(blockIndex 87).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 88. -/
def mark88 : CheckedGluingMark root block.flags[(blockIndex 88).val] where
  cachedShape := (1, 8815, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 89. -/
def mark89 : CheckedGluingMark root block.flags[(blockIndex 89).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 90. -/
def mark90 : CheckedGluingMark root block.flags[(blockIndex 90).val] where
  cachedShape := (1, 8815, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 91. -/
def mark91 : CheckedGluingMark root block.flags[(blockIndex 91).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 92. -/
def mark92 : CheckedGluingMark root block.flags[(blockIndex 92).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 93. -/
def mark93 : CheckedGluingMark root block.flags[(blockIndex 93).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 94. -/
def mark94 : CheckedGluingMark root block.flags[(blockIndex 94).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 95. -/
def mark95 : CheckedGluingMark root block.flags[(blockIndex 95).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part003
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 96. -/
def mark96 : CheckedGluingMark root block.flags[(blockIndex 96).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 97. -/
def mark97 : CheckedGluingMark root block.flags[(blockIndex 97).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 98. -/
def mark98 : CheckedGluingMark root block.flags[(blockIndex 98).val] where
  cachedShape := (1, 8831, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 99. -/
def mark99 : CheckedGluingMark root block.flags[(blockIndex 99).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 100. -/
def mark100 : CheckedGluingMark root block.flags[(blockIndex 100).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 101. -/
def mark101 : CheckedGluingMark root block.flags[(blockIndex 101).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 102. -/
def mark102 : CheckedGluingMark root block.flags[(blockIndex 102).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 103. -/
def mark103 : CheckedGluingMark root block.flags[(blockIndex 103).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 104. -/
def mark104 : CheckedGluingMark root block.flags[(blockIndex 104).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 105. -/
def mark105 : CheckedGluingMark root block.flags[(blockIndex 105).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 106. -/
def mark106 : CheckedGluingMark root block.flags[(blockIndex 106).val] where
  cachedShape := (1, 9071, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 107. -/
def mark107 : CheckedGluingMark root block.flags[(blockIndex 107).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 108. -/
def mark108 : CheckedGluingMark root block.flags[(blockIndex 108).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 109. -/
def mark109 : CheckedGluingMark root block.flags[(blockIndex 109).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 110. -/
def mark110 : CheckedGluingMark root block.flags[(blockIndex 110).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 111. -/
def mark111 : CheckedGluingMark root block.flags[(blockIndex 111).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 112. -/
def mark112 : CheckedGluingMark root block.flags[(blockIndex 112).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 113. -/
def mark113 : CheckedGluingMark root block.flags[(blockIndex 113).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 114. -/
def mark114 : CheckedGluingMark root block.flags[(blockIndex 114).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 115. -/
def mark115 : CheckedGluingMark root block.flags[(blockIndex 115).val] where
  cachedShape := (1, 9087, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 116. -/
def mark116 : CheckedGluingMark root block.flags[(blockIndex 116).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 117. -/
def mark117 : CheckedGluingMark root block.flags[(blockIndex 117).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 118. -/
def mark118 : CheckedGluingMark root block.flags[(blockIndex 118).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 119. -/
def mark119 : CheckedGluingMark root block.flags[(blockIndex 119).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part004
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 120. -/
def mark120 : CheckedGluingMark root block.flags[(blockIndex 120).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 121. -/
def mark121 : CheckedGluingMark root block.flags[(blockIndex 121).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 122. -/
def mark122 : CheckedGluingMark root block.flags[(blockIndex 122).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 123. -/
def mark123 : CheckedGluingMark root block.flags[(blockIndex 123).val] where
  cachedShape := (1, 10863, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 124. -/
def mark124 : CheckedGluingMark root block.flags[(blockIndex 124).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 125. -/
def mark125 : CheckedGluingMark root block.flags[(blockIndex 125).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 126. -/
def mark126 : CheckedGluingMark root block.flags[(blockIndex 126).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 127. -/
def mark127 : CheckedGluingMark root block.flags[(blockIndex 127).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 128. -/
def mark128 : CheckedGluingMark root block.flags[(blockIndex 128).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 129. -/
def mark129 : CheckedGluingMark root block.flags[(blockIndex 129).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 130. -/
def mark130 : CheckedGluingMark root block.flags[(blockIndex 130).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 131. -/
def mark131 : CheckedGluingMark root block.flags[(blockIndex 131).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 132. -/
def mark132 : CheckedGluingMark root block.flags[(blockIndex 132).val] where
  cachedShape := (1, 10879, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 133. -/
def mark133 : CheckedGluingMark root block.flags[(blockIndex 133).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 134. -/
def mark134 : CheckedGluingMark root block.flags[(blockIndex 134).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 135. -/
def mark135 : CheckedGluingMark root block.flags[(blockIndex 135).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 136. -/
def mark136 : CheckedGluingMark root block.flags[(blockIndex 136).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 137. -/
def mark137 : CheckedGluingMark root block.flags[(blockIndex 137).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 138. -/
def mark138 : CheckedGluingMark root block.flags[(blockIndex 138).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 139. -/
def mark139 : CheckedGluingMark root block.flags[(blockIndex 139).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 140. -/
def mark140 : CheckedGluingMark root block.flags[(blockIndex 140).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 141. -/
def mark141 : CheckedGluingMark root block.flags[(blockIndex 141).val] where
  cachedShape := (1, 11119, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 142. -/
def mark142 : CheckedGluingMark root block.flags[(blockIndex 142).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 143. -/
def mark143 : CheckedGluingMark root block.flags[(blockIndex 143).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part005
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked distinguished edge placements for flag position 144. -/
def mark144 : CheckedGluingMark root block.flags[(blockIndex 144).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 145. -/
def mark145 : CheckedGluingMark root block.flags[(blockIndex 145).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 146. -/
def mark146 : CheckedGluingMark root block.flags[(blockIndex 146).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 147. -/
def mark147 : CheckedGluingMark root block.flags[(blockIndex 147).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 148. -/
def mark148 : CheckedGluingMark root block.flags[(blockIndex 148).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (1, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 149. -/
def mark149 : CheckedGluingMark root block.flags[(blockIndex 149).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 150. -/
def mark150 : CheckedGluingMark root block.flags[(blockIndex 150).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 151. -/
def mark151 : CheckedGluingMark root block.flags[(blockIndex 151).val] where
  cachedShape := (1, 11135, 47)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 1, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 152. -/
def mark152 : CheckedGluingMark root block.flags[(blockIndex 152).val] where
  cachedShape := (1, 17007, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 153. -/
def mark153 : CheckedGluingMark root block.flags[(blockIndex 153).val] where
  cachedShape := (1, 17007, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 154. -/
def mark154 : CheckedGluingMark root block.flags[(blockIndex 154).val] where
  cachedShape := (1, 17007, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 155. -/
def mark155 : CheckedGluingMark root block.flags[(blockIndex 155).val] where
  cachedShape := (1, 17007, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 156. -/
def mark156 : CheckedGluingMark root block.flags[(blockIndex 156).val] where
  cachedShape := (1, 17007, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 157. -/
def mark157 : CheckedGluingMark root block.flags[(blockIndex 157).val] where
  cachedShape := (1, 17007, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨4, 0, (2, 3)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.FlagMarks.Part006
end
