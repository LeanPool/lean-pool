/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block326.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block335.FlagMarks.Part000


open EN.Certificate.ReplayGluingRows.Block335

/-- The checked distinguished edge placements for flag position 0. -/
def mark0 : CheckedGluingMark root block.flags[(blockIndex 0).val] where
  cachedShape := (0, 185, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 1. -/
def mark1 : CheckedGluingMark root block.flags[(blockIndex 1).val] where
  cachedShape := (0, 185, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 2. -/
def mark2 : CheckedGluingMark root block.flags[(blockIndex 2).val] where
  cachedShape := (0, 185, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 3. -/
def mark3 : CheckedGluingMark root block.flags[(blockIndex 3).val] where
  cachedShape := (1, 633, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 4. -/
def mark4 : CheckedGluingMark root block.flags[(blockIndex 4).val] where
  cachedShape := (1, 633, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 5. -/
def mark5 : CheckedGluingMark root block.flags[(blockIndex 5).val] where
  cachedShape := (1, 633, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 6. -/
def mark6 : CheckedGluingMark root block.flags[(blockIndex 6).val] where
  cachedShape := (1, 873, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 7. -/
def mark7 : CheckedGluingMark root block.flags[(blockIndex 7).val] where
  cachedShape := (1, 873, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 8. -/
def mark8 : CheckedGluingMark root block.flags[(blockIndex 8).val] where
  cachedShape := (1, 873, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 9. -/
def mark9 : CheckedGluingMark root block.flags[(blockIndex 9).val] where
  cachedShape := (1, 873, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 10. -/
def mark10 : CheckedGluingMark root block.flags[(blockIndex 10).val] where
  cachedShape := (1, 873, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 11. -/
def mark11 : CheckedGluingMark root block.flags[(blockIndex 11).val] where
  cachedShape := (1, 873, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 12. -/
def mark12 : CheckedGluingMark root block.flags[(blockIndex 12).val] where
  cachedShape := (1, 873, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 13. -/
def mark13 : CheckedGluingMark root block.flags[(blockIndex 13).val] where
  cachedShape := (1, 2665, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 14. -/
def mark14 : CheckedGluingMark root block.flags[(blockIndex 14).val] where
  cachedShape := (1, 2665, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 15. -/
def mark15 : CheckedGluingMark root block.flags[(blockIndex 15).val] where
  cachedShape := (1, 2665, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 16. -/
def mark16 : CheckedGluingMark root block.flags[(blockIndex 16).val] where
  cachedShape := (1, 2665, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 17. -/
def mark17 : CheckedGluingMark root block.flags[(blockIndex 17).val] where
  cachedShape := (1, 2665, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 18. -/
def mark18 : CheckedGluingMark root block.flags[(blockIndex 18).val] where
  cachedShape := (1, 2665, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 19. -/
def mark19 : CheckedGluingMark root block.flags[(blockIndex 19).val] where
  cachedShape := (1, 2665, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 20. -/
def mark20 : CheckedGluingMark root block.flags[(blockIndex 20).val] where
  cachedShape := (1, 2921, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 21. -/
def mark21 : CheckedGluingMark root block.flags[(blockIndex 21).val] where
  cachedShape := (1, 2921, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 22. -/
def mark22 : CheckedGluingMark root block.flags[(blockIndex 22).val] where
  cachedShape := (1, 2921, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 23. -/
def mark23 : CheckedGluingMark root block.flags[(blockIndex 23).val] where
  cachedShape := (1, 2921, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block335.FlagMarks.Part000
end

section
namespace EN.Certificate.ReplayFlagActions.Block335.FlagMarks.Part001


open EN.Certificate.ReplayGluingRows.Block335

/-- The checked distinguished edge placements for flag position 24. -/
def mark24 : CheckedGluingMark root block.flags[(blockIndex 24).val] where
  cachedShape := (1, 2921, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 25. -/
def mark25 : CheckedGluingMark root block.flags[(blockIndex 25).val] where
  cachedShape := (1, 8809, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 26. -/
def mark26 : CheckedGluingMark root block.flags[(blockIndex 26).val] where
  cachedShape := (1, 8809, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 27. -/
def mark27 : CheckedGluingMark root block.flags[(blockIndex 27).val] where
  cachedShape := (1, 8809, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 28. -/
def mark28 : CheckedGluingMark root block.flags[(blockIndex 28).val] where
  cachedShape := (1, 8809, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 29. -/
def mark29 : CheckedGluingMark root block.flags[(blockIndex 29).val] where
  cachedShape := (1, 8809, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 30. -/
def mark30 : CheckedGluingMark root block.flags[(blockIndex 30).val] where
  cachedShape := (1, 8809, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 31. -/
def mark31 : CheckedGluingMark root block.flags[(blockIndex 31).val] where
  cachedShape := (1, 8809, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 32. -/
def mark32 : CheckedGluingMark root block.flags[(blockIndex 32).val] where
  cachedShape := (1, 9065, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 33. -/
def mark33 : CheckedGluingMark root block.flags[(blockIndex 33).val] where
  cachedShape := (1, 9065, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 34. -/
def mark34 : CheckedGluingMark root block.flags[(blockIndex 34).val] where
  cachedShape := (1, 9065, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 35. -/
def mark35 : CheckedGluingMark root block.flags[(blockIndex 35).val] where
  cachedShape := (1, 9065, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 36. -/
def mark36 : CheckedGluingMark root block.flags[(blockIndex 36).val] where
  cachedShape := (1, 9065, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 37. -/
def mark37 : CheckedGluingMark root block.flags[(blockIndex 37).val] where
  cachedShape := (1, 10857, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 38. -/
def mark38 : CheckedGluingMark root block.flags[(blockIndex 38).val] where
  cachedShape := (1, 10857, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 39. -/
def mark39 : CheckedGluingMark root block.flags[(blockIndex 39).val] where
  cachedShape := (1, 10857, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 40. -/
def mark40 : CheckedGluingMark root block.flags[(blockIndex 40).val] where
  cachedShape := (1, 10857, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 41. -/
def mark41 : CheckedGluingMark root block.flags[(blockIndex 41).val] where
  cachedShape := (1, 10857, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 42. -/
def mark42 : CheckedGluingMark root block.flags[(blockIndex 42).val] where
  cachedShape := (1, 11113, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 43. -/
def mark43 : CheckedGluingMark root block.flags[(blockIndex 43).val] where
  cachedShape := (1, 11113, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 44. -/
def mark44 : CheckedGluingMark root block.flags[(blockIndex 44).val] where
  cachedShape := (1, 11113, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 45. -/
def mark45 : CheckedGluingMark root block.flags[(blockIndex 45).val] where
  cachedShape := (1, 11113, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 46. -/
def mark46 : CheckedGluingMark root block.flags[(blockIndex 46).val] where
  cachedShape := (1, 11113, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 47. -/
def mark47 : CheckedGluingMark root block.flags[(blockIndex 47).val] where
  cachedShape := (1, 11113, 46)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (2, 3)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block335.FlagMarks.Part001
end

section
namespace EN.Certificate.ReplayFlagActions.Block335.FlagMarks.Part002


open EN.Certificate.ReplayGluingRows.Block335

/-- The checked distinguished edge placements for flag position 48. -/
def mark48 : CheckedGluingMark root block.flags[(blockIndex 48).val] where
  cachedShape := (1, 17001, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 1)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 49. -/
def mark49 : CheckedGluingMark root block.flags[(blockIndex 49).val] where
  cachedShape := (1, 17001, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (0, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 50. -/
def mark50 : CheckedGluingMark root block.flags[(blockIndex 50).val] where
  cachedShape := (1, 17001, 14)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 0, (1, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block335.FlagMarks.Part002
end
