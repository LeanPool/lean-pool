/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block089.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplateMarks

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 92. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000 -/
section
namespace EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000


open EN.Certificate.ReplayGluingRows.Block092

/-- The checked distinguished edge placements for flag position 0. -/
def mark0 : CheckedGluingMark root block.flags[(blockIndex 0).val] where
  cachedShape := (1, 28, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 1. -/
def mark1 : CheckedGluingMark root block.flags[(blockIndex 1).val] where
  cachedShape := (1, 28, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 2. -/
def mark2 : CheckedGluingMark root block.flags[(blockIndex 2).val] where
  cachedShape := (1, 28, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 3. -/
def mark3 : CheckedGluingMark root block.flags[(blockIndex 3).val] where
  cachedShape := (1, 44, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 4. -/
def mark4 : CheckedGluingMark root block.flags[(blockIndex 4).val] where
  cachedShape := (1, 44, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 5. -/
def mark5 : CheckedGluingMark root block.flags[(blockIndex 5).val] where
  cachedShape := (1, 44, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 6. -/
def mark6 : CheckedGluingMark root block.flags[(blockIndex 6).val] where
  cachedShape := (1, 60, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 7. -/
def mark7 : CheckedGluingMark root block.flags[(blockIndex 7).val] where
  cachedShape := (1, 60, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 8. -/
def mark8 : CheckedGluingMark root block.flags[(blockIndex 8).val] where
  cachedShape := (1, 60, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 9. -/
def mark9 : CheckedGluingMark root block.flags[(blockIndex 9).val] where
  cachedShape := (1, 60, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 10. -/
def mark10 : CheckedGluingMark root block.flags[(blockIndex 10).val] where
  cachedShape := (2, 444, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 11. -/
def mark11 : CheckedGluingMark root block.flags[(blockIndex 11).val] where
  cachedShape := (2, 444, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 12. -/
def mark12 : CheckedGluingMark root block.flags[(blockIndex 12).val] where
  cachedShape := (2, 444, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 13. -/
def mark13 : CheckedGluingMark root block.flags[(blockIndex 13).val] where
  cachedShape := (2, 444, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 14. -/
def mark14 : CheckedGluingMark root block.flags[(blockIndex 14).val] where
  cachedShape := (2, 444, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (2, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 15. -/
def mark15 : CheckedGluingMark root block.flags[(blockIndex 15).val] where
  cachedShape := (2, 444, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (2, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 16. -/
def mark16 : CheckedGluingMark root block.flags[(blockIndex 16).val] where
  cachedShape := (2, 564, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 17. -/
def mark17 : CheckedGluingMark root block.flags[(blockIndex 17).val] where
  cachedShape := (2, 564, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 18. -/
def mark18 : CheckedGluingMark root block.flags[(blockIndex 18).val] where
  cachedShape := (2, 564, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 19. -/
def mark19 : CheckedGluingMark root block.flags[(blockIndex 19).val] where
  cachedShape := (2, 564, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 20. -/
def mark20 : CheckedGluingMark root block.flags[(blockIndex 20).val] where
  cachedShape := (2, 564, 15)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 1, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 21. -/
def mark21 : CheckedGluingMark root block.flags[(blockIndex 21).val] where
  cachedShape := (2, 564, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 22. -/
def mark22 : CheckedGluingMark root block.flags[(blockIndex 22).val] where
  cachedShape := (2, 564, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 23. -/
def mark23 : CheckedGluingMark root block.flags[(blockIndex 23).val] where
  cachedShape := (2, 568, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 4)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part000
end

/- EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001 -/
section
namespace EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001


open EN.Certificate.ReplayGluingRows.Block092

/-- The checked distinguished edge placements for flag position 24. -/
def mark24 : CheckedGluingMark root block.flags[(blockIndex 24).val] where
  cachedShape := (2, 568, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 25. -/
def mark25 : CheckedGluingMark root block.flags[(blockIndex 25).val] where
  cachedShape := (2, 568, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 26. -/
def mark26 : CheckedGluingMark root block.flags[(blockIndex 26).val] where
  cachedShape := (2, 568, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 27. -/
def mark27 : CheckedGluingMark root block.flags[(blockIndex 27).val] where
  cachedShape := (2, 572, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 28. -/
def mark28 : CheckedGluingMark root block.flags[(blockIndex 28).val] where
  cachedShape := (2, 572, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 29. -/
def mark29 : CheckedGluingMark root block.flags[(blockIndex 29).val] where
  cachedShape := (2, 572, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 2)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 30. -/
def mark30 : CheckedGluingMark root block.flags[(blockIndex 30).val] where
  cachedShape := (2, 572, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 31. -/
def mark31 : CheckedGluingMark root block.flags[(blockIndex 31).val] where
  cachedShape := (2, 572, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (3, 4)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 32. -/
def mark32 : CheckedGluingMark root block.flags[(blockIndex 32).val] where
  cachedShape := (2, 628, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (0, 3)⟩
  checked := by decide +kernel

/-- The checked distinguished edge placements for flag position 33. -/
def mark33 : CheckedGluingMark root block.flags[(blockIndex 33).val] where
  cachedShape := (2, 628, 31)
  shape_eq := by decide +kernel
  present := flagsPresent _
  data := ⟨3, 2, (1, 2)⟩
  checked := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block092.SharedRowsb657caa4c1b7.FlagMarks.Part001
end
