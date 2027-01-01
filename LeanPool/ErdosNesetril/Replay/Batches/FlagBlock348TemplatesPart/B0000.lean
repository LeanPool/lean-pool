/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block348.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0000


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 0. -/
def template0 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 0).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 8).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 9).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1759], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 25).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 26).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 42).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2015], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3791], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3807], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4047], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4063], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 101).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9935], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 117).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9951], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10191], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10207], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11983], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11999], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12239], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12255], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26319], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26335], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26575], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26591], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28367], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28383], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28623], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28639], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20175], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20191], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20431], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20447], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0001


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 8).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 9).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1759], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 25).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 26).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 36. -/
def template36 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 42).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2015], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 37. -/
def template37 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[1, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 38. -/
def template38 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3791], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 39. -/
def template39 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3807], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 40. -/
def template40 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4047], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 41. -/
def template41 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4063], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 42. -/
def template42 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[1, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 43. -/
def template43 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 101).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9935], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 44. -/
def template44 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 117).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9951], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 45. -/
def template45 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10191], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 46. -/
def template46 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10207], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 47. -/
def template47 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11983], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 48. -/
def template48 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11999], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 49. -/
def template49 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12239], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 50. -/
def template50 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12255], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 51. -/
def template51 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26319], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 52. -/
def template52 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26335], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 53. -/
def template53 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26575], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 54. -/
def template54 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26591], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 55. -/
def template55 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28367], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 56. -/
def template56 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28383], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 57. -/
def template57 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28623], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 58. -/
def template58 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 8).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28639], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 59. -/
def template59 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 9).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [6591, 1055167], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 60. -/
def template60 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1759], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 61. -/
def template61 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 25).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1759], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 62. -/
def template62 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 26).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [7583, 1056159], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 63. -/
def template63 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 42).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [7615, 1056191], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0001
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0002


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 64. -/
def template64 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1759], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 65. -/
def template65 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [22943, 1071519], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 66. -/
def template66 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [22975, 1071551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 67. -/
def template67 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [23967, 1072543], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 68. -/
def template68 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [23999, 1072575], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 69. -/
def template69 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1759], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 70. -/
def template70 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 101).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [137631, 1186207], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 71. -/
def template71 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 117).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [137663, 1186239], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 72. -/
def template72 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [138655, 1187231], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 73. -/
def template73 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [138687, 1187263], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 74. -/
def template74 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [154015, 1202591], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 75. -/
def template75 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [154047, 1202623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 76. -/
def template76 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155039, 1203615], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 77. -/
def template77 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155071, 1203647], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 78. -/
def template78 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [661919, 1710495], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 79. -/
def template79 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [661951, 1710527], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 80. -/
def template80 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [662943, 1711519], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 81. -/
def template81 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [662975, 1711551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 82. -/
def template82 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [678303, 1726879], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 83. -/
def template83 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [678335, 1726911], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 84. -/
def template84 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [679327, 1727903], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 85. -/
def template85 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 9).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [679359, 1727935], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 86. -/
def template86 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20175], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 87. -/
def template87 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20191], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 88. -/
def template88 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20431], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 89. -/
def template89 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20447], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 90. -/
def template90 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 18).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [547231, 1595807], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 91. -/
def template91 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 18).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [547263, 1595839], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 92. -/
def template92 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 18).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [548255, 1596831], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 93. -/
def template93 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 18).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [548287, 1596863], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 94. -/
def template94 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 25).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 95. -/
def template95 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 26).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0002
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0003


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 96. -/
def template96 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 42).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2015], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 97. -/
def template97 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 1, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 98. -/
def template98 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3791], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 99. -/
def template99 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3807], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 100. -/
def template100 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4047], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 101. -/
def template101 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4063], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 102. -/
def template102 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 1, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 103. -/
def template103 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 101).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9935], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 104. -/
def template104 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 117).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9951], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 105. -/
def template105 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10191], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 106. -/
def template106 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10207], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 107. -/
def template107 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11983], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 108. -/
def template108 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11999], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 109. -/
def template109 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12239], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 110. -/
def template110 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12255], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 111. -/
def template111 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26319], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 112. -/
def template112 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26335], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 113. -/
def template113 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26575], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 114. -/
def template114 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26591], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 115. -/
def template115 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28367], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 116. -/
def template116 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28383], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 117. -/
def template117 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28623], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 118. -/
def template118 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 25).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [28639], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 119. -/
def template119 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 26).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [8079, 1056655], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 120. -/
def template120 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 121. -/
def template121 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 42).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [8111, 1056687], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 122. -/
def template122 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 123. -/
def template123 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [23439, 1072015], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 124. -/
def template124 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [23471, 1072047], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 125. -/
def template125 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24463, 1073039], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 126. -/
def template126 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24495, 1073071], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 127. -/
def template127 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0003
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0004


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 128. -/
def template128 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 101).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [138127, 1186703], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 129. -/
def template129 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 117).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [138159, 1186735], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 130. -/
def template130 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139151, 1187727], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 131. -/
def template131 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139183, 1187759], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 132. -/
def template132 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [154511, 1203087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 133. -/
def template133 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [154543, 1203119], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 134. -/
def template134 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155535, 1204111], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 135. -/
def template135 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155567, 1204143], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 136. -/
def template136 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [662415, 1710991], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 137. -/
def template137 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [662447, 1711023], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 138. -/
def template138 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663439, 1712015], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 139. -/
def template139 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663471, 1712047], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 140. -/
def template140 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [678799, 1727375], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 141. -/
def template141 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [678831, 1727407], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 142. -/
def template142 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [679823, 1728399], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 143. -/
def template143 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 26).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [679855, 1728431], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 144. -/
def template144 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 193).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18127], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 145. -/
def template145 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 194).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [495], #[0, 1, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 146. -/
def template146 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 209).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18143], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 147. -/
def template147 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 219).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18383], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 148. -/
def template148 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18399], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 149. -/
def template149 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20175], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 150. -/
def template150 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20191], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 151. -/
def template151 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20431], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 152. -/
def template152 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [20447], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 153. -/
def template153 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 195).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [531343, 1579919], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 154. -/
def template154 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 200).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1999], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 155. -/
def template155 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 209).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [531375, 1579951], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 156. -/
def template156 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 219).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532367, 1580943], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 157. -/
def template157 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532399, 1580975], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 158. -/
def template158 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [547727, 1596303], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 159. -/
def template159 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [547759, 1596335], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0004
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0005


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 160. -/
def template160 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [548751, 1597327], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 161. -/
def template161 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 30).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [548783, 1597359], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 162. -/
def template162 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 42).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [8127, 1056703], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 163. -/
def template163 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [23487, 1072063], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 164. -/
def template164 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24479, 1073055], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 165. -/
def template165 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24511, 1073087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 166. -/
def template166 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 117).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [138175, 1186751], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 167. -/
def template167 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139167, 1187743], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 168. -/
def template168 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139199, 1187775], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 169. -/
def template169 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [154527, 1203103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 170. -/
def template170 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [154559, 1203135], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 171. -/
def template171 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155551, 1204127], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 172. -/
def template172 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155583, 1204159], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 173. -/
def template173 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [662431, 1711007], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 174. -/
def template174 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [662463, 1711039], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 175. -/
def template175 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663455, 1712031], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 176. -/
def template176 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663487, 1712063], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 177. -/
def template177 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [678815, 1727391], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 178. -/
def template178 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [678847, 1727423], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 179. -/
def template179 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [679839, 1728415], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 180. -/
def template180 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 42).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [679871, 1728447], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 181. -/
def template181 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 210).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [531391, 1579967], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 182. -/
def template182 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 219).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532383, 1580959], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 183. -/
def template183 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532415, 1580991], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 184. -/
def template184 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [547743, 1596319], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 185. -/
def template185 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [547775, 1596351], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 186. -/
def template186 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [548767, 1597343], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 187. -/
def template187 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 44).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [548799, 1597375], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 188. -/
def template188 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [32655, 1081231], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 189. -/
def template189 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [32687, 1081263], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 190. -/
def template190 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147343, 1195919], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 191. -/
def template191 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147375, 1195951], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0005
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0006


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 192. -/
def template192 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [162703, 1211279], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 193. -/
def template193 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [162735, 1211311], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 194. -/
def template194 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [163727, 1212303], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 195. -/
def template195 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [163759, 1212335], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 196. -/
def template196 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 284).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [670607, 1719183], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 197. -/
def template197 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [670639, 1719215], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 198. -/
def template198 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671631, 1720207], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 199. -/
def template199 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671663, 1720239], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 200. -/
def template200 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [686991, 1735567], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 201. -/
def template201 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [687023, 1735599], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 202. -/
def template202 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [688015, 1736591], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 203. -/
def template203 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 79).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [688047, 1736623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 204. -/
def template204 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 81).val]
  right := block.flags[(blockIndex 219).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [540559, 1589135], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 205. -/
def template205 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 81).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [540591, 1589167], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 206. -/
def template206 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 81).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [556943, 1605519], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 207. -/
def template207 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 81).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [556975, 1605551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 208. -/
def template208 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 83).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [555919, 1604495], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 209. -/
def template209 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 83).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [555951, 1604527], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 210. -/
def template210 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 89).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [32703, 1081279], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 211. -/
def template211 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147359, 1195935], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 212. -/
def template212 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147391, 1195967], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 213. -/
def template213 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [162719, 1211295], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 214. -/
def template214 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [162751, 1211327], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 215. -/
def template215 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [163743, 1212319], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 216. -/
def template216 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [163775, 1212351], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 217. -/
def template217 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 294).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [670655, 1719231], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 218. -/
def template218 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671647, 1720223], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 219. -/
def template219 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671679, 1720255], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 220. -/
def template220 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [687007, 1735583], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 221. -/
def template221 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [687039, 1735615], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 222. -/
def template222 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [688031, 1736607], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 223. -/
def template223 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 89).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [688063, 1736639], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0006
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0007


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 224. -/
def template224 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 91).val]
  right := block.flags[(blockIndex 219).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [540575, 1589151], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 225. -/
def template225 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 91).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [540607, 1589183], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 226. -/
def template226 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 91).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [556959, 1605535], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 227. -/
def template227 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 91).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [556991, 1605567], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 228. -/
def template228 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 94).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [555935, 1604511], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 229. -/
def template229 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 94).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [555967, 1604543], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 230. -/
def template230 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 127).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [204687, 1253263], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 231. -/
def template231 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [204719, 1253295], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 232. -/
def template232 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 148).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [220047, 1268623], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 233. -/
def template233 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [220079, 1268655], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 234. -/
def template234 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221071, 1269647], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 235. -/
def template235 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221103, 1269679], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 236. -/
def template236 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 219).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [597903, 1646479], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 237. -/
def template237 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [597935, 1646511], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 238. -/
def template238 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 240).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [613263, 1661839], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 239. -/
def template239 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [613295, 1661871], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 240. -/
def template240 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614287, 1662863], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 241. -/
def template241 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614319, 1662895], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 242. -/
def template242 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [728975, 1777551], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 243. -/
def template243 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729007, 1777583], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 244. -/
def template244 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [744335, 1792911], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 245. -/
def template245 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [744367, 1792943], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 246. -/
def template246 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745359, 1793935], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 247. -/
def template247 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 127).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745391, 1793967], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 248. -/
def template248 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 137).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [204735, 1253311], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 249. -/
def template249 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 158).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [220095, 1268671], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 250. -/
def template250 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221087, 1269663], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 251. -/
def template251 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221119, 1269695], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 252. -/
def template252 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [597951, 1646527], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 253. -/
def template253 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 250).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [613311, 1661887], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 254. -/
def template254 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614303, 1662879], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 255. -/
def template255 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614335, 1662911], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0007
end

section
namespace EN.Certificate.ReplayFlagActions.Block348.Templates.Part0008


open EN.Certificate.ReplayGluingRows.Block348

/-- The checked flag adjacency template for flag position 256. -/
def template256 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [728991, 1777567], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 257. -/
def template257 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729023, 1777599], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 258. -/
def template258 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [744351, 1792927], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 259. -/
def template259 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [744383, 1792959], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 260. -/
def template260 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745375, 1793951], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 261. -/
def template261 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 137).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745407, 1793983], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 262. -/
def template262 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 169).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [229263, 1277839], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 263. -/
def template263 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [229295, 1277871], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 264. -/
def template264 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 261).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [622479, 1671055], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 265. -/
def template265 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [622511, 1671087], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 266. -/
def template266 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 305).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737167, 1785743], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 267. -/
def template267 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737199, 1785775], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 268. -/
def template268 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 328).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [752527, 1801103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 269. -/
def template269 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [752559, 1801135], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 270. -/
def template270 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [753551, 1802127], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 271. -/
def template271 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 169).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [753583, 1802159], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 272. -/
def template272 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 180).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [229311, 1277887], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 273. -/
def template273 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 180).val]
  right := block.flags[(blockIndex 272).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [622527, 1671103], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 274. -/
def template274 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 180).val]
  right := block.flags[(blockIndex 316).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737215, 1785791], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 275. -/
def template275 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 180).val]
  right := block.flags[(blockIndex 339).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [752575, 1801151], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 276. -/
def template276 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 180).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [753567, 1802143], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 277. -/
def template277 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 180).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [753599, 1802175], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 278. -/
def template278 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 351).val]
  right := block.flags[(blockIndex 351).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1015695, 2064271], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 279. -/
def template279 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 351).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1015727, 2064303], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 280. -/
def template280 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 363).val]
  right := block.flags[(blockIndex 363).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1015743, 2064319], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block348.Templates.Part0008
end
