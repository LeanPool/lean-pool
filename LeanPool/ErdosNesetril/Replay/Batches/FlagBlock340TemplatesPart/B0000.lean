/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block340.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked flag adjacency template for flag position 0. -/
def template0 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 0).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 7).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 20).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 32).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [255], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 40).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 41).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [439], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [447], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [503], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [511], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [951], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [959], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1015], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1023], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [695], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 91).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [703], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [759], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [767], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 7).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 20).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 32).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [255], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 40).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 41).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [439], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [447], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [503], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [511], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [951], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.Templates.Part0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [959], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1015], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1023], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 36. -/
def template36 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 7).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [639, 17023], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 37. -/
def template37 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 13).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 38. -/
def template38 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 39. -/
def template39 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 20).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [879, 17263], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 40. -/
def template40 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 32).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [895, 17279], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 41. -/
def template41 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 40).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[1, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 42. -/
def template42 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 41).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2671, 19055], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 43. -/
def template43 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2687, 19071], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 44. -/
def template44 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2927, 19311], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 45. -/
def template45 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2943, 19327], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 46. -/
def template46 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10863, 27247], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 47. -/
def template47 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10879, 27263], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 48. -/
def template48 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11119, 27503], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 49. -/
def template49 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11135, 27519], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 50. -/
def template50 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 7).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 51. -/
def template51 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 13).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 52. -/
def template52 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 13).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [695], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 53. -/
def template53 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 13).val]
  right := block.flags[(blockIndex 91).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [703], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 54. -/
def template54 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 13).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [759], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 55. -/
def template55 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 13).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [767], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 56. -/
def template56 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [191], #[1, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 57. -/
def template57 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8815, 25199], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 58. -/
def template58 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 91).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8831, 25215], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 59. -/
def template59 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9071, 25455], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 60. -/
def template60 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9087, 25471], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 61. -/
def template61 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 2, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 62. -/
def template62 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 20).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 63. -/
def template63 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 32).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [255], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.Templates.Part0001
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked flag adjacency template for flag position 64. -/
def template64 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 40).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 1, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 65. -/
def template65 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 41).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [439], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 66. -/
def template66 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [447], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 67. -/
def template67 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [503], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 68. -/
def template68 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [511], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 69. -/
def template69 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [951], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 70. -/
def template70 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [959], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 71. -/
def template71 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1015], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 72. -/
def template72 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1023], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 73. -/
def template73 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 74. -/
def template74 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 20).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [999, 17383], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 75. -/
def template75 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 21).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 76. -/
def template76 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 32).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1015, 17399], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 77. -/
def template77 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 40).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[1, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 78. -/
def template78 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 41).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2791, 19175], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 79. -/
def template79 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2807, 19191], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 80. -/
def template80 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3047, 19431], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 81. -/
def template81 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3063, 19447], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 82. -/
def template82 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10983, 27367], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 83. -/
def template83 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10999, 27383], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 84. -/
def template84 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11239, 27623], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 85. -/
def template85 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11255, 27639], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 86. -/
def template86 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 20).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 87. -/
def template87 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 79).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [695], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 88. -/
def template88 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 80).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 1, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 89. -/
def template89 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 91).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [703], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 90. -/
def template90 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [759], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 91. -/
def template91 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 21).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [767], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 92. -/
def template92 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 22).val]
  right := block.flags[(blockIndex 81).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8935, 25319], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 93. -/
def template93 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 22).val]
  right := block.flags[(blockIndex 84).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [247], #[1, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 94. -/
def template94 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 22).val]
  right := block.flags[(blockIndex 91).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8951, 25335], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 95. -/
def template95 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 22).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9191, 25575], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.Templates.Part0002
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked flag adjacency template for flag position 96. -/
def template96 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 22).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9207, 25591], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 97. -/
def template97 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 32).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [1023, 17407], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 98. -/
def template98 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 53).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2815, 19199], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 99. -/
def template99 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3055, 19439], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 100. -/
def template100 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [3071, 19455], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 101. -/
def template101 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10991, 27375], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 102. -/
def template102 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11007, 27391], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 103. -/
def template103 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11247, 27631], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 104. -/
def template104 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [11263, 27647], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 105. -/
def template105 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 32).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [255], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 106. -/
def template106 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 33).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8959, 25343], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 107. -/
def template107 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 33).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9199, 25583], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 108. -/
def template108 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 33).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [9215, 25599], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 109. -/
def template109 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 61).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4071, 20455], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 110. -/
def template110 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4087, 20471], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 111. -/
def template111 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 99).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10215, 26599], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 112. -/
def template112 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10231, 26615], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 113. -/
def template113 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 116).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12007, 28391], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 114. -/
def template114 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12023, 28407], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 115. -/
def template115 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12263, 28647], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 116. -/
def template116 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12279, 28663], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 117. -/
def template117 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 61).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [503], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 118. -/
def template118 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 69).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [4095, 20479], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 119. -/
def template119 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 69).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10239, 26623], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 120. -/
def template120 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 69).val]
  right := block.flags[(blockIndex 124).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12031, 28415], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 121. -/
def template121 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 69).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12271, 28655], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 122. -/
def template122 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 69).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [12287, 28671], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 123. -/
def template123 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 69).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [511], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 124. -/
def template124 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 133).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16359, 32743], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 125. -/
def template125 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 133).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16375, 32759], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 126. -/
def template126 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 133).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1015], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 127. -/
def template127 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 142).val]
  right := block.flags[(blockIndex 142).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16383, 32767], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.Templates.Part0003
end

section
namespace EN.Certificate.ReplayFlagActions.Block340.Templates.Part0004


open EN.Certificate.ReplayGluingRows.Block340

/-- The checked flag adjacency template for flag position 128. -/
def template128 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 142).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [1023], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 129. -/
def template129 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 152).val]
  right := block.flags[(blockIndex 152).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[1, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block340.Templates.Part0004
end
