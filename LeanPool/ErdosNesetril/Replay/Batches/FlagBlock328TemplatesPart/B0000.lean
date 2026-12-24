/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block328.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.FlagBlock328TemplatesPart.B0000 -/
section
section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0000


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 0. -/
def template0 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 0).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [379], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2155], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2171], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2427], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8299], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8315], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8555], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8571], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10347], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10363], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10603], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10619], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24683], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24699], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24955], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26731], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26747], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27003], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [363], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2411], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16491], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16507], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16747], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16763], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18539], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0001


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18555], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18795], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18811], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24939], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 36. -/
def template36 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 1).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26987], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 37. -/
def template37 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 38. -/
def template38 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 39. -/
def template39 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 16).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[1, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 40. -/
def template40 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [363], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 41. -/
def template41 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [379], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 42. -/
def template42 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[1, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 43. -/
def template43 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2155], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 44. -/
def template44 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2171], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 45. -/
def template45 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2411], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 46. -/
def template46 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2427], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 47. -/
def template47 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[1, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 48. -/
def template48 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8299], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 49. -/
def template49 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8315], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 50. -/
def template50 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8555], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 51. -/
def template51 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8571], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 52. -/
def template52 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10347], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 53. -/
def template53 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10363], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 54. -/
def template54 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10603], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 55. -/
def template55 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10619], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 56. -/
def template56 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[1, 0, 0, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 57. -/
def template57 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16491], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 58. -/
def template58 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16507], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 59. -/
def template59 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16747], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 60. -/
def template60 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16763], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 61. -/
def template61 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18539], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 62. -/
def template62 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18555], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 63. -/
def template63 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18795], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0001
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0002


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 64. -/
def template64 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18811], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 65. -/
def template65 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24683], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 66. -/
def template66 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24699], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 67. -/
def template67 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24939], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 68. -/
def template68 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24955], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 69. -/
def template69 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26731], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 70. -/
def template70 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26747], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 71. -/
def template71 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26987], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 72. -/
def template72 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 5).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27003], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 73. -/
def template73 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [251, 1048827], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 74. -/
def template74 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 7).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[1, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 75. -/
def template75 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1243, 1049819], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 76. -/
def template76 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 18).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[0, 1, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 77. -/
def template77 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1275, 1049851], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 78. -/
def template78 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 79. -/
def template79 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [16603, 1065179], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 80. -/
def template80 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [16635, 1065211], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 81. -/
def template81 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17627, 1066203], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 82. -/
def template82 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17659, 1066235], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 83. -/
def template83 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 84. -/
def template84 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131291, 1179867], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 85. -/
def template85 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131323, 1179899], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 86. -/
def template86 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132315, 1180891], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 87. -/
def template87 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132347, 1180923], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 88. -/
def template88 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147675, 1196251], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 89. -/
def template89 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [147707, 1196283], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 90. -/
def template90 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148699, 1197275], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 91. -/
def template91 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148731, 1197307], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 92. -/
def template92 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [123], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 93. -/
def template93 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524507, 1573083], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 94. -/
def template94 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [524539, 1573115], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 95. -/
def template95 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525531, 1574107], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0002
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0003


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 96. -/
def template96 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525563, 1574139], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 97. -/
def template97 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [540891, 1589467], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 98. -/
def template98 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [540923, 1589499], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 99. -/
def template99 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541915, 1590491], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 100. -/
def template100 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541947, 1590523], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 101. -/
def template101 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655579, 1704155], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 102. -/
def template102 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [655611, 1704187], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 103. -/
def template103 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656603, 1705179], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 104. -/
def template104 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656635, 1705211], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 105. -/
def template105 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671963, 1720539], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 106. -/
def template106 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [671995, 1720571], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 107. -/
def template107 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672987, 1721563], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 108. -/
def template108 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673019, 1721595], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 109. -/
def template109 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 27).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1787, 1050363], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 110. -/
def template110 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [379], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 111. -/
def template111 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17115, 1065691], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 112. -/
def template112 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [17147, 1065723], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 113. -/
def template113 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18171, 1066747], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 114. -/
def template114 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [379], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 115. -/
def template115 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131803, 1180379], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 116. -/
def template116 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [131835, 1180411], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 117. -/
def template117 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132827, 1181403], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 118. -/
def template118 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [132859, 1181435], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 119. -/
def template119 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148187, 1196763], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 120. -/
def template120 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [148219, 1196795], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 121. -/
def template121 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149211, 1197787], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 122. -/
def template122 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [149243, 1197819], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 123. -/
def template123 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656091, 1704667], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 124. -/
def template124 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [656123, 1704699], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 125. -/
def template125 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [657147, 1705723], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 126. -/
def template126 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672475, 1721051], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 127. -/
def template127 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [672507, 1721083], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0003
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0004


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 128. -/
def template128 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 27).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673531, 1722107], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 129. -/
def template129 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [18139, 1066715], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 130. -/
def template130 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [379], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 131. -/
def template131 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525019, 1573595], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 132. -/
def template132 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [525051, 1573627], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 133. -/
def template133 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [526043, 1574619], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 134. -/
def template134 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [526075, 1574651], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 135. -/
def template135 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541403, 1589979], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 136. -/
def template136 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [541435, 1590011], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 137. -/
def template137 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [542427, 1591003], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 138. -/
def template138 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [542459, 1591035], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 139. -/
def template139 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [657115, 1705691], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 140. -/
def template140 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 28).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [673499, 1722075], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 141. -/
def template141 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 2, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 142. -/
def template142 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2155], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 143. -/
def template143 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2171], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 144. -/
def template144 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2427], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 145. -/
def template145 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 1, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 146. -/
def template146 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8299], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 147. -/
def template147 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8315], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 148. -/
def template148 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8555], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 149. -/
def template149 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8571], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 150. -/
def template150 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10347], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 151. -/
def template151 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10363], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 152. -/
def template152 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10603], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 153. -/
def template153 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10619], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 154. -/
def template154 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24683], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 155. -/
def template155 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24699], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 156. -/
def template156 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24955], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 157. -/
def template157 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26731], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 158. -/
def template158 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26747], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 159. -/
def template159 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27003], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0004
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0005


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 160. -/
def template160 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 35).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24779, 1073355], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 161. -/
def template161 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 36).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2155], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 162. -/
def template162 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24811, 1073387], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 163. -/
def template163 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [25835, 1074411], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 164. -/
def template164 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2155], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 165. -/
def template165 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139467, 1188043], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 166. -/
def template166 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139499, 1188075], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 167. -/
def template167 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140491, 1189067], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 168. -/
def template168 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140523, 1189099], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 169. -/
def template169 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155851, 1204427], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 170. -/
def template170 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155883, 1204459], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 171. -/
def template171 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156875, 1205451], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 172. -/
def template172 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156907, 1205483], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 173. -/
def template173 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663755, 1712331], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 174. -/
def template174 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663787, 1712363], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 175. -/
def template175 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664811, 1713387], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 176. -/
def template176 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680139, 1728715], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 177. -/
def template177 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680171, 1728747], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 178. -/
def template178 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 35).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681195, 1729771], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 179. -/
def template179 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2411], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 180. -/
def template180 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 1, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 181. -/
def template181 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16491], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 182. -/
def template182 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16507], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 183. -/
def template183 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16747], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 184. -/
def template184 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16763], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 185. -/
def template185 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18539], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 186. -/
def template186 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18555], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 187. -/
def template187 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18795], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 188. -/
def template188 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18811], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 189. -/
def template189 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24939], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 190. -/
def template190 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 36).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26987], #[0, 0, 1, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 191. -/
def template191 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [25803, 1074379], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0005
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0006


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 192. -/
def template192 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2155], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 193. -/
def template193 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532683, 1581259], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 194. -/
def template194 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532715, 1581291], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 195. -/
def template195 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533707, 1582283], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 196. -/
def template196 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533739, 1582315], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 197. -/
def template197 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [549067, 1597643], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 198. -/
def template198 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [549099, 1597675], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 199. -/
def template199 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550091, 1598667], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 200. -/
def template200 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550123, 1598699], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 201. -/
def template201 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664779, 1713355], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 202. -/
def template202 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 37).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681163, 1729739], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 203. -/
def template203 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [24827, 1073403], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 204. -/
def template204 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 52).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [25819, 1074395], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 205. -/
def template205 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [25851, 1074427], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 206. -/
def template206 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2171], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 207. -/
def template207 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139483, 1188059], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 208. -/
def template208 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139515, 1188091], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 209. -/
def template209 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140507, 1189083], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 210. -/
def template210 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140539, 1189115], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 211. -/
def template211 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155867, 1204443], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 212. -/
def template212 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [155899, 1204475], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 213. -/
def template213 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156891, 1205467], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 214. -/
def template214 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156923, 1205499], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 215. -/
def template215 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2171], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 216. -/
def template216 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532699, 1581275], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 217. -/
def template217 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [532731, 1581307], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 218. -/
def template218 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533723, 1582299], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 219. -/
def template219 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533755, 1582331], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 220. -/
def template220 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [549083, 1597659], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 221. -/
def template221 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [549115, 1597691], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 222. -/
def template222 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550107, 1598683], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 223. -/
def template223 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550139, 1598715], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0006
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0007


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 224. -/
def template224 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663771, 1712347], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 225. -/
def template225 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [663803, 1712379], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 226. -/
def template226 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664795, 1713371], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 227. -/
def template227 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664827, 1713403], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 228. -/
def template228 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680155, 1728731], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 229. -/
def template229 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680187, 1728763], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 230. -/
def template230 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681179, 1729755], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 231. -/
def template231 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681211, 1729787], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 232. -/
def template232 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 59).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [26363, 1074939], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 233. -/
def template233 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2427], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 234. -/
def template234 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [139995, 1188571], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 235. -/
def template235 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [140027, 1188603], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 236. -/
def template236 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [141019, 1189595], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 237. -/
def template237 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [141051, 1189627], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 238. -/
def template238 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156379, 1204955], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 239. -/
def template239 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [156411, 1204987], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 240. -/
def template240 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [157403, 1205979], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 241. -/
def template241 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [157435, 1206011], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 242. -/
def template242 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664283, 1712859], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 243. -/
def template243 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [664315, 1712891], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 244. -/
def template244 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [665339, 1713915], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 245. -/
def template245 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680667, 1729243], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 246. -/
def template246 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [680699, 1729275], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 247. -/
def template247 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 59).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681723, 1730299], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 248. -/
def template248 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [2427], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 249. -/
def template249 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533211, 1581787], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 250. -/
def template250 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [533243, 1581819], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 251. -/
def template251 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [534235, 1582811], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 252. -/
def template252 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [534267, 1582843], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 253. -/
def template253 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [549595, 1598171], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 254. -/
def template254 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [549627, 1598203], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 255. -/
def template255 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550619, 1599195], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0007
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0008


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 256. -/
def template256 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [550651, 1599227], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 257. -/
def template257 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [665307, 1713883], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 258. -/
def template258 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 60).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [681691, 1730267], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 259. -/
def template259 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 67).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 0, 2, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 260. -/
def template260 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8299], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 261. -/
def template261 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8315], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 262. -/
def template262 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8555], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 263. -/
def template263 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8571], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 264. -/
def template264 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10347], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 265. -/
def template265 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10363], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 266. -/
def template266 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10603], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 267. -/
def template267 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [10619], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 268. -/
def template268 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 132).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [59], #[0, 0, 0, 1, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 269. -/
def template269 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16491], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 270. -/
def template270 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16507], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 271. -/
def template271 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16747], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 272. -/
def template272 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [16763], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 273. -/
def template273 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18539], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 274. -/
def template274 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18555], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 275. -/
def template275 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18795], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 276. -/
def template276 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18811], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 277. -/
def template277 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24683], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 278. -/
def template278 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24699], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 279. -/
def template279 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24939], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 280. -/
def template280 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [24955], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 281. -/
def template281 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26731], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 282. -/
def template282 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26747], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 283. -/
def template283 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [26987], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 284. -/
def template284 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 67).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [27003], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 285. -/
def template285 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 68).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [196811, 1245387], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 286. -/
def template286 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 69).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8299], #[0, 0, 0, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 287. -/
def template287 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [196843, 1245419], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0008
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0009


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 288. -/
def template288 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197835, 1246411], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 289. -/
def template289 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197867, 1246443], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 290. -/
def template290 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213195, 1261771], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 291. -/
def template291 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213227, 1261803], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 292. -/
def template292 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214219, 1262795], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 293. -/
def template293 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214251, 1262827], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 294. -/
def template294 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 133).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590027, 1638603], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 295. -/
def template295 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 134).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [8299], #[0, 0, 0, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 296. -/
def template296 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590059, 1638635], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 297. -/
def template297 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591051, 1639627], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 298. -/
def template298 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591083, 1639659], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 299. -/
def template299 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606411, 1654987], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 300. -/
def template300 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606443, 1655019], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 301. -/
def template301 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607435, 1656011], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 302. -/
def template302 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607467, 1656043], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 303. -/
def template303 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721099, 1769675], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 304. -/
def template304 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721131, 1769707], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 305. -/
def template305 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722123, 1770699], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 306. -/
def template306 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722155, 1770731], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 307. -/
def template307 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737483, 1786059], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 308. -/
def template308 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737515, 1786091], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 309. -/
def template309 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738507, 1787083], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 310. -/
def template310 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 68).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738539, 1787115], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 311. -/
def template311 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 78).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [196859, 1245435], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 312. -/
def template312 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197851, 1246427], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 313. -/
def template313 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [197883, 1246459], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 314. -/
def template314 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213211, 1261787], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 315. -/
def template315 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213243, 1261819], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 316. -/
def template316 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214235, 1262811], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 317. -/
def template317 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214267, 1262843], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 318. -/
def template318 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590075, 1638651], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 319. -/
def template319 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 150).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591067, 1639643], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0009
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0010


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 320. -/
def template320 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591099, 1639675], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 321. -/
def template321 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606427, 1655003], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 322. -/
def template322 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606459, 1655035], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 323. -/
def template323 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607451, 1656027], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 324. -/
def template324 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607483, 1656059], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 325. -/
def template325 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721115, 1769691], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 326. -/
def template326 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721147, 1769723], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 327. -/
def template327 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722139, 1770715], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 328. -/
def template328 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722171, 1770747], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 329. -/
def template329 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737499, 1786075], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 330. -/
def template330 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737531, 1786107], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 331. -/
def template331 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738523, 1787099], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 332. -/
def template332 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 78).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738555, 1787131], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 333. -/
def template333 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 85).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [198347, 1246923], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 334. -/
def template334 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [198379, 1246955], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 335. -/
def template335 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213707, 1262283], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 336. -/
def template336 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213739, 1262315], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 337. -/
def template337 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214731, 1263307], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 338. -/
def template338 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214763, 1263339], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 339. -/
def template339 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 143).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [590571, 1639147], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 340. -/
def template340 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591595, 1640171], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 341. -/
def template341 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606923, 1655499], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 342. -/
def template342 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606955, 1655531], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 343. -/
def template343 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607947, 1656523], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 344. -/
def template344 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607979, 1656555], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 345. -/
def template345 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721611, 1770187], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 346. -/
def template346 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721643, 1770219], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 347. -/
def template347 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722635, 1771211], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 348. -/
def template348 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722667, 1771243], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 349. -/
def template349 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [737995, 1786571], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 350. -/
def template350 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738027, 1786603], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 351. -/
def template351 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [739019, 1787595], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0010
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0011


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 352. -/
def template352 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 85).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [739051, 1787627], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 353. -/
def template353 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 92).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [198395, 1246971], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 354. -/
def template354 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213723, 1262299], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 355. -/
def template355 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [213755, 1262331], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 356. -/
def template356 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214747, 1263323], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 357. -/
def template357 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [214779, 1263355], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 358. -/
def template358 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 157).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [591611, 1640187], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 359. -/
def template359 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606939, 1655515], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 360. -/
def template360 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [606971, 1655547], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 361. -/
def template361 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607963, 1656539], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 362. -/
def template362 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [607995, 1656571], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 363. -/
def template363 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721627, 1770203], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 364. -/
def template364 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [721659, 1770235], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 365. -/
def template365 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722651, 1771227], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 366. -/
def template366 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [722683, 1771259], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 367. -/
def template367 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738011, 1786587], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 368. -/
def template368 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [738043, 1786619], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 369. -/
def template369 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [739035, 1787611], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 370. -/
def template370 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 92).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [739067, 1787643], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 371. -/
def template371 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 100).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221387, 1269963], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 372. -/
def template372 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221419, 1269995], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 373. -/
def template373 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222411, 1270987], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 374. -/
def template374 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222443, 1271019], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 375. -/
def template375 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 165).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614603, 1663179], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 376. -/
def template376 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614635, 1663211], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 377. -/
def template377 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [615627, 1664203], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 378. -/
def template378 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [615659, 1664235], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 379. -/
def template379 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729291, 1777867], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 380. -/
def template380 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729323, 1777899], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 381. -/
def template381 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730315, 1778891], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 382. -/
def template382 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730347, 1778923], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 383. -/
def template383 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745675, 1794251], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0011
end
end

/- ENReplay.Batches.FlagBlock328TemplatesPart.B0001 -/
section
section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0012


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 384. -/
def template384 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745707, 1794283], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 385. -/
def template385 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746699, 1795275], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 386. -/
def template386 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 100).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746731, 1795307], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 387. -/
def template387 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 107).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [221435, 1270011], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 388. -/
def template388 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222427, 1271003], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 389. -/
def template389 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222459, 1271035], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 390. -/
def template390 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [614651, 1663227], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 391. -/
def template391 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 180).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [615643, 1664219], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 392. -/
def template392 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [615675, 1664251], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 393. -/
def template393 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729307, 1777883], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 394. -/
def template394 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729339, 1777915], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 395. -/
def template395 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730331, 1778907], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 396. -/
def template396 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730363, 1778939], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 397. -/
def template397 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745691, 1794267], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 398. -/
def template398 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [745723, 1794299], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 399. -/
def template399 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746715, 1795291], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 400. -/
def template400 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 107).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746747, 1795323], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 401. -/
def template401 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 115).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222923, 1271499], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 402. -/
def template402 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222955, 1271531], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 403. -/
def template403 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 172).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [615147, 1663723], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 404. -/
def template404 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [616171, 1664747], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 405. -/
def template405 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729803, 1778379], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 406. -/
def template406 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729835, 1778411], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 407. -/
def template407 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730827, 1779403], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 408. -/
def template408 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730859, 1779435], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 409. -/
def template409 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746187, 1794763], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 410. -/
def template410 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746219, 1794795], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 411. -/
def template411 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747211, 1795787], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 412. -/
def template412 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 115).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747243, 1795819], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 413. -/
def template413 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 123).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [222971, 1271547], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 414. -/
def template414 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 188).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [616187, 1664763], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 415. -/
def template415 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729819, 1778395], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0012
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0013


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 416. -/
def template416 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [729851, 1778427], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 417. -/
def template417 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730843, 1779419], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 418. -/
def template418 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [730875, 1779451], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 419. -/
def template419 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746203, 1794779], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 420. -/
def template420 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [746235, 1794811], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 421. -/
def template421 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747227, 1795803], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 422. -/
def template422 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 123).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [747259, 1795835], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 423. -/
def template423 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 197).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [983243, 2031819], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 424. -/
def template424 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [983275, 2031851], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 425. -/
def template425 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984299, 2032875], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 426. -/
def template426 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999627, 2048203], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 427. -/
def template427 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999659, 2048235], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 428. -/
def template428 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 197).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000683, 2049259], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 429. -/
def template429 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 198).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984267, 2032843], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 430. -/
def template430 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 198).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000651, 2049227], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 431. -/
def template431 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 204).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [983291, 2031867], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 432. -/
def template432 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 212).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984283, 2032859], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 433. -/
def template433 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984315, 2032891], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 434. -/
def template434 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999643, 2048219], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 435. -/
def template435 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [999675, 2048251], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 436. -/
def template436 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000667, 2049243], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 437. -/
def template437 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 204).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000699, 2049275], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 438. -/
def template438 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 220).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [984827, 2033403], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 439. -/
def template439 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000155, 2048731], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 440. -/
def template440 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1000187, 2048763], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 441. -/
def template441 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 220).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1001211, 2049787], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 442. -/
def template442 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 221).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1001179, 2049755], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 443. -/
def template443 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 229).val]
  right := block.flags[(blockIndex 229).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1007819, 2056395], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 444. -/
def template444 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 229).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1007851, 2056427], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 445. -/
def template445 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 229).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1008875, 2057451], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 446. -/
def template446 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 230).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1008843, 2057419], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 447. -/
def template447 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 237).val]
  right := block.flags[(blockIndex 237).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1007867, 2056443], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0013
end

section
namespace EN.Certificate.ReplayFlagActions.Block328.Templates.Part0014


open EN.Certificate.ReplayGluingRows.Block328

/-- The checked flag adjacency template for flag position 448. -/
def template448 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 237).val]
  right := block.flags[(blockIndex 246).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1008859, 2057435], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 449. -/
def template449 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 237).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1008891, 2057467], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 450. -/
def template450 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 255).val]
  right := block.flags[(blockIndex 255).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1009403, 2057979], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block328.Templates.Part0014
end
end
