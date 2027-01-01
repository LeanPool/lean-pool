/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block309.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFlagActions.Block314.Templates.Part0000


open EN.Certificate.ReplayGluingRows.Block314

/-- The checked flag adjacency template for flag position 0. -/
def template0 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 0).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 3).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[3, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 4).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [15], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 11).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [27], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [31], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 22).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 23).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [43], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [47], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [59], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 3).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[4, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 4).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [15], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[3, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 11).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [27], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [31], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 22).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[3, 0, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 23).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [43], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [47], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [59], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[3, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 4).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [31, 543], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 5).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [15], #[3, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [15], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 11).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [87, 599], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [95, 607], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 22).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [15], #[2, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 23).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [279, 791], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [287, 799], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [343, 855], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block314.Templates.Part0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block314.Templates.Part0001


open EN.Certificate.ReplayGluingRows.Block314

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [351, 863], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 4).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [15], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 2, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 11).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [27], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 36. -/
def template36 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [31], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 37. -/
def template37 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 22).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 1, 1]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 38. -/
def template38 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 23).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [43], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 39. -/
def template39 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [47], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 40. -/
def template40 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [59], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 41. -/
def template41 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 42. -/
def template42 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 43. -/
def template43 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 11).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [115, 627], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 44. -/
def template44 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 12).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [27], #[2, 1, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 45. -/
def template45 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [123, 635], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 46. -/
def template46 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 22).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [27], #[2, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 47. -/
def template47 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 23).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [307, 819], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 48. -/
def template48 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [315, 827], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 49. -/
def template49 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [371, 883], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 50. -/
def template50 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [379, 891], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 51. -/
def template51 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 11).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [27], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 52. -/
def template52 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 17).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [127, 639], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 53. -/
def template53 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 22).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [31], #[2, 0, 1, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 54. -/
def template54 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 23).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [311, 823], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 55. -/
def template55 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [319, 831], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 56. -/
def template56 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [375, 887], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 57. -/
def template57 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [383, 895], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 58. -/
def template58 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 17).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [31], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 59. -/
def template59 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 34).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [499, 1011], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 60. -/
def template60 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [507, 1019], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 61. -/
def template61 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 34).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [59], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 62. -/
def template62 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 39).val]
  right := block.flags[(blockIndex 39).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [511, 1023], #[2, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 63. -/
def template63 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 39).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨2, [63], #[2, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block314.Templates.Part0001
end

section
namespace EN.Certificate.ReplayFlagActions.Block314.Templates.Part0002


open EN.Certificate.ReplayGluingRows.Block314

/-- The checked flag adjacency template for flag position 64. -/
def template64 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 45).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 65. -/
def template65 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 45).val]
  right := block.flags[(blockIndex 48).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨1, [7], #[2, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayFlagActions.Block314.Templates.Part0002
end
