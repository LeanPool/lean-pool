/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block059.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingTemplate

/-! Check the graph, flag and relabeling data used in gluing certificate rows for block 76. -/

@[expose] public section

/- EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000 -/
section
namespace EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000


open EN.Certificate.ReplayGluingRows.Block076

/-- The checked flag adjacency template for flag position 0. -/
def template0 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 0).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [110, 622], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 1. -/
def template1 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 3).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [358, 870], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 2. -/
def template2 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [366, 878], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 3. -/
def template3 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17734, 21830, 25926, 30022], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 4. -/
def template4 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 14).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17742, 21838, 25934, 30030], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 5. -/
def template5 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17750, 21846, 25942, 30038], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 6. -/
def template6 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17862, 21958, 26054, 30150], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 7. -/
def template7 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 0).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [17878, 21974, 26070, 30166], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 8. -/
def template8 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 3).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [482, 994], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 9. -/
def template9 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [490, 1002], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 10. -/
def template10 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18242, 22338, 26434, 30530], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 11. -/
def template11 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 14).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18250, 22346, 26442, 30538], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 12. -/
def template12 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18258, 22354, 26450, 30546], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 13. -/
def template13 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18370, 22466, 26562, 30658], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 14. -/
def template14 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 3).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18386, 22482, 26578, 30674], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 15. -/
def template15 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 6).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨3, [494, 1006], #[0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 16. -/
def template16 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18246, 22342, 26438, 30534], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 17. -/
def template17 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 14).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18254, 22350, 26446, 30542], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 18. -/
def template18 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18262, 22358, 26454, 30550], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 19. -/
def template19 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18374, 22470, 26566, 30662], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 20. -/
def template20 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 6).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨4, [18390, 22486, 26582, 30678], #[0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 21. -/
def template21 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 10).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1092866, 1158402, 1223938, 1289474, 1355010, 1420546, 1486082, 1551618, 1617154,
    1682690, 1748226, 1813762, 1879298, 1944834, 2010370, 2075906], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 22. -/
def template22 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 14).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1092882, 1158418, 1223954, 1289490, 1355026, 1420562, 1486098, 1551634, 1617170,
    1682706, 1748242, 1813778, 1879314, 1944850, 2010386, 2075922], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 23. -/
def template23 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1092898, 1158434, 1223970, 1289506, 1355042, 1420578, 1486114, 1551650, 1617186,
    1682722, 1748258, 1813794, 1879330, 1944866, 2010402, 2075938], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 24. -/
def template24 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093378, 1158914, 1224450, 1289986, 1355522, 1421058, 1486594, 1552130, 1617666,
    1683202, 1748738, 1814274, 1879810, 1945346, 2010882, 2076418], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 25. -/
def template25 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 10).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093410, 1158946, 1224482, 1290018, 1355554, 1421090, 1486626, 1552162, 1617698,
    1683234, 1748770, 1814306, 1879842, 1945378, 2010914, 2076450], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 26. -/
def template26 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 14).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1092886, 1158422, 1223958, 1289494, 1355030, 1420566, 1486102, 1551638, 1617174,
    1682710, 1748246, 1813782, 1879318, 1944854, 2010390, 2075926], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 27. -/
def template27 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1092902, 1158438, 1223974, 1289510, 1355046, 1420582, 1486118, 1551654, 1617190,
    1682726, 1748262, 1813798, 1879334, 1944870, 2010406, 2075942], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 28. -/
def template28 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093382, 1158918, 1224454, 1289990, 1355526, 1421062, 1486598, 1552134, 1617670,
    1683206, 1748742, 1814278, 1879814, 1945350, 2010886, 2076422], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 29. -/
def template29 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 14).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093414, 1158950, 1224486, 1290022, 1355558, 1421094, 1486630, 1552166, 1617702,
    1683238, 1748774, 1814310, 1879846, 1945382, 2010918, 2076454], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 30. -/
def template30 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 19).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1092906, 1158442, 1223978, 1289514, 1355050, 1420586, 1486122, 1551658, 1617194,
    1682730, 1748266, 1813802, 1879338, 1944874, 2010410, 2075946], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 31. -/
def template31 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093386, 1158922, 1224458, 1289994, 1355530, 1421066, 1486602, 1552138, 1617674,
    1683210, 1748746, 1814282, 1879818, 1945354, 2010890, 2076426], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0000
end

/- EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001 -/
section
namespace EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001


open EN.Certificate.ReplayGluingRows.Block076

/-- The checked flag adjacency template for flag position 32. -/
def template32 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 19).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093418, 1158954, 1224490, 1290026, 1355562, 1421098, 1486634, 1552170, 1617706,
    1683242, 1748778, 1814314, 1879850, 1945386, 2010922, 2076458], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 33. -/
def template33 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 24).val]
  right := block.flags[(blockIndex 24).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093506, 1159042, 1224578, 1290114, 1355650, 1421186, 1486722, 1552258, 1617794,
    1683330, 1748866, 1814402, 1879938, 1945474, 2011010, 2076546], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 34. -/
def template34 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 24).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093538, 1159074, 1224610, 1290146, 1355682, 1421218, 1486754, 1552290, 1617826,
    1683362, 1748898, 1814434, 1879970, 1945506, 2011042, 2076578], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

/-- The checked flag adjacency template for flag position 35. -/
def template35 : CheckedGluingTemplate root where
  left := block.flags[(blockIndex 29).val]
  right := block.flags[(blockIndex 29).val]
  leftPresent := flagsPresent _
  rightPresent := flagsPresent _
  data := ⟨5, [1093546, 1159082, 1224618, 1290154, 1355690, 1421226, 1486762, 1552298, 1617834,
    1683370, 1748906, 1814442, 1879978, 1945514, 2011050, 2076586], #[0, 0, 0, 0, 0, 0, 0]⟩
  checked := by decide +kernel

end EN.Certificate.ReplayGluingRows.Block076.SharedRowsb657caa4c1b7.Templates.Part0001
end
