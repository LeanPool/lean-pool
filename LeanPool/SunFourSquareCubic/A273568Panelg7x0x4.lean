/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x0x4 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x0x4f0` for the panelg7x0x4 case. -/
noncomputable def g7x0x4f0 : Tree := (.split (.split (.leaf [e7x157])
 (.leaf [e7x157])
 (.leaf [e7x737])
 (.leaf [e7x160, e7x738, e7x739, e7x740, e7x741, e7x165, e7x742, e7x743, e7x744, e7x745, e7x746,
   e7x747, e7x243, e7x748, e7x749]))
 (.leaf [e7x737])
 (.leaf [e7x157])
 (.split (.split (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x751, e7x752, e7x753])
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x332, e7x747, e7x752, e7x753])
 (.leaf [e7x195]))
 (.leaf [e7x160, e7x738, e7x249, e7x741, e7x742, e7x743, e7x168, e7x744, e7x745, e7x746, e7x754,
   e7x751, e7x747, e7x753, e7x324, e7x755, e7x349, e7x756, e7x757])
 (.leaf [e7x195]))
 (.leaf [e7x737])
 (.split (.leaf [e7x160, e7x738, e7x739, e7x740, e7x741, e7x743, e7x750, e7x744, e7x745, e7x313,
   e7x746, e7x758, e7x759, e7x752, e7x753])
 (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x758, e7x751, e7x752, e7x753]))
 (.split (.leaf [e7x195])
 (.leaf [e7x760])
 (.leaf [e7x195])
 (.leaf [e7x760]))))
theorem okg7x0x4f0 : certify 7 ds7 13 false (3, 3, 5) (1, 0, 0) (0, 1, 1) g7x0x4f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x4f1` for the panelg7x0x4 case. -/
noncomputable def g7x0x4f1 : Tree := (.split (.split (.leaf [e7x760])
 (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x761, e7x215, e7x762, e7x227, e7x303, e7x249, e7x763, e7x764, e7x247, e7x765, e7x203,
   e7x204, e7x766])
 (.leaf [e7x195]))
 (.leaf [e7x215, e7x762, e7x227, e7x303, e7x249, e7x764, e7x230, e7x765, e7x203, e7x204, e7x767,
   e7x768, e7x769, e7x766])
 (.leaf [e7x195]))
 (.leaf [e7x760]))
 (.split (.split (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.split (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.split (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.leaf [e7x218,e7x762,e7x189,e7x770,e7x771,e7x182,e7x763,e7x772,e7x764])
 (.leaf [e7x218,e7x215,e7x762,e7x189])
 (.leaf [e7x216,e7x762,e7x189,e7x770,e7x771,e7x182,e7x763,e7x772,e7x764]))
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775, e7x765,
   e7x776, e7x777, e7x203])
 (.leaf [e7x216,e7x215,e7x762,e7x189]))
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x765, e7x776,
   e7x204, e7x778, e7x779, e7x780])
 (.leaf [e7x216,e7x215,e7x762,e7x189]))
 (.split (.leaf [e7x218, e7x762, e7x189, e7x163, e7x303, e7x182, e7x763, e7x764, e7x773, e7x774,
   e7x775, e7x269, e7x203, e7x204, e7x224])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.split (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x772,e7x764])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x772,e7x764])))
 (.leaf [e7x218, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x777, e7x203, e7x204,
   e7x224, e7x782, e7x783, e7x784, e7x785])
 (.leaf [e7x762, e7x189, e7x771, e7x182, e7x772, e7x764, e7x773, e7x774, e7x269, e7x786, e7x223,
   e7x203, e7x204]))
 (.split (.split (.leaf [e7x157])
 (.leaf [e7x761, e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203,
   e7x204, e7x766, e7x788, e7x789])
 (.leaf [e7x157])
 (.leaf [e7x761, e7x215, e7x762, e7x227, e7x787, e7x763, e7x764, e7x765, e7x203, e7x204, e7x766,
   e7x788, e7x790, e7x789, e7x791]))
 (.leaf [e7x215, e7x198, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x776, e7x777, e7x203,
   e7x792, e7x793, e7x794, e7x788, e7x780])
 (.leaf [e7x761, e7x215, e7x762, e7x770, e7x303, e7x763, e7x764, e7x765, e7x297, e7x777, e7x203,
   e7x788, e7x389, e7x795, e7x780, e7x796])
 (.split (.split (.leaf [e7x761, e7x215, e7x762, e7x770, e7x787, e7x249, e7x763, e7x764, e7x774,
   e7x765, e7x203, e7x204, e7x766])
 (.leaf [e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204,
   e7x766, e7x797, e7x344, e7x788, e7x798])
 (.leaf [e7x761, e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203,
   e7x204, e7x766, e7x788, e7x798])
 (.leaf [e7x195]))
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204, e7x799,
   e7x794, e7x797, e7x788, e7x798, e7x779, e7x795, e7x780])
 (.leaf [e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204,
   e7x797, e7x344, e7x788, e7x798])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204, e7x799,
   e7x794, e7x766, e7x797, e7x344])
 (.leaf [e7x195]))))
 (.leaf [e7x195]))
theorem okg7x0x4f1 : certify 7 ds7 13 false (3, 3, 5) (-1, 0, 0) (0, 1, 1) g7x0x4f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x4f2` for the panelg7x0x4 case. -/
noncomputable def g7x0x4f2 : Tree := (.split (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x800, e7x801, e7x227, e7x787, e7x249, e7x295, e7x296, e7x230, e7x247, e7x248, e7x235,
   e7x239, e7x802, e7x344, e7x803]))
 (.leaf [e7x737])
 (.leaf [e7x157])
 (.split (.split (.leaf [e7x760])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x742, e7x230, e7x247, e7x765, e7x248, e7x235, e7x284,
   e7x316, e7x239, e7x804, e7x256, e7x805, e7x349, e7x803, e7x756])
 (.split (.leaf [e7x760])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x806, e7x239, e7x807, e7x256])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x316, e7x807, e7x256])
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.split (.leaf [e7x800, e7x801, e7x227, e7x295, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248,
   e7x235, e7x321, e7x808, e7x807, e7x256])
 (.leaf [e7x157])
 (.leaf [e7x157])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x808, e7x316, e7x807, e7x256]))
 (.leaf [e7x157])
 (.split (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760]))))
theorem okg7x0x4f2 : certify 7 ds7 13 false (3, 3, 5) (0, 1, 0) (1, 0, 1) g7x0x4f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x4f3` for the panelg7x0x4 case. -/
noncomputable def g7x0x4f3 : Tree := (.split (.split (.leaf [e7x760])
 (.split (.leaf [e7x760])
 (.leaf [e7x809, e7x189, e7x182, e7x258, e7x781, e7x742, e7x773, e7x168, e7x775, e7x746, e7x205,
   e7x810, e7x262, e7x263])
 (.split (.leaf [e7x760])
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x781, e7x742, e7x773, e7x168, e7x775,
   e7x745, e7x263])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.split (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269,
   e7x777, e7x263, e7x811, e7x302])
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x263,
   e7x812, e7x811, e7x813, e7x302]))
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x297, e7x777,
   e7x302, e7x814, e7x815, e7x816, e7x817])
 (.leaf [e7x809, e7x818, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x260, e7x269, e7x297,
   e7x777, e7x819, e7x312, e7x302, e7x815])
 (.split (.split (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x742, e7x773,
   e7x168, e7x775, e7x269, e7x263])
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269,
   e7x777, e7x263, e7x811, e7x302])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269, e7x777,
   e7x263, e7x748, e7x820, e7x811, e7x302])
 (.leaf [e7x760]))
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269, e7x777,
   e7x748, e7x820, e7x811, e7x302])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x777, e7x274,
   e7x312, e7x820, e7x811, e7x302, e7x755, e7x821, e7x817])
 (.split (.leaf [e7x760])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x777, e7x263,
   e7x274, e7x312, e7x748, e7x820])
 (.leaf [e7x760])
 (.leaf [e7x760]))))
 (.split (.split (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x168, e7x775, e7x269, e7x313,
   e7x203, e7x823, e7x815, e7x821])
 (.split (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269,
   e7x297, e7x313, e7x203])
 (.split (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x761,e7x809,e7x762,e7x189])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x267,e7x182,e7x258,e7x268,e7x764])
 (.leaf [e7x822,e7x762,e7x189,e7x163,e7x267,e7x182,e7x258,e7x268,e7x764]))
 (.leaf [e7x822,e7x809,e7x762,e7x189]))
 (.leaf [e7x822,e7x809,e7x762,e7x189]))
 (.leaf [e7x761, e7x762, e7x163, e7x182, e7x258, e7x764, e7x773, e7x775, e7x269, e7x297, e7x203,
   e7x824, e7x825, e7x826, e7x211, e7x192])
 (.split (.leaf [e7x761, e7x762, e7x189, e7x163, e7x182, e7x763, e7x781, e7x764, e7x773, e7x774,
   e7x775, e7x269, e7x203, e7x204, e7x824])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.split (.leaf [e7x761,e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x781,e7x764])))
 (.leaf [e7x762, e7x189, e7x267, e7x182, e7x268, e7x764, e7x773, e7x774, e7x775, e7x269, e7x786,
   e7x223, e7x203]))
 (.leaf [e7x760]))
theorem okg7x0x4f3 : certify 7 ds7 13 false (3, 3, 5) (0, -1, 0) (1, 0, 1) g7x0x4f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x4f4` for the panelg7x0x4 case. -/
noncomputable def g7x0x4f4 : Tree := (.split (.split (.split (.leaf [e7x737])
 (.leaf [e7x157])
 (.leaf [e7x737])
 (.leaf [e7x739,e7x771,e7x249,e7x295,e7x268,e7x742]))
 (.leaf [e7x195])
 (.leaf [e7x760])
 (.leaf [e7x771, e7x249, e7x268, e7x742, e7x743, e7x247, e7x745, e7x786, e7x223, e7x248, e7x754,
   e7x284, e7x827, e7x285, e7x806, e7x332, e7x180, e7x789]))
 (.leaf [e7x195])
 (.leaf [e7x760])
 (.split (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])))
theorem okg7x0x4f4 : certify 7 ds7 13 false (3, 3, 5) (0, 0, 1) (1, 1, 0) g7x0x4f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x4f5` for the panelg7x0x4 case. -/
noncomputable def g7x0x4f5 : Tree := (.split (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x157])
 (.leaf [e7x218,e7x739,e7x303,e7x740,e7x295,e7x781,e7x296]))
 (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x218, e7x303, e7x763, e7x165, e7x773, e7x775, e7x297, e7x777, e7x828, e7x207, e7x829,
   e7x312, e7x751, e7x173, e7x221, e7x302, e7x830, e7x831, e7x816, e7x832])
 (.split (.leaf [e7x218, e7x833, e7x818, e7x163, e7x303, e7x182, e7x763, e7x165, e7x773, e7x168,
   e7x260, e7x269, e7x297, e7x777, e7x828])
 (.leaf [e7x218,e7x809,e7x833,e7x818])
 (.leaf [e7x761, e7x163, e7x303, e7x182, e7x763, e7x165, e7x773, e7x775, e7x269, e7x297, e7x777,
   e7x204, e7x312, e7x834, e7x221])
 (.leaf [e7x761, e7x163, e7x303, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269, e7x297,
   e7x777, e7x203])))
 (.split (.leaf [e7x157])
 (.leaf [e7x218, e7x163, e7x303, e7x781, e7x305, e7x776, e7x777, e7x203, e7x204, e7x835, e7x316,
   e7x836, e7x794, e7x837, e7x838, e7x839, e7x389, e7x840, e7x841, e7x842])
 (.leaf [e7x157])
 (.split (.leaf [e7x218, e7x198, e7x162, e7x163, e7x303, e7x763, e7x781, e7x764, e7x774, e7x305,
   e7x765, e7x776, e7x777, e7x203, e7x792])
 (.leaf [e7x218, e7x163, e7x303, e7x763, e7x781, e7x764, e7x774, e7x775, e7x776, e7x777, e7x203,
   e7x204, e7x319, e7x794, e7x843])
 (.leaf [e7x218,e7x215,e7x198,e7x162])
 (.leaf [e7x218, e7x770, e7x303, e7x763, e7x781, e7x764, e7x773, e7x774, e7x775, e7x765, e7x776,
   e7x777, e7x203])))
 (.split (.leaf [e7x218, e7x163, e7x303, e7x763, e7x781, e7x773, e7x775, e7x776, e7x777, e7x203,
   e7x204, e7x312, e7x794, e7x221, e7x844, e7x845])
 (.leaf [e7x761,e7x762,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x218,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781,e7x764])))
theorem okg7x0x4f5 : certify 7 ds7 13 false (3, 3, 5) (0, 0, -1) (1, 1, 0) g7x0x4f5 = true := by
  decide +kernel
end Sun273568.Panels
