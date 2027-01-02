/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x4 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x4f0` for the panelg7x1x4 case. -/
noncomputable def g7x1x4f0 : Tree := (.split (.split (.leaf [e7x157])
 (.leaf [e7x160, e7x738, e7x739, e7x740, e7x165, e7x750, e7x744, e7x235, e7x846, e7x759, e7x753,
   e7x324, e7x847, e7x328, e7x848])
 (.leaf [e7x737])
 (.split (.leaf [e7x160, e7x738, e7x739, e7x249, e7x741, e7x742, e7x743, e7x744, e7x745, e7x248,
   e7x235, e7x747, e7x243, e7x849])
 (.leaf [e7x160,e7x738,e7x739,e7x249,e7x741,e7x165,e7x742])
 (.leaf [e7x157])
 (.split (.leaf [e7x160, e7x738, e7x739, e7x249, e7x258, e7x742, e7x743, e7x168, e7x744, e7x745,
   e7x248, e7x235, e7x747, e7x807])
 (.leaf [e7x160,e7x738,e7x739,e7x249,e7x258,e7x165,e7x742])
 (.leaf [e7x160,e7x738,e7x739,e7x249,e7x741,e7x165,e7x742])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195])))))
 (.leaf [e7x737])
 (.leaf [e7x157])
 (.split (.split (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x160, e7x738, e7x739, e7x249, e7x258, e7x742, e7x743, e7x168, e7x744, e7x745, e7x248,
   e7x747, e7x748, e7x749])
 (.leaf [e7x195]))
 (.split (.leaf [e7x160, e7x738, e7x249, e7x258, e7x742, e7x743, e7x168, e7x744, e7x745, e7x746,
   e7x332, e7x747, e7x850, e7x851, e7x749, e7x852])
 (.split (.leaf [e7x160, e7x738, e7x740, e7x258, e7x742, e7x743, e7x750, e7x744, e7x745, e7x746,
   e7x751, e7x747, e7x752, e7x851, e7x749])
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x751, e7x752, e7x753])
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x751, e7x747, e7x752])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195])))
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x750, e7x744, e7x745, e7x746, e7x751,
   e7x747, e7x752, e7x851, e7x749])
 (.leaf [e7x195]))
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x742, e7x743, e7x168, e7x744, e7x745, e7x746, e7x754,
   e7x751, e7x747, e7x349, e7x749])
 (.leaf [e7x195]))
 (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x737])
 (.split (.leaf [e7x809, e7x738, e7x189, e7x741, e7x742, e7x743, e7x744, e7x745, e7x746, e7x205,
   e7x758, e7x853])
 (.leaf [e7x809, e7x738, e7x189, e7x182, e7x741, e7x742, e7x167, e7x260, e7x745, e7x746, e7x205,
   e7x243, e7x815, e7x854])
 (.leaf [e7x737])
 (.leaf [e7x809, e7x738, e7x189, e7x182, e7x741, e7x742, e7x743, e7x744, e7x745, e7x746, e7x205,
   e7x243, e7x815, e7x854])))
 (.leaf [e7x160, e7x738, e7x740, e7x741, e7x750, e7x744, e7x313, e7x746, e7x759, e7x751, e7x823,
   e7x752, e7x855, e7x851, e7x328, e7x755, e7x757, e7x848])
 (.split (.leaf [e7x195])
 (.leaf [e7x760])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x160, e7x738, e7x740, e7x258, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x751, e7x753, e7x850, e7x749])
 (.leaf [e7x160, e7x738, e7x740, e7x258, e7x742, e7x743, e7x750, e7x744, e7x745, e7x313, e7x746,
   e7x751, e7x753, e7x850, e7x749])
 (.leaf [e7x195]))
 (.leaf [e7x195]))
 (.leaf [e7x760]))))
theorem okg7x1x4f0 : certify 7 ds7 9 true (3, 3, 5) (1, 0, 0) (0, 1, 1) g7x1x4f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x4f1` for the panelg7x1x4 case. -/
noncomputable def g7x1x4f1 : Tree := (.split (.split (.leaf [e7x760])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195]))
 (.leaf [e7x195]))
 (.split (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x215,e7x762,e7x801,e7x227,e7x249,e7x764,e7x230,e7x247,e7x856,e7x792,e7x767,e7x768])
 (.leaf [e7x195]))
 (.split (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x215,e7x762,e7x801,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x195]))
 (.split (.leaf [e7x215,e7x762,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x761,e7x215,e7x762,e7x227,e7x249,e7x763,e7x764,e7x247,e7x765,e7x203,e7x204,e7x766])
 (.leaf [e7x761,e7x215,e7x762,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x195]))
 (.leaf [e7x215,e7x762,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x195]))
 (.split (.leaf [e7x215,e7x762,e7x801,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x215,e7x762,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x215,e7x762,e7x801,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.split (.leaf [e7x215, e7x762, e7x801, e7x227, e7x303, e7x249, e7x764, e7x230, e7x247, e7x765,
   e7x203, e7x204, e7x767])
 (.leaf [e7x215,e7x762,e7x801,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x215,e7x762,e7x801,e7x227,e7x303,e7x249,e7x763,e7x764])
 (.leaf [e7x215, e7x762, e7x801, e7x227, e7x303, e7x249, e7x764, e7x230, e7x247, e7x765, e7x203,
   e7x204, e7x767])))
 (.leaf [e7x195]))
 (.leaf [e7x760]))
 (.split (.split (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.split (.split (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.leaf [e7x216,e7x215,e7x762,e7x189]))
 (.split (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775,
   e7x765, e7x777, e7x203, e7x204])
 (.leaf [e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775, e7x765, e7x203,
   e7x204, e7x224, e7x857])
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775, e7x765,
   e7x777, e7x203, e7x204])
 (.leaf [e7x216,e7x762,e7x189,e7x770,e7x771,e7x182,e7x763,e7x772]))
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775, e7x765,
   e7x777, e7x203, e7x204])
 (.leaf [e7x216,e7x215,e7x762,e7x189]))
 (.split (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x765,
   e7x776, e7x856, e7x204, e7x779])
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x765, e7x776,
   e7x777, e7x203, e7x204])
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x765, e7x776,
   e7x777, e7x203, e7x204])
 (.split (.leaf [e7x216,e7x215,e7x762,e7x189])
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x765, e7x777,
   e7x203, e7x204, e7x808])
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x765, e7x776,
   e7x777, e7x856, e7x204])
 (.leaf [e7x216,e7x215,e7x762,e7x189])))
 (.leaf [e7x216,e7x215,e7x762,e7x189]))
 (.split (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x764])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781])
 (.split (.leaf [e7x218, e7x762, e7x189, e7x163, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775,
   e7x269, e7x203, e7x204, e7x824])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x764])
 (.split (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x772])
 (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x772])
 (.leaf [e7x218,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x764])
 (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x772]))))
 (.leaf [e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x777, e7x203, e7x204, e7x224,
   e7x782, e7x858, e7x859])
 (.split (.leaf [e7x216, e7x762, e7x189, e7x771, e7x182, e7x772, e7x764, e7x773, e7x774, e7x269,
   e7x786, e7x223, e7x203, e7x204])
 (.leaf [e7x762, e7x189, e7x267, e7x182, e7x772, e7x764, e7x773, e7x774, e7x775, e7x269, e7x786,
   e7x223, e7x203])
 (.split (.leaf [e7x216,e7x762,e7x189,e7x770,e7x771,e7x182,e7x772,e7x764])
 (.leaf [e7x216,e7x762,e7x189,e7x267,e7x182,e7x763,e7x772,e7x764])
 (.split (.leaf [e7x216,e7x762,e7x189,e7x770,e7x771,e7x182,e7x763,e7x772])
 (.leaf [e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775, e7x765, e7x203,
   e7x204, e7x224, e7x857])
 (.leaf [e7x762, e7x189, e7x770, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775, e7x765, e7x203,
   e7x204, e7x224, e7x857])
 (.leaf [e7x216,e7x762,e7x189,e7x770,e7x771,e7x182,e7x763,e7x772]))
 (.leaf [e7x216, e7x762, e7x189, e7x267, e7x182, e7x772, e7x764, e7x773, e7x774, e7x775, e7x269,
   e7x786, e7x223, e7x203]))
 (.leaf [e7x216, e7x762, e7x189, e7x267, e7x182, e7x268, e7x764, e7x773, e7x774, e7x775, e7x269,
   e7x786, e7x223, e7x203])))
 (.split (.split (.leaf [e7x761, e7x215, e7x762, e7x227, e7x303, e7x763, e7x764, e7x230, e7x765,
   e7x203, e7x204, e7x766])
 (.leaf [e7x761, e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203,
   e7x204, e7x766])
 (.leaf [e7x157])
 (.leaf [e7x761,e7x215,e7x762,e7x770,e7x787,e7x763,e7x764,e7x765,e7x203,e7x204,e7x766]))
 (.leaf [e7x215, e7x198, e7x770, e7x763, e7x764, e7x774, e7x765, e7x776, e7x777, e7x203, e7x792,
   e7x793, e7x799, e7x794, e7x860])
 (.leaf [e7x761, e7x215, e7x762, e7x770, e7x303, e7x763, e7x764, e7x765, e7x297, e7x777, e7x203,
   e7x788, e7x389, e7x795])
 (.split (.split (.leaf [e7x761,e7x215,e7x762,e7x770,e7x787,e7x249,e7x763,e7x764])
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204, e7x799,
   e7x766, e7x797, e7x344])
 (.leaf [e7x761, e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203,
   e7x204, e7x766])
 (.split (.leaf [e7x195])
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x203, e7x204, e7x799, e7x766,
   e7x797, e7x344, e7x805, e7x795])
 (.leaf [e7x761,e7x215,e7x762,e7x770,e7x787,e7x763,e7x764,e7x774,e7x765,e7x203,e7x204,e7x766])
 (.leaf [e7x195])))
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204, e7x799,
   e7x794, e7x797, e7x779, e7x795])
 (.leaf [e7x215, e7x762, e7x770, e7x787, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204,
   e7x797, e7x344, e7x788, e7x798])
 (.split (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x215, e7x762, e7x189, e7x770, e7x861, e7x763, e7x764, e7x773, e7x774, e7x765, e7x297,
   e7x203, e7x204, e7x779])
 (.leaf [e7x195]))
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204, e7x799,
   e7x794, e7x797, e7x779, e7x795])
 (.leaf [e7x195]))
 (.leaf [e7x215, e7x762, e7x770, e7x763, e7x764, e7x774, e7x765, e7x297, e7x203, e7x204, e7x799,
   e7x794, e7x797, e7x779, e7x795])
 (.leaf [e7x195]))))
 (.leaf [e7x195]))
theorem okg7x1x4f1 : certify 7 ds7 9 true (3, 3, 5) (-1, 0, 0) (0, 1, 1) g7x1x4f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x4f2` for the panelg7x1x4 case. -/
noncomputable def g7x1x4f2 : Tree := (.split (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x800, e7x801, e7x787, e7x295, e7x296, e7x744, e7x765, e7x235, e7x343, e7x321, e7x862,
   e7x804, e7x256, e7x863, e7x864])
 (.split (.leaf [e7x800, e7x801, e7x227, e7x249, e7x295, e7x742, e7x230, e7x247, e7x744, e7x248,
   e7x235, e7x263, e7x802, e7x865])
 (.leaf [e7x737])
 (.leaf [e7x800,e7x801,e7x227,e7x787,e7x249,e7x295,e7x742])
 (.split (.leaf [e7x800, e7x801, e7x227, e7x249, e7x295, e7x742, e7x230, e7x247, e7x744, e7x765,
   e7x248, e7x235, e7x263, e7x752])
 (.leaf [e7x800,e7x801,e7x227,e7x787,e7x249,e7x295,e7x742])
 (.leaf [e7x800,e7x801,e7x227,e7x787,e7x249,e7x295,e7x742])
 (.split (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])))))
 (.leaf [e7x737])
 (.leaf [e7x157])
 (.split (.split (.split (.leaf [e7x760])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x295, e7x742, e7x230, e7x247, e7x765, e7x248, e7x235,
   e7x239, e7x344, e7x805])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x248, e7x235, e7x284,
   e7x316, e7x239, e7x805, e7x756])
 (.split (.leaf [e7x800, e7x801, e7x227, e7x249, e7x742, e7x230, e7x247, e7x765, e7x248, e7x235,
   e7x806, e7x239, e7x805, e7x866, e7x867, e7x868])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x248, e7x235, e7x316,
   e7x239, e7x807, e7x805, e7x866])
 (.split (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x248, e7x235,
   e7x316, e7x239, e7x807, e7x805, e7x866])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x316, e7x239, e7x807])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x316, e7x807, e7x256])
 (.split (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])))
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.leaf [e7x800, e7x801, e7x227, e7x296, e7x230, e7x765, e7x776, e7x235, e7x321, e7x316, e7x807,
   e7x778, e7x213, e7x805, e7x869, e7x863, e7x866, e7x870])
 (.split (.leaf [e7x157])
 (.leaf [e7x157])
 (.leaf [e7x157])
 (.split (.leaf [e7x215, e7x762, e7x801, e7x227, e7x249, e7x230, e7x247, e7x248, e7x235, e7x767,
   e7x808, e7x251])
 (.leaf [e7x157])
 (.leaf [e7x215, e7x762, e7x801, e7x227, e7x249, e7x764, e7x230, e7x247, e7x856, e7x792, e7x767,
   e7x802, e7x805, e7x871])
 (.leaf [e7x215, e7x762, e7x801, e7x227, e7x249, e7x764, e7x230, e7x247, e7x248, e7x235, e7x767,
   e7x802, e7x805, e7x871])))
 (.split (.leaf [e7x760])
 (.split (.leaf [e7x760])
 (.split (.leaf [e7x760])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x316, e7x256, e7x805, e7x866])
 (.leaf [e7x800, e7x801, e7x227, e7x249, e7x296, e7x230, e7x247, e7x765, e7x776, e7x248, e7x235,
   e7x316, e7x256, e7x805, e7x866])
 (.leaf [e7x760]))
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x760])
 (.leaf [e7x760]))))
theorem okg7x1x4f2 : certify 7 ds7 9 true (3, 3, 5) (0, 1, 0) (1, 0, 1) g7x1x4f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x4f3` for the panelg7x1x4 case. -/
noncomputable def g7x1x4f3 : Tree := (.split (.split (.leaf [e7x760])
 (.split (.split (.leaf [e7x760])
 (.leaf [e7x809,e7x738,e7x189,e7x182,e7x741,e7x742,e7x167,e7x260,e7x745,e7x746,e7x205,e7x810])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.split (.leaf [e7x809,e7x738,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x809,e7x738,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x809,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.split (.leaf [e7x809, e7x738, e7x189, e7x182, e7x258, e7x781, e7x742, e7x773, e7x168, e7x775,
   e7x745, e7x746, e7x205])
 (.leaf [e7x809,e7x738,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x809,e7x738,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x809, e7x738, e7x189, e7x182, e7x258, e7x781, e7x742, e7x773, e7x168, e7x775, e7x745,
   e7x746, e7x205])))
 (.split (.split (.leaf [e7x760])
 (.leaf [e7x809,e7x738,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x809,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.split (.leaf [e7x809,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x218,e7x809,e7x189,e7x163,e7x182,e7x258,e7x781,e7x742])
 (.leaf [e7x218,e7x809,e7x189,e7x163,e7x182,e7x258,e7x742,e7x773,e7x168,e7x775,e7x745,e7x263])
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.split (.leaf [e7x760])
 (.split (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.split (.split (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x781, e7x773, e7x168,
   e7x775, e7x746, e7x263])
 (.leaf [e7x737])
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269,
   e7x777, e7x263])
 (.leaf [e7x218,e7x809,e7x189,e7x163,e7x182,e7x258,e7x165,e7x773,e7x168,e7x775,e7x263]))
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x297, e7x777,
   e7x302, e7x814, e7x815])
 (.leaf [e7x809, e7x818, e7x163, e7x182, e7x258, e7x773, e7x168, e7x260, e7x269, e7x297, e7x777,
   e7x819, e7x274, e7x312, e7x815])
 (.split (.split (.leaf [e7x218,e7x809,e7x189,e7x163,e7x182,e7x258,e7x165,e7x742])
 (.leaf [e7x218, e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269,
   e7x777, e7x263])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x777, e7x263,
   e7x274, e7x748, e7x820])
 (.split (.leaf [e7x760])
 (.leaf [e7x218,e7x809,e7x189,e7x163,e7x182,e7x258,e7x165,e7x773,e7x168,e7x775,e7x269,e7x263])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x263, e7x274,
   e7x748, e7x820, e7x815, e7x821])
 (.leaf [e7x760])))
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x165, e7x773, e7x168, e7x775, e7x269, e7x777,
   e7x748, e7x820, e7x811, e7x302])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x777, e7x274,
   e7x312, e7x820, e7x755, e7x821])
 (.split (.leaf [e7x760])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x777, e7x274,
   e7x312, e7x820, e7x815, e7x821])
 (.split (.leaf [e7x760])
 (.leaf [e7x809, e7x189, e7x163, e7x182, e7x258, e7x773, e7x168, e7x775, e7x269, e7x777, e7x274,
   e7x312, e7x820, e7x755, e7x821])
 (.split (.leaf [e7x760])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x200, e7x773, e7x168, e7x775, e7x269,
   e7x777, e7x203, e7x755])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.leaf [e7x760]))))
 (.split (.split (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.split (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x167, e7x168, e7x775,
   e7x269, e7x313, e7x203, e7x815])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269,
   e7x297, e7x313, e7x203])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269,
   e7x297, e7x313, e7x203])
 (.split (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x167, e7x168, e7x775, e7x269,
   e7x297, e7x313, e7x203])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269,
   e7x297, e7x203, e7x758])
 (.leaf [e7x822,e7x809,e7x762,e7x189])))
 (.split (.split (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x822,e7x809,e7x762,e7x189])
 (.leaf [e7x822,e7x809,e7x762,e7x189]))
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269,
   e7x297, e7x203, e7x204])
 (.split (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775,
   e7x269, e7x297, e7x203, e7x204])
 (.leaf [e7x809, e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269,
   e7x297, e7x203, e7x204])
 (.leaf [e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269, e7x203,
   e7x204, e7x824, e7x872])
 (.leaf [e7x822,e7x762,e7x189,e7x163,e7x267,e7x182,e7x258,e7x268]))
 (.leaf [e7x822,e7x809,e7x762,e7x189]))
 (.leaf [e7x822,e7x809,e7x762,e7x189]))
 (.leaf [e7x762, e7x163, e7x182, e7x258, e7x764, e7x773, e7x775, e7x269, e7x297, e7x203, e7x824,
   e7x825, e7x873, e7x874])
 (.split (.leaf [e7x761,e7x762,e7x189,e7x163,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781])
 (.split (.leaf [e7x761, e7x762, e7x189, e7x163, e7x182, e7x763, e7x764, e7x773, e7x774, e7x775,
   e7x269, e7x203, e7x204, e7x824])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x303,e7x182,e7x763,e7x781])
 (.split (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x772])
 (.leaf [e7x761,e7x762,e7x189,e7x163,e7x182,e7x763,e7x781,e7x764])
 (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x772])
 (.leaf [e7x762,e7x189,e7x163,e7x267,e7x182,e7x763,e7x772]))))
 (.split (.leaf [e7x822, e7x762, e7x189, e7x267, e7x182, e7x268, e7x764, e7x773, e7x774, e7x775,
   e7x269, e7x786, e7x223, e7x203])
 (.split (.leaf [e7x822,e7x762,e7x189,e7x267,e7x182,e7x258,e7x268,e7x764])
 (.split (.leaf [e7x822,e7x762,e7x189,e7x163,e7x267,e7x182,e7x258,e7x268])
 (.leaf [e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269, e7x203,
   e7x204, e7x824, e7x872])
 (.leaf [e7x762, e7x189, e7x163, e7x182, e7x258, e7x764, e7x773, e7x168, e7x775, e7x269, e7x203,
   e7x204, e7x824, e7x872])
 (.leaf [e7x822,e7x762,e7x189,e7x163,e7x267,e7x182,e7x258,e7x268]))
 (.leaf [e7x822,e7x762,e7x189,e7x163,e7x267,e7x182,e7x268,e7x764])
 (.leaf [e7x822, e7x762, e7x189, e7x267, e7x182, e7x268, e7x764, e7x773, e7x774, e7x775, e7x269,
   e7x786, e7x223, e7x203]))
 (.leaf [e7x762, e7x189, e7x267, e7x182, e7x268, e7x764, e7x773, e7x774, e7x775, e7x269, e7x786,
   e7x223, e7x203])
 (.leaf [e7x822, e7x762, e7x189, e7x267, e7x182, e7x268, e7x764, e7x773, e7x774, e7x775, e7x269,
   e7x786, e7x223, e7x203])))
 (.leaf [e7x760]))
theorem okg7x1x4f3 : certify 7 ds7 9 true (3, 3, 5) (0, -1, 0) (1, 0, 1) g7x1x4f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x4f4` for the panelg7x1x4 case. -/
noncomputable def g7x1x4f4 : Tree := (.split (.split (.split (.leaf [e7x737])
 (.leaf [e7x157])
 (.leaf [e7x737])
 (.split (.split (.leaf [e7x737])
 (.leaf [e7x157])
 (.leaf [e7x737])
 (.leaf [e7x739,e7x771,e7x249,e7x295,e7x268]))
 (.leaf [e7x739,e7x771,e7x249,e7x295,e7x268])
 (.leaf [e7x739,e7x771,e7x249,e7x295,e7x268])
 (.leaf [e7x227,e7x771,e7x249,e7x741,e7x268])))
 (.split (.split (.leaf [e7x160, e7x738, e7x739, e7x249, e7x741, e7x742, e7x230, e7x247, e7x744,
   e7x745, e7x248, e7x235, e7x747, e7x875])
 (.split (.leaf [e7x160, e7x738, e7x739, e7x249, e7x741, e7x742, e7x743, e7x247, e7x744, e7x745,
   e7x248, e7x235, e7x747, e7x875])
 (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195]))
 (.split (.leaf [e7x157])
 (.leaf [e7x195])
 (.leaf [e7x157])
 (.leaf [e7x195]))
 (.leaf [e7x195]))
 (.leaf [e7x195])
 (.leaf [e7x195])
 (.leaf [e7x195]))
 (.split (.split (.leaf [e7x800, e7x801, e7x227, e7x249, e7x295, e7x742, e7x230, e7x247, e7x744,
   e7x745, e7x248, e7x235, e7x263, e7x876])
 (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.split (.leaf [e7x800, e7x801, e7x227, e7x249, e7x295, e7x742, e7x230, e7x247, e7x744, e7x745,
   e7x248, e7x235, e7x263, e7x876])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x760]))
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760]))
 (.leaf [e7x771, e7x249, e7x268, e7x742, e7x743, e7x247, e7x745, e7x786, e7x223, e7x248, e7x754,
   e7x827, e7x806, e7x332]))
 (.leaf [e7x195])
 (.leaf [e7x760])
 (.split (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])
 (.leaf [e7x760])))
theorem okg7x1x4f4 : certify 7 ds7 9 true (3, 3, 5) (0, 0, 1) (1, 1, 0) g7x1x4f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x4f5` for the panelg7x1x4 case. -/
noncomputable def g7x1x4f5 : Tree := (.split (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x157])
 (.leaf [e7x218,e7x739,e7x303,e7x740,e7x295,e7x781]))
 (.split (.leaf [e7x737])
 (.leaf [e7x737])
 (.leaf [e7x218, e7x303, e7x763, e7x165, e7x773, e7x775, e7x297, e7x777, e7x207, e7x312, e7x751,
   e7x173, e7x221, e7x302, e7x877, e7x878, e7x816])
 (.leaf [e7x761,e7x163,e7x303,e7x182,e7x763,e7x165]))
 (.split (.leaf [e7x157])
 (.leaf [e7x218, e7x163, e7x303, e7x781, e7x776, e7x777, e7x203, e7x204, e7x835, e7x316, e7x836,
   e7x794, e7x838, e7x839, e7x389, e7x795, e7x879, e7x880])
 (.leaf [e7x157])
 (.leaf [e7x218,e7x163,e7x787,e7x763,e7x781,e7x764]))
 (.leaf [e7x163, e7x303, e7x763, e7x781, e7x773, e7x775, e7x203, e7x204, e7x221, e7x838, e7x881,
   e7x882, e7x883, e7x884, e7x885, e7x886, e7x887]))
theorem okg7x1x4f5 : certify 7 ds7 9 true (3, 3, 5) (0, 0, -1) (1, 1, 0) g7x1x4f5 = true := by
  decide +kernel
end Sun273568.Panels
