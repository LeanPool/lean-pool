/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x1x1 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x1x1f0` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f0 : Tree := (.split (.split (.leaf [e7x157])
 (.leaf [e7x160, e7x161, e7x165, e7x166, e7x168, e7x231, e7x169, e7x235, e7x321, e7x322, e7x323,
   e7x324, e7x325, e7x326, e7x327, e7x328, e7x329])
 (.leaf [e7x157])
 (.leaf [e7x158]))
 (.split (.split (.leaf [e7x159,e7x160,e7x161,e7x162])
 (.leaf [e7x159,e7x163,e7x164,e7x165,e7x166,e7x167,e7x168,e7x169,e7x170,e7x171,e7x172,e7x173])
 (.leaf [e7x159,e7x160,e7x161,e7x162])
 (.leaf [e7x159,e7x160,e7x161,e7x181]))
 (.leaf [e7x159,e7x163,e7x164,e7x182,e7x183,e7x165])
 (.leaf [e7x159, e7x163, e7x164, e7x183, e7x165, e7x167, e7x168, e7x169, e7x170, e7x186, e7x173,
   e7x178, e7x179, e7x330])
 (.leaf [e7x159, e7x163, e7x164, e7x182, e7x166, e7x167, e7x168, e7x169, e7x170, e7x191, e7x174,
   e7x176, e7x177, e7x331]))
 (.leaf [e7x157])
 (.leaf [e7x158]))
theorem okg7x1x1f0 : certify 7 ds7 9 true (0, 4, 4) (1, 0, 0) (0, 1, 1) g7x1x1f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f1` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f1 : Tree := (.split (.split (.leaf [e7x194])
 (.leaf [e7x197, e7x198, e7x199, e7x200, e7x247, e7x201, e7x233, e7x204, e7x332, e7x333, e7x334,
   e7x335, e7x336, e7x337, e7x338, e7x339, e7x340])
 (.leaf [e7x194])
 (.leaf [e7x195]))
 (.split (.split (.leaf [e7x196,e7x197,e7x198,e7x189])
 (.leaf [e7x189,e7x182,e7x183,e7x199,e7x200,e7x201,e7x202,e7x203,e7x204,e7x205,e7x207,e7x208])
 (.leaf [e7x196,e7x215,e7x198,e7x189])
 (.leaf [e7x216,e7x197,e7x217,e7x189]))
 (.leaf [e7x189,e7x163,e7x164,e7x182,e7x183,e7x199])
 (.leaf [e7x189, e7x163, e7x182, e7x183, e7x199, e7x201, e7x202, e7x203, e7x204, e7x206, e7x220,
   e7x209, e7x211, e7x341])
 (.leaf [e7x189, e7x164, e7x182, e7x183, e7x200, e7x201, e7x202, e7x203, e7x204, e7x205, e7x224,
   e7x212, e7x214, e7x342]))
 (.leaf [e7x194])
 (.leaf [e7x195]))
theorem okg7x1x1f1 : certify 7 ds7 9 true (0, 4, 4) (-1, 0, 0) (0, 1, 1) g7x1x1f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f2` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f2 : Tree :=
  (.split (.split (.leaf [e7x227, e7x228, e7x229, e7x230, e7x231, e7x232, e7x233, e7x234, e7x235,
    e7x236, e7x237, e7x238, e7x239, e7x241, e7x242, e7x243, e7x244])
 (.leaf [e7x157])
 (.leaf [e7x229, e7x246, e7x219, e7x232, e7x233, e7x235, e7x343, e7x236, e7x299, e7x238, e7x191,
   e7x254, e7x344, e7x175, e7x345, e7x256, e7x245, e7x346, e7x347, e7x348, e7x349, e7x350,
   e7x351, e7x352, e7x353])
 (.leaf [e7x227,e7x228,e7x249,e7x229,e7x296]))
 (.leaf [e7x194])
 (.leaf [e7x157])
 (.split (.leaf [e7x227,e7x228,e7x249,e7x229,e7x246])
 (.leaf [e7x227, e7x246, e7x230, e7x185, e7x233, e7x235, e7x236, e7x252, e7x224, e7x316, e7x254,
   e7x354, e7x355, e7x255, e7x356, e7x357, e7x244, e7x213, e7x358, e7x350, e7x351, e7x340,
   e7x359, e7x360])
 (.leaf [e7x194])
 (.leaf [e7x227, e7x249, e7x229, e7x230, e7x247, e7x232, e7x233, e7x248, e7x235, e7x250, e7x251,
   e7x252, e7x253, e7x240, e7x254, e7x256, e7x257])))
theorem okg7x1x1f2 : certify 7 ds7 9 true (0, 4, 4) (0, 1, 0) (1, 0, 1) g7x1x1f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f3` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f3 : Tree := (.split (.split (.leaf [e7x195])
 (.leaf [e7x159, e7x189, e7x182, e7x259, e7x166, e7x167, e7x280, e7x260, e7x190, e7x320, e7x263,
   e7x361, e7x176, e7x362, e7x363])
 (.split (.leaf [e7x158])
 (.leaf [e7x159,e7x189,e7x264,e7x182,e7x258,e7x259,e7x166])
 (.leaf [e7x159,e7x189,e7x264,e7x267,e7x182,e7x258,e7x268])
 (.leaf [e7x158]))
 (.leaf [e7x195]))
 (.split (.leaf [e7x159,e7x189,e7x163,e7x164,e7x182,e7x258,e7x166])
 (.leaf [e7x159,e7x189,e7x163,e7x164,e7x182,e7x258,e7x165])
 (.leaf [e7x264,e7x164,e7x182,e7x258,e7x166])
 (.leaf [e7x159,e7x189,e7x264,e7x182,e7x258,e7x166,e7x167,e7x168,e7x260,e7x269,e7x272,e7x208]))
 (.split (.leaf [e7x159, e7x189, e7x264, e7x164, e7x258, e7x200, e7x275, e7x280, e7x201, e7x202,
   e7x171, e7x276])
 (.leaf [e7x264,e7x164,e7x182,e7x258,e7x200])
 (.leaf [e7x159,e7x189,e7x264,e7x164,e7x182,e7x183,e7x199])
 (.leaf [e7x159,e7x189,e7x264,e7x164,e7x182,e7x183,e7x200]))
 (.split (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x159,e7x189,e7x264,e7x164,e7x277,e7x258,e7x268])
 (.leaf [e7x159,e7x189,e7x264,e7x164,e7x258,e7x268,e7x200])
 (.leaf [e7x195]))
 (.leaf [e7x159, e7x189, e7x164, e7x268, e7x200, e7x280, e7x260, e7x202, e7x223, e7x364, e7x281,
   e7x311, e7x212, e7x365, e7x366])
 (.leaf [e7x195])))
theorem okg7x1x1f3 : certify 7 ds7 9 true (0, 4, 4) (0, -1, 0) (1, 0, 1) g7x1x1f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f4` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f4 : Tree :=
  (.split (.split (.leaf [e7x227, e7x228, e7x249, e7x230, e7x247, e7x231, e7x234, e7x248, e7x235,
    e7x284, e7x285, e7x253, e7x239, e7x241, e7x242, e7x286, e7x287])
 (.leaf [e7x158])
 (.leaf [e7x227,e7x228,e7x249,e7x229,e7x259])
 (.leaf [e7x249, e7x268, e7x247, e7x231, e7x223, e7x248, e7x367, e7x284, e7x285, e7x186, e7x263,
   e7x290, e7x368, e7x292, e7x369, e7x180, e7x370, e7x371, e7x288, e7x325, e7x372, e7x373,
   e7x374, e7x375]))
 (.leaf [e7x195])
 (.split (.leaf [e7x227,e7x228,e7x249,e7x229,e7x268])
 (.leaf [e7x228, e7x268, e7x247, e7x231, e7x234, e7x190, e7x284, e7x281, e7x289, e7x220, e7x290,
   e7x376, e7x377, e7x378, e7x379, e7x210, e7x287, e7x380, e7x381, e7x372, e7x338, e7x373,
   e7x382, e7x383, e7x384])
 (.leaf [e7x228, e7x249, e7x229, e7x247, e7x231, e7x232, e7x233, e7x234, e7x248, e7x250, e7x251,
   e7x253, e7x289, e7x239, e7x290, e7x292, e7x293])
 (.leaf [e7x195]))
 (.leaf [e7x158]))
theorem okg7x1x1f4 : certify 7 ds7 9 true (0, 4, 4) (0, 0, 1) (1, 1, 0) g7x1x1f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x1x1f5` for the panelg7x1x1 case. -/
noncomputable def g7x1x1f5 : Tree := (.split (.split (.leaf [e7x194])
 (.leaf [e7x218, e7x184, e7x295, e7x165, e7x296, e7x185, e7x297, e7x170, e7x298, e7x299, e7x385,
   e7x276, e7x302, e7x386, e7x387])
 (.leaf [e7x194])
 (.split (.leaf [e7x157])
 (.leaf [e7x218,e7x184,e7x303,e7x294,e7x295,e7x165,e7x296])
 (.leaf [e7x157])
 (.leaf [e7x218,e7x184,e7x306,e7x303,e7x294,e7x295,e7x246])))
 (.split (.leaf [e7x159,e7x184,e7x163,e7x164,e7x294,e7x183,e7x165])
 (.leaf [e7x159,e7x184,e7x163,e7x164,e7x294,e7x183,e7x165])
 (.leaf [e7x218,e7x184,e7x303,e7x294,e7x183,e7x165,e7x297,e7x170,e7x307,e7x298,e7x207,e7x311])
 (.leaf [e7x163,e7x303,e7x294,e7x183,e7x165]))
 (.split (.leaf [e7x194])
 (.split (.leaf [e7x194])
 (.leaf [e7x218,e7x184,e7x306,e7x303,e7x294,e7x295,e7x246])
 (.leaf [e7x194])
 (.leaf [e7x218,e7x184,e7x306,e7x303,e7x294,e7x199,e7x246]))
 (.leaf [e7x194])
 (.leaf [e7x218, e7x184, e7x306, e7x199, e7x246, e7x219, e7x297, e7x203, e7x298, e7x272, e7x388,
   e7x316, e7x317, e7x389, e7x390]))
 (.split (.leaf [e7x218, e7x184, e7x163, e7x303, e7x294, e7x199, e7x297, e7x313, e7x203, e7x298,
   e7x320, e7x172])
 (.leaf [e7x163,e7x303,e7x294,e7x183,e7x199])
 (.leaf [e7x218,e7x189,e7x163,e7x303,e7x182,e7x183,e7x199])
 (.leaf [e7x218,e7x189,e7x163,e7x303,e7x182,e7x183,e7x199])))
theorem okg7x1x1f5 : certify 7 ds7 9 true (0, 4, 4) (0, 0, -1) (1, 1, 0) g7x1x1f5 = true := by
  decide +kernel
end Sun273568.Panels
