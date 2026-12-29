/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568PanelMoves7

/-! # Panelg7x0x1 -/

@[expose] public section

namespace Sun273568.Panels


/-- Subdivision tree `g7x0x1f0` for the panelg7x0x1 case. -/
noncomputable def g7x0x1f0 : Tree := (.split (.split (.leaf [e7x157])
 (.leaf [e7x157])
 (.leaf [e7x157])
 (.leaf [e7x158]))
 (.split (.split (.leaf [e7x159,e7x160,e7x161,e7x162])
 (.leaf [e7x159, e7x163, e7x164, e7x165, e7x166, e7x167, e7x168, e7x169, e7x170, e7x171, e7x172,
   e7x173, e7x174, e7x175, e7x176, e7x177, e7x178, e7x179, e7x180])
 (.leaf [e7x159,e7x160,e7x161,e7x162])
 (.leaf [e7x159,e7x160,e7x161,e7x181]))
 (.leaf [e7x159,e7x163,e7x164,e7x182,e7x183,e7x165,e7x166])
 (.leaf [e7x159, e7x184, e7x163, e7x164, e7x183, e7x165, e7x167, e7x168, e7x185, e7x169, e7x170,
   e7x186, e7x175, e7x187, e7x179, e7x188])
 (.leaf [e7x159, e7x189, e7x163, e7x164, e7x182, e7x166, e7x167, e7x168, e7x169, e7x170, e7x190,
   e7x191, e7x176, e7x192, e7x180, e7x193]))
 (.leaf [e7x157])
 (.leaf [e7x158]))
theorem okg7x0x1f0 : certify 7 ds7 13 false (0, 4, 4) (1, 0, 0) (0, 1, 1) g7x0x1f0 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x1f1` for the panelg7x0x1 case. -/
noncomputable def g7x0x1f1 : Tree := (.split (.split (.leaf [e7x194])
 (.leaf [e7x194])
 (.leaf [e7x194])
 (.leaf [e7x195]))
 (.split (.split (.leaf [e7x196,e7x197,e7x198,e7x189])
 (.leaf [e7x189, e7x182, e7x183, e7x199, e7x200, e7x201, e7x202, e7x203, e7x204, e7x205, e7x206,
   e7x207, e7x208, e7x209, e7x210, e7x211, e7x212, e7x213, e7x214])
 (.leaf [e7x196,e7x215,e7x198,e7x189])
 (.leaf [e7x216,e7x197,e7x217,e7x189]))
 (.leaf [e7x189,e7x163,e7x164,e7x182,e7x183,e7x199,e7x200])
 (.leaf [e7x218, e7x189, e7x163, e7x182, e7x183, e7x199, e7x219, e7x201, e7x202, e7x203, e7x204,
   e7x220, e7x221, e7x211, e7x213, e7x222])
 (.leaf [e7x159, e7x189, e7x164, e7x182, e7x183, e7x200, e7x201, e7x202, e7x223, e7x203, e7x204,
   e7x224, e7x210, e7x212, e7x225, e7x226]))
 (.leaf [e7x194])
 (.leaf [e7x195]))
theorem okg7x0x1f1 : certify 7 ds7 13 false (0, 4, 4) (-1, 0, 0) (0, 1, 1) g7x0x1f1 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x1f2` for the panelg7x0x1 case. -/
noncomputable def g7x0x1f2 : Tree :=
  (.split (.split (.leaf [e7x227, e7x228, e7x229, e7x230, e7x231, e7x232, e7x233, e7x234, e7x235,
    e7x236, e7x237, e7x238, e7x239, e7x240, e7x241, e7x242, e7x243, e7x244, e7x245])
 (.leaf [e7x194])
 (.split (.leaf [e7x227,e7x228,e7x229,e7x246,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x235])
 (.leaf [e7x194])
 (.leaf [e7x194])
 (.leaf [e7x227,e7x229,e7x246,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248]))
 (.leaf [e7x227,e7x228,e7x249,e7x229,e7x246,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248]))
 (.leaf [e7x194])
 (.leaf [e7x157])
 (.split (.leaf [e7x227, e7x228, e7x249, e7x229, e7x246, e7x230, e7x247, e7x231, e7x232, e7x233,
   e7x234, e7x248])
 (.split (.leaf [e7x227,e7x229,e7x246,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248])
 (.leaf [e7x157])
 (.leaf [e7x157])
 (.leaf [e7x227,e7x249,e7x229,e7x246,e7x230,e7x247,e7x231,e7x232,e7x233,e7x248,e7x235]))
 (.leaf [e7x194])
 (.leaf [e7x227, e7x249, e7x229, e7x230, e7x247, e7x232, e7x233, e7x248, e7x235, e7x250, e7x251,
   e7x252, e7x253, e7x237, e7x240, e7x254, e7x255, e7x256, e7x257])))
theorem okg7x0x1f2 : certify 7 ds7 13 false (0, 4, 4) (0, 1, 0) (1, 0, 1) g7x0x1f2 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x1f3` for the panelg7x0x1 case. -/
noncomputable def g7x0x1f3 : Tree := (.split (.split (.leaf [e7x195])
 (.split (.leaf [e7x158])
 (.leaf [e7x159, e7x189, e7x182, e7x258, e7x259, e7x166, e7x167, e7x168, e7x260, e7x170, e7x190,
   e7x261, e7x262, e7x263, e7x176, e7x192])
 (.leaf [e7x159, e7x189, e7x264, e7x182, e7x258, e7x259, e7x166, e7x167, e7x168, e7x260, e7x170,
   e7x190, e7x263, e7x176, e7x192])
 (.leaf [e7x158]))
 (.split (.leaf [e7x158])
 (.leaf [e7x159, e7x189, e7x264, e7x182, e7x258, e7x259, e7x166, e7x167, e7x168, e7x260, e7x265,
   e7x190, e7x266, e7x263, e7x176])
 (.leaf [e7x159, e7x189, e7x264, e7x267, e7x182, e7x258, e7x268, e7x167, e7x168, e7x201, e7x269,
   e7x265, e7x266, e7x270, e7x271])
 (.leaf [e7x158]))
 (.leaf [e7x195]))
 (.split (.leaf [e7x159,e7x189,e7x163,e7x164,e7x182,e7x258,e7x259,e7x166])
 (.leaf [e7x159,e7x189,e7x163,e7x164,e7x182,e7x258,e7x165,e7x166])
 (.leaf [e7x264,e7x164,e7x182,e7x258,e7x165,e7x166])
 (.leaf [e7x159, e7x189, e7x264, e7x182, e7x258, e7x166, e7x167, e7x168, e7x201, e7x269, e7x272,
   e7x273, e7x208, e7x274]))
 (.split (.leaf [e7x159, e7x189, e7x264, e7x164, e7x258, e7x200, e7x275, e7x168, e7x201, e7x202,
   e7x171, e7x273, e7x276, e7x274])
 (.leaf [e7x264,e7x164,e7x182,e7x258,e7x199,e7x200])
 (.leaf [e7x159,e7x189,e7x264,e7x164,e7x182,e7x183,e7x199,e7x200])
 (.leaf [e7x159,e7x189,e7x264,e7x164,e7x182,e7x183,e7x268,e7x200]))
 (.split (.leaf [e7x195])
 (.split (.leaf [e7x195])
 (.leaf [e7x159, e7x189, e7x264, e7x164, e7x277, e7x258, e7x268, e7x275, e7x168, e7x201, e7x202,
   e7x265, e7x266, e7x278, e7x279])
 (.leaf [e7x159, e7x189, e7x264, e7x164, e7x258, e7x268, e7x200, e7x280, e7x201, e7x202, e7x265,
   e7x223, e7x266, e7x281, e7x212])
 (.leaf [e7x195]))
 (.split (.leaf [e7x195])
 (.leaf [e7x159, e7x189, e7x264, e7x164, e7x258, e7x268, e7x200, e7x280, e7x201, e7x202, e7x223,
   e7x203, e7x281, e7x212, e7x225])
 (.leaf [e7x159, e7x189, e7x264, e7x164, e7x268, e7x200, e7x280, e7x201, e7x202, e7x223, e7x203,
   e7x281, e7x282, e7x283, e7x212, e7x225])
 (.leaf [e7x195]))
 (.leaf [e7x195])))
theorem okg7x0x1f3 : certify 7 ds7 13 false (0, 4, 4) (0, -1, 0) (1, 0, 1) g7x0x1f3 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x1f4` for the panelg7x0x1 case. -/
noncomputable def g7x0x1f4 : Tree :=
  (.split (.split (.leaf [e7x227, e7x228, e7x249, e7x230, e7x247, e7x231, e7x234, e7x248, e7x235,
    e7x284, e7x285, e7x253, e7x237, e7x239, e7x241, e7x242, e7x286, e7x287, e7x288])
 (.leaf [e7x195])
 (.leaf [e7x227,e7x228,e7x249,e7x229,e7x268,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248])
 (.split (.leaf [e7x227,e7x228,e7x249,e7x268,e7x230,e7x247,e7x231,e7x233,e7x234,e7x248,e7x235])
 (.leaf [e7x195])
 (.leaf [e7x228,e7x249,e7x268,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248])
 (.leaf [e7x195])))
 (.leaf [e7x195])
 (.split (.leaf [e7x227, e7x228, e7x249, e7x229, e7x268, e7x230, e7x247, e7x231, e7x232, e7x233,
   e7x234, e7x248])
 (.split (.leaf [e7x228,e7x249,e7x268,e7x230,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248])
 (.leaf [e7x158])
 (.leaf [e7x228,e7x249,e7x229,e7x268,e7x247,e7x231,e7x232,e7x233,e7x234,e7x248,e7x235])
 (.leaf [e7x158]))
 (.leaf [e7x228, e7x249, e7x229, e7x247, e7x231, e7x232, e7x233, e7x234, e7x248, e7x250, e7x251,
   e7x253, e7x289, e7x239, e7x240, e7x290, e7x291, e7x292, e7x293])
 (.leaf [e7x195]))
 (.leaf [e7x158]))
theorem okg7x0x1f4 : certify 7 ds7 13 false (0, 4, 4) (0, 0, 1) (1, 1, 0) g7x0x1f4 = true := by
  decide +kernel
/-- Subdivision tree `g7x0x1f5` for the panelg7x0x1 case. -/
noncomputable def g7x0x1f5 : Tree := (.split (.split (.leaf [e7x194])
 (.split (.leaf [e7x157])
 (.leaf [e7x218, e7x184, e7x294, e7x295, e7x165, e7x296, e7x167, e7x185, e7x297, e7x170, e7x298,
   e7x299, e7x300, e7x301, e7x187, e7x302])
 (.leaf [e7x157])
 (.leaf [e7x218, e7x184, e7x303, e7x294, e7x295, e7x165, e7x296, e7x167, e7x185, e7x297, e7x170,
   e7x298, e7x299, e7x187, e7x302]))
 (.leaf [e7x194])
 (.split (.leaf [e7x157])
 (.leaf [e7x218, e7x184, e7x303, e7x294, e7x295, e7x165, e7x296, e7x304, e7x305, e7x185, e7x297,
   e7x170, e7x298, e7x299, e7x302])
 (.leaf [e7x157])
 (.leaf [e7x218, e7x184, e7x306, e7x303, e7x294, e7x295, e7x246, e7x304, e7x305, e7x297, e7x170,
   e7x307, e7x298, e7x308, e7x309])))
 (.split (.leaf [e7x159,e7x184,e7x163,e7x164,e7x294,e7x295,e7x165,e7x296])
 (.leaf [e7x159,e7x184,e7x163,e7x164,e7x294,e7x183,e7x165,e7x166])
 (.leaf [e7x218, e7x184, e7x303, e7x294, e7x183, e7x165, e7x297, e7x170, e7x307, e7x298, e7x207,
   e7x310, e7x311, e7x312])
 (.leaf [e7x163,e7x303,e7x294,e7x183,e7x165,e7x166]))
 (.split (.leaf [e7x194])
 (.split (.leaf [e7x194])
 (.leaf [e7x218, e7x184, e7x306, e7x303, e7x294, e7x295, e7x246, e7x304, e7x305, e7x297, e7x313,
   e7x203, e7x298, e7x314, e7x315])
 (.leaf [e7x194])
 (.leaf [e7x218, e7x184, e7x306, e7x303, e7x294, e7x199, e7x246, e7x219, e7x304, e7x305, e7x297,
   e7x203, e7x298, e7x316, e7x317]))
 (.leaf [e7x194])
 (.split (.leaf [e7x194])
 (.leaf [e7x218, e7x184, e7x306, e7x303, e7x294, e7x199, e7x246, e7x219, e7x202, e7x297, e7x203,
   e7x298, e7x316, e7x221, e7x317])
 (.leaf [e7x194])
 (.leaf [e7x218, e7x184, e7x306, e7x303, e7x199, e7x246, e7x219, e7x202, e7x297, e7x203, e7x298,
   e7x318, e7x319, e7x316, e7x221, e7x317])))
 (.split (.leaf [e7x218, e7x184, e7x163, e7x303, e7x294, e7x199, e7x297, e7x313, e7x203, e7x298,
   e7x320, e7x310, e7x172, e7x312])
 (.leaf [e7x163,e7x303,e7x294,e7x183,e7x199,e7x200])
 (.leaf [e7x218,e7x189,e7x306,e7x303,e7x182,e7x183,e7x199,e7x246])
 (.leaf [e7x218,e7x189,e7x163,e7x303,e7x182,e7x183,e7x199,e7x200])))
theorem okg7x0x1f5 : certify 7 ds7 13 false (0, 4, 4) (0, 0, -1) (1, 1, 0) g7x0x1f5 = true := by
  decide +kernel
end Sun273568.Panels
