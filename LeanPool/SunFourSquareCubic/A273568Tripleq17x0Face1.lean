/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x0f1` for the tripleq17x0face1 case. -/
noncomputable def q17x0f1 : Tree :=
  (.split [] (.split [o17x232, o17x233, o17x234, o17x235, o17x236, o17x237, o17x238, o17x239,
    o17x240, o17x241, o17x242, o17x243, o17x244, o17x245, o17x246, o17x247, o17x248, o17x249,
    o17x250, o17x251, o17x252, o17x253, o17x254, o17x255, o17x256, o17x257, o17x258, o17x259,
    o17x260] (.leaf [o17x261])
 (.leaf [o17x261])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x262, o17x263, o17x264, o17x265, o17x266, o17x267, o17x268, o17x242, o17x269,
   o17x270, o17x271, o17x272, o17x273, o17x274, o17x275, o17x276, o17x277, o17x278, o17x279,
   o17x280, o17x281, o17x282, o17x283, o17x284, o17x285, o17x286, o17x287, o17x288, o17x289,
   o17x290, o17x291, o17x292, o17x293, o17x294, o17x295, o17x296, o17x297] (.split [o17x298,
   o17x299, o17x300, o17x301, o17x302, o17x303, o17x304, o17x163, o17x305, o17x306, o17x307,
   o17x308, o17x309, o17x247, o17x310, o17x311, o17x312, o17x249, o17x313, o17x145, o17x314,
   o17x315, o17x316, o17x317, o17x318, o17x319, o17x320, o17x321, o17x322, o17x323] (.leaf
   [o17x261])
 (.split [o17x324, o17x325, o17x326, o17x131, o17x327, o17x328, o17x329, o17x330, o17x168,
   o17x134, o17x331, o17x332, o17x333, o17x334, o17x335, o17x336, o17x337, o17x338] (.leaf
   [o17x261])
 (.leaf [o17x339,o17x161,o17x340,o17x341])
 (.leaf [o17x342])
 (.leaf [o17x261]))
 (.split [o17x233, o17x342, o17x326, o17x131, o17x343, o17x344, o17x330, o17x345, o17x346,
   o17x347, o17x348, o17x335, o17x349, o17x337, o17x350] (.leaf [o17x339, o17x336, o17x351])
 (.leaf [o17x166,o17x329,o17x333,o17x334])
 (.leaf [o17x352,o17x333,o17x353])
 (.leaf [o17x339,o17x327,o17x332,o17x351]))
 (.leaf [o17x261]))
 (.split [o17x354, o17x301, o17x324, o17x325, o17x97, o17x327, o17x161, o17x328, o17x330,
   o17x192, o17x355, o17x356, o17x153, o17x357, o17x358, o17x359, o17x103, o17x360, o17x361,
   o17x174, o17x309, o17x362, o17x363, o17x171, o17x364, o17x365, o17x334, o17x366, o17x312,
   o17x87, o17x367, o17x348, o17x336, o17x337, o17x319, o17x368] (.split [o17x300, o17x369,
   o17x302, o17x370, o17x371, o17x245, o17x139, o17x247, o17x313, o17x372, o17x373, o17x338]
   (.leaf [o17x298, o17x299, o17x131, o17x374])
 (.leaf [o17x172,o17x374])
 (.leaf [o17x326,o17x131])
 (.leaf [o17x375,o17x374]))
 (.split [o17x172, o17x30, o17x300, o17x369, o17x114, o17x167, o17x370, o17x72, o17x376, o17x186,
   o17x374] (.leaf [])
 (.leaf [o17x127])
 (.leaf [o17x131])
 (.leaf []))
 (.split [o17x131, o17x114, o17x302, o17x162, o17x371, o17x104, o17x139, o17x372, o17x377] (.leaf
   [o17x172, o17x378])
 (.leaf [o17x172,o17x378])
 (.leaf [o17x172,o17x378])
 (.leaf [o17x172,o17x30,o17x369,o17x338,o17x374]))
 (.split [o17x172, o17x30, o17x300, o17x369, o17x370, o17x72, o17x247, o17x376, o17x338, o17x374]
   (.leaf [o17x159])
 (.leaf [])
 (.leaf [o17x186])
 (.leaf [o17x159])))
 (.split [o17x300, o17x301, o17x325, o17x326, o17x131, o17x302, o17x379, o17x328, o17x166,
   o17x344, o17x330, o17x192, o17x303, o17x238, o17x345, o17x168, o17x134, o17x306, o17x358,
   o17x359, o17x103, o17x139, o17x174, o17x142, o17x247, o17x171, o17x365, o17x312, o17x380,
   o17x348, o17x381, o17x372, o17x382, o17x349, o17x337, o17x318, o17x319, o17x383, o17x353,
   o17x350, o17x384] (.split [o17x378, o17x298, o17x299, o17x352, o17x347, o17x321] (.leaf
   [o17x342, o17x185, o17x310])
 (.leaf [o17x324,o17x185])
 (.leaf [o17x185,o17x310])
 (.leaf [o17x324]))
 (.split [o17x378, o17x354, o17x352, o17x324, o17x185, o17x357, o17x224, o17x223, o17x104,
   o17x385, o17x334, o17x386] (.leaf [o17x298])
 (.leaf [o17x180])
 (.leaf [o17x180])
 (.leaf [o17x371]))
 (.split [o17x378,o17x298,o17x299,o17x352,o17x324,o17x185,o17x310,o17x164] (.leaf [])
 (.leaf [o17x354])
 (.leaf [o17x354])
 (.leaf [o17x354]))
 (.split [o17x298, o17x299, o17x324, o17x97, o17x327, o17x304, o17x357, o17x309, o17x334,
   o17x320] (.leaf [o17x370, o17x305, o17x223])
 (.leaf [o17x378,o17x354,o17x361])
 (.leaf [o17x378])
 (.leaf [o17x370,o17x361,o17x338])))
 (.split [o17x159, o17x300, o17x325, o17x369, o17x327, o17x379, o17x329, o17x330, o17x387,
   o17x304, o17x168, o17x331, o17x306, o17x371, o17x308, o17x309, o17x247, o17x340, o17x363,
   o17x388, o17x389, o17x341, o17x334, o17x375, o17x390, o17x348, o17x335, o17x336, o17x313,
   o17x314, o17x315, o17x337] (.leaf [o17x261])
 (.split [o17x391,o17x161,o17x302,o17x328,o17x133,o17x192,o17x358] (.leaf [o17x261])
 (.leaf [o17x172])
 (.leaf [o17x354])
 (.leaf []))
 (.leaf [o17x261])
 (.leaf [o17x261])))
 (.split [o17x233, o17x392, o17x326, o17x302, o17x393, o17x394, o17x235, o17x344, o17x303,
   o17x238, o17x395, o17x310, o17x311, o17x277, o17x396, o17x278, o17x397, o17x398, o17x399,
   o17x400, o17x401, o17x402, o17x403, o17x404, o17x349, o17x405, o17x406, o17x255, o17x319,
   o17x407, o17x408, o17x409, o17x410, o17x411, o17x412] (.leaf [o17x261])
 (.split [o17x378, o17x298, o17x352, o17x131, o17x328, o17x413, o17x414, o17x345, o17x346,
   o17x415, o17x242, o17x185, o17x163, o17x243, o17x307, o17x416, o17x271, o17x347, o17x273,
   o17x335, o17x282, o17x290, o17x353, o17x350] (.split [o17x234, o17x343, o17x417, o17x418,
   o17x383] (.leaf [o17x228])
 (.leaf [o17x228])
 (.leaf [o17x228])
 (.leaf []))
 (.split [o17x114,o17x419,o17x420,o17x348,o17x381,o17x383] (.leaf [o17x418])
 (.leaf [o17x354])
 (.leaf [o17x181])
 (.leaf []))
 (.leaf [o17x228,o17x343,o17x419,o17x182,o17x418])
 (.split [o17x343,o17x348,o17x418,o17x383] (.leaf [o17x417,o17x381])
 (.leaf [o17x264,o17x381])
 (.leaf [o17x420,o17x417])
 (.leaf [o17x264,o17x381])))
 (.split [o17x378, o17x352, o17x228, o17x131, o17x343, o17x263, o17x419, o17x379, o17x328,
   o17x421, o17x414, o17x345, o17x346, o17x185, o17x182, o17x224, o17x416, o17x347, o17x417,
   o17x422, o17x423, o17x418, o17x424] (.leaf [o17x261])
 (.leaf [o17x128,o17x290,o17x353])
 (.leaf [o17x261])
 (.leaf [o17x234,o17x290]))
 (.split [o17x298, o17x234, o17x342, o17x220, o17x343, o17x263, o17x421, o17x346, o17x242,
   o17x269, o17x305, o17x347, o17x273, o17x425, o17x281, o17x418] (.split [o17x232, o17x339,
   o17x239, o17x250, o17x426] (.leaf [o17x261])
 (.leaf [o17x427])
 (.leaf [o17x261])
 (.leaf [o17x428]))
 (.split [o17x264, o17x330, o17x345, o17x163, o17x282, o17x290, o17x351] (.leaf [o17x232,
   o17x339, o17x250, o17x260])
 (.leaf [o17x378,o17x352,o17x381,o17x384])
 (.leaf [o17x378,o17x352,o17x414])
 (.leaf [o17x339,o17x268,o17x381,o17x384]))
 (.split [o17x378,o17x352,o17x414,o17x185,o17x282,o17x258] (.leaf [o17x232])
 (.leaf [o17x417])
 (.leaf [o17x232])
 (.leaf [o17x232]))
 (.split [o17x232,o17x339,o17x304,o17x239,o17x163] (.leaf [o17x261])
 (.leaf [])
 (.leaf [o17x250])
 (.leaf [o17x261]))))
 (.leaf [o17x261]))
theorem okq17x0f1 : (covered 17 dirs17 (0, 1, 3) (-1, 0, 0) (0, 1, 1) q17x0f1 |||
  (sunMask% [
      "8z27/5z25/8z59/1z335/4z72/2z86/800002z167/cz10/2z46/8z171/404z19/2z267/4z13/8z",
      "700/4z649/1z86/8z337/8008008z54/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
