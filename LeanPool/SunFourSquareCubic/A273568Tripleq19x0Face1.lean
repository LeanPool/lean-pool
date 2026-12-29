/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x0f1` for the tripleq19x0face1 case. -/
noncomputable def q19x0f1 : Tree :=
  (.split [] (.split [o19x237, o19x238, o19x239, o19x240, o19x241, o19x242, o19x243, o19x244,
    o19x245, o19x246, o19x247, o19x248, o19x249, o19x250, o19x251, o19x252, o19x253, o19x254,
    o19x255, o19x256, o19x257, o19x258, o19x259, o19x260, o19x261] (.leaf [o19x262])
 (.leaf [o19x262])
 (.leaf [o19x262])
 (.leaf [o19x262]))
 (.split [o19x151, o19x153, o19x263, o19x264, o19x265, o19x243, o19x266, o19x267, o19x268,
   o19x269, o19x270, o19x271, o19x272, o19x273, o19x274, o19x275, o19x276, o19x277, o19x278,
   o19x279, o19x280, o19x251, o19x281, o19x282, o19x283, o19x284, o19x255, o19x285, o19x286,
   o19x287, o19x288, o19x289, o19x290, o19x291, o19x292, o19x293, o19x294, o19x295, o19x296,
   o19x297, o19x298, o19x299, o19x300, o19x301] (.split [o19x302, o19x303, o19x304, o19x305,
   o19x306, o19x307, o19x308, o19x309, o19x310, o19x311, o19x312, o19x313, o19x314, o19x315,
   o19x316, o19x317, o19x249, o19x318, o19x319, o19x320, o19x321, o19x322, o19x323, o19x324]
   (.leaf [o19x262])
 (.split [o19x325, o19x326, o19x327, o19x328, o19x329, o19x330, o19x154, o19x132, o19x246,
   o19x331, o19x332, o19x333, o19x334, o19x335, o19x336, o19x337, o19x338] (.leaf [o19x262])
 (.leaf [o19x339,o19x340,o19x341,o19x342,o19x343])
 (.leaf [o19x344,o19x340,o19x345,o19x254,o19x343,o19x346])
 (.leaf [o19x262]))
 (.split [o19x238, o19x344, o19x326, o19x340, o19x327, o19x345, o19x330, o19x246, o19x332,
   o19x347, o19x348, o19x333, o19x254, o19x336, o19x343] (.leaf [o19x339, o19x349, o19x350,
   o19x351, o19x352, o19x353, o19x261])
 (.leaf [o19x172,o19x354,o19x329,o19x355,o19x335,o19x356])
 (.leaf [o19x357,o19x354,o19x351,o19x356])
 (.leaf [o19x339,o19x328,o19x349,o19x329,o19x358]))
 (.leaf [o19x262]))
 (.split [o19x359, o19x305, o19x325, o19x172, o19x360, o19x306, o19x327, o19x328, o19x307,
   o19x361, o19x309, o19x311, o19x329, o19x362, o19x165, o19x363, o19x132, o19x246, o19x331,
   o19x364, o19x96, o19x365, o19x366, o19x367, o19x368, o19x333, o19x369, o19x334, o19x335,
   o19x318, o19x370, o19x371, o19x372, o19x224, o19x337, o19x343, o19x373, o19x374] (.split
   [o19x304, o19x340, o19x341, o19x314, o19x375, o19x376, o19x332, o19x377, o19x378] (.leaf
   [o19x302, o19x303, o19x317])
 (.leaf [o19x158,o19x26])
 (.leaf [])
 (.leaf [o19x26]))
 (.split [o19x158,o19x26,o19x304,o19x341,o19x314,o19x379] (.leaf [])
 (.leaf [o19x27])
 (.leaf [o19x27])
 (.leaf [o19x27]))
 (.split [o19x340,o19x314,o19x98,o19x379,o19x380] (.leaf [o19x158,o19x381,o19x375])
 (.leaf [o19x158,o19x381,o19x382])
 (.leaf [o19x158,o19x381,o19x357,o19x345])
 (.leaf [o19x158,o19x26,o19x304,o19x341]))
 (.split [o19x158,o19x26,o19x304,o19x341,o19x376] (.leaf [o19x150])
 (.leaf [o19x261])
 (.leaf [o19x314])
 (.leaf [o19x150])))
 (.split [o19x304, o19x305, o19x172, o19x326, o19x340, o19x306, o19x327, o19x308, o19x309,
   o19x311, o19x314, o19x246, o19x375, o19x367, o19x383, o19x333, o19x355, o19x318, o19x370,
   o19x371, o19x372, o19x320, o19x224, o19x384, o19x337, o19x343, o19x373, o19x346] (.split
   [o19x381, o19x302, o19x303, o19x357, o19x307, o19x345, o19x347, o19x317, o19x319, o19x356]
   (.leaf [o19x344, o19x351, o19x348, o19x369])
 (.leaf [o19x325,o19x363,o19x331,o19x335,o19x382])
 (.leaf [o19x351,o19x348,o19x369])
 (.leaf [o19x325,o19x363,o19x348]))
 (.split [o19x381, o19x359, o19x357, o19x325, o19x307, o19x361, o19x345, o19x331, o19x364,
   o19x365, o19x369, o19x335, o19x379, o19x382] (.leaf [o19x302])
 (.leaf [o19x96])
 (.leaf [])
 (.leaf [o19x328,o19x96]))
 (.split [o19x381, o19x302, o19x303, o19x357, o19x325, o19x345, o19x312, o19x363, o19x347,
   o19x342, o19x335, o19x382] (.leaf [o19x307, o19x351])
 (.leaf [o19x307,o19x331])
 (.leaf [o19x351,o19x385])
 (.leaf [o19x307,o19x331]))
 (.split [o19x302, o19x303, o19x325, o19x307, o19x329, o19x312, o19x165, o19x363, o19x331,
   o19x342, o19x335, o19x249] (.leaf [o19x357, o19x328, o19x345, o19x317, o19x319, o19x254])
 (.leaf [o19x381,o19x359,o19x328,o19x345])
 (.leaf [o19x381,o19x357,o19x345,o19x317,o19x356])
 (.leaf [o19x328,o19x310,o19x369,o19x317])))
 (.split [o19x150, o19x304, o19x386, o19x327, o19x328, o19x307, o19x361, o19x242, o19x310,
   o19x311, o19x329, o19x341, o19x154, o19x363, o19x387, o19x132, o19x388, o19x364, o19x134,
   o19x389, o19x390, o19x377, o19x333, o19x334, o19x335, o19x318, o19x391, o19x392] (.leaf
   [o19x262])
 (.split [o19x393, o19x394, o19x360, o19x121, o19x395, o19x309, o19x369, o19x396, o19x397] (.leaf
   [o19x262])
 (.leaf [o19x158])
 (.leaf [o19x359,o19x26,o19x180])
 (.leaf [o19x26,o19x180,o19x398,o19x399,o19x177]))
 (.leaf [o19x262])
 (.leaf [o19x262])))
 (.split [o19x238, o19x400, o19x326, o19x308, o19x309, o19x401, o19x402, o19x354, o19x312,
   o19x403, o19x350, o19x314, o19x268, o19x246, o19x269, o19x404, o19x405, o19x406, o19x407,
   o19x332, o19x347, o19x408, o19x409, o19x318, o19x371, o19x251, o19x410, o19x411, o19x412,
   o19x254, o19x289, o19x337, o19x413, o19x414, o19x260, o19x415] (.leaf [o19x262])
 (.split [o19x381, o19x302, o19x357, o19x340, o19x263, o19x306, o19x264, o19x416, o19x345,
   o19x417, o19x418, o19x267, o19x419, o19x420, o19x351, o19x220, o19x421, o19x272, o19x274,
   o19x383, o19x369, o19x385, o19x422, o19x356] (.split [o19x239, o19x423, o19x317, o19x283,
   o19x424] (.leaf [o19x344, o19x229])
 (.leaf [o19x229])
 (.leaf [o19x229,o19x425])
 (.leaf [o19x344,o19x352,o19x319]))
 (.split [o19x172,o19x243,o19x426,o19x273,o19x427,o19x382] (.leaf [o19x229])
 (.leaf [o19x359,o19x428,o19x229])
 (.leaf [o19x428,o19x229,o19x429])
 (.leaf [o19x307,o19x284]))
 (.split [o19x229,o19x243,o19x218,o19x426,o19x429,o19x424] (.leaf [o19x348,o19x430])
 (.leaf [o19x428])
 (.leaf [o19x428,o19x431])
 (.leaf [o19x239]))
 (.split [o19x307, o19x330, o19x426, o19x273, o19x348, o19x317, o19x427] (.leaf [o19x239,
   o19x344, o19x319, o19x424])
 (.leaf [o19x319])
 (.leaf [o19x239,o19x424])
 (.leaf [o19x344,o19x319])))
 (.split [o19x381, o19x357, o19x229, o19x432, o19x340, o19x327, o19x212, o19x433, o19x345,
   o19x425, o19x434, o19x267, o19x435, o19x203, o19x431, o19x436, o19x348, o19x430, o19x250,
   o19x138, o19x437, o19x438, o19x422, o19x356] (.leaf [o19x262])
 (.split [o19x428,o19x263,o19x306,o19x417,o19x439] (.leaf [o19x302,o19x440])
 (.leaf [])
 (.leaf [])
 (.leaf [o19x302]))
 (.leaf [o19x262])
 (.split [o19x302,o19x239,o19x263,o19x306,o19x440,o19x417,o19x441] (.leaf [o19x262])
 (.leaf [o19x344])
 (.leaf [o19x262])
 (.leaf [o19x344])))
 (.split [o19x302, o19x239, o19x344, o19x206, o19x442, o19x306, o19x240, o19x307, o19x245,
   o19x317, o19x427, o19x249, o19x283, o19x319, o19x253, o19x443, o19x255, o19x424, o19x444]
   (.split [o19x237, o19x339, o19x340, o19x425, o19x258] (.leaf [o19x262])
 (.leaf [o19x310])
 (.leaf [o19x262])
 (.leaf [o19x310,o19x445]))
 (.split [o19x340, o19x311, o19x417, o19x418, o19x419, o19x274, o19x446, o19x447, o19x356] (.leaf
   [o19x339])
 (.leaf [o19x381,o19x357])
 (.leaf [o19x381,o19x357])
 (.leaf [o19x339,o19x310,o19x330]))
 (.leaf [o19x381,o19x357,o19x417,o19x418,o19x441,o19x448,o19x356])
 (.split [o19x237,o19x339,o19x310,o19x294] (.leaf [o19x262])
 (.leaf [o19x340,o19x418])
 (.leaf [o19x340,o19x418])
 (.leaf [o19x262]))))
 (.leaf [o19x262]))
theorem okq19x0f1 : (covered 19 dirs19 (0, 1, 3) (-1, 0, 0) (0, 1, 1) q19x0f1 |||
  (sunMask% [
      "8088z11/1z22/1z10/22z35/4z12/8z94/8000000010205z19/150000000420040001000000008",
      "z22/4z56/20082z10/104z174/2a2z31/4414402001z135/1z24/4z46/14z27/1z159/2z261/4z",
      "23/1z26/8804z26/2040000000001z130/41z12/4z34/4000000004z132/1z22/4z142/8z140/4",
      "2z52/2z139/800800000004z69/12000008z101/8108z360/1000000004z12/81z24/1z52/2z87",
      "/1z49/108z17/2z276/2z141/2z273/46z482/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
