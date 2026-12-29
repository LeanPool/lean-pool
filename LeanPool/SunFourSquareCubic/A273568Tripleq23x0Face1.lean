/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x0f1` for the tripleq23x0face1 case. -/
noncomputable def q23x0f1 : Tree :=
  (.split [] (.split [o23x303, o23x304, o23x305, o23x306, o23x307, o23x308, o23x309, o23x310,
    o23x311, o23x312, o23x313, o23x314, o23x315, o23x316, o23x317, o23x318, o23x319, o23x320,
    o23x321, o23x322, o23x323, o23x324, o23x325, o23x326, o23x327, o23x328, o23x329, o23x330,
    o23x331, o23x332, o23x333] (.leaf [o23x334])
 (.leaf [o23x334])
 (.leaf [o23x334])
 (.leaf [o23x334]))
 (.split [o23x200, o23x335, o23x336, o23x337, o23x338, o23x308, o23x339, o23x340, o23x341,
   o23x311, o23x342, o23x343, o23x318, o23x344, o23x345, o23x346, o23x347, o23x348, o23x349,
   o23x350, o23x351, o23x352, o23x353, o23x354, o23x355, o23x356, o23x207, o23x357, o23x358,
   o23x359, o23x360, o23x361, o23x362, o23x363, o23x364, o23x365, o23x366, o23x367, o23x368,
   o23x369, o23x370, o23x371, o23x372, o23x373, o23x374, o23x375, o23x376, o23x377, o23x378]
   (.split [o23x379, o23x380, o23x381, o23x382, o23x383, o23x384, o23x385, o23x386, o23x387,
   o23x388, o23x389, o23x390, o23x391, o23x392, o23x393, o23x394, o23x395, o23x396, o23x397,
   o23x398, o23x399, o23x400, o23x401, o23x402, o23x403, o23x404, o23x405, o23x406, o23x208,
   o23x407, o23x408, o23x409, o23x410, o23x411, o23x412, o23x413, o23x414, o23x415, o23x416,
   o23x417, o23x418, o23x419, o23x420, o23x421, o23x422, o23x423, o23x424, o23x425] (.leaf
   [o23x334])
 (.split [o23x426, o23x427, o23x173, o23x428, o23x174, o23x429, o23x430, o23x431, o23x432,
   o23x433, o23x434, o23x435, o23x436, o23x437, o23x438, o23x234, o23x439, o23x212, o23x440,
   o23x441, o23x442, o23x443] (.leaf [o23x334])
 (.leaf [o23x444,o23x445,o23x446,o23x447,o23x448])
 (.leaf [o23x307,o23x445,o23x446,o23x449,o23x450,o23x448])
 (.leaf [o23x334]))
 (.split [o23x304, o23x451, o23x307, o23x173, o23x452, o23x428, o23x174, o23x429, o23x431,
   o23x432, o23x433, o23x453, o23x434, o23x438, o23x454, o23x455, o23x456, o23x457, o23x441,
   o23x458, o23x459, o23x460, o23x461, o23x450, o23x448] (.leaf [o23x444, o23x462, o23x435])
 (.leaf [o23x436,o23x234,o23x439,o23x449,o23x463,o23x442])
 (.leaf [o23x464,o23x269,o23x465,o23x466])
 (.leaf [o23x444,o23x435,o23x436,o23x234,o23x439,o23x442]))
 (.leaf [o23x334]))
 (.split [o23x467, o23x382, o23x426, o23x427, o23x173, o23x128, o23x129, o23x174, o23x445,
   o23x384, o23x385, o23x430, o23x386, o23x431, o23x432, o23x389, o23x434, o23x436, o23x437,
   o23x438, o23x446, o23x392, o23x395, o23x396, o23x397, o23x234, o23x175, o23x176, o23x398,
   o23x468, o23x402, o23x290, o23x439, o23x469, o23x470, o23x471, o23x472, o23x473, o23x208,
   o23x409, o23x474, o23x475, o23x449, o23x476, o23x477, o23x415, o23x416, o23x442, o23x478,
   o23x479, o23x229, o23x443, o23x480, o23x424] (.split [o23x381, o23x388, o23x433, o23x481,
   o23x482, o23x483, o23x394, o23x440, o23x484, o23x327, o23x413, o23x485, o23x417, o23x486,
   o23x421] (.leaf [o23x379, o23x380, o23x429, o23x487, o23x447, o23x408, o23x448])
 (.leaf [o23x215,o23x32,o23x488,o23x489,o23x487,o23x447,o23x448])
 (.leaf [o23x429,o23x319,o23x490,o23x448])
 (.leaf [o23x32,o23x488,o23x489,o23x393,o23x487,o23x447,o23x411]))
 (.split [o23x215, o23x32, o23x381, o23x488, o23x243, o23x481, o23x482, o23x487, o23x152,
   o23x491, o23x492] (.leaf [o23x388, o23x394, o23x447, o23x417])
 (.leaf [o23x447,o23x123,o23x493])
 (.leaf [o23x388,o23x394])
 (.leaf [o23x447,o23x123,o23x417]))
 (.split [o23x429, o23x388, o23x433, o23x481, o23x482, o23x319, o23x394, o23x484, o23x327,
   o23x152, o23x485, o23x448, o23x494] (.leaf [o23x215, o23x495, o23x381])
 (.leaf [o23x215,o23x495,o23x146,o23x492])
 (.leaf [o23x215,o23x495,o23x464,o23x428,o23x453,o23x146])
 (.leaf [o23x215,o23x32,o23x381,o23x488,o23x487]))
 (.split [o23x215, o23x32, o23x381, o23x496, o23x388, o23x310, o23x481, o23x482, o23x489,
   o23x497, o23x487, o23x447] (.leaf [o23x199])
 (.leaf [])
 (.leaf [])
 (.leaf [o23x199,o23x498])))
 (.split [o23x381, o23x382, o23x173, o23x128, o23x129, o23x428, o23x174, o23x429, o23x384,
   o23x385, o23x388, o23x431, o23x499, o23x432, o23x433, o23x434, o23x436, o23x438, o23x319,
   o23x320, o23x483, o23x395, o23x397, o23x468, o23x402, o23x290, o23x404, o23x469, o23x456,
   o23x500, o23x501, o23x181, o23x473, o23x208, o23x502, o23x408, o23x503, o23x504, o23x327,
   o23x477, o23x413, o23x490, o23x485, o23x415, o23x416, o23x448, o23x505, o23x479, o23x494,
   o23x506, o23x507, o23x508, o23x509, o23x510, o23x443, o23x480, o23x424] (.split [o23x495,
   o23x379, o23x380, o23x464, o23x269, o23x307, o23x398, o23x400, o23x511, o23x457, o23x512]
   (.leaf [o23x175])
 (.leaf [o23x426])
 (.leaf [o23x175])
 (.leaf [o23x426]))
 (.split [o23x495, o23x467, o23x464, o23x426, o23x445, o23x386, o23x453, o23x234, o23x407] (.leaf
   [o23x379, o23x380, o23x269])
 (.leaf [o23x269])
 (.leaf [o23x269])
 (.leaf [o23x430,o23x471,o23x421,o23x229]))
 (.split [o23x495,o23x379,o23x380,o23x464,o23x426,o23x269] (.leaf [o23x457])
 (.leaf [o23x457])
 (.leaf [o23x457])
 (.leaf [o23x457]))
 (.split [o23x379, o23x380, o23x426, o23x513, o23x445, o23x430, o23x386, o23x482, o23x234,
   o23x175, o23x398, o23x400, o23x212, o23x449, o23x442, o23x478] (.leaf [o23x464, o23x307,
   o23x453, o23x440, o23x417])
 (.leaf [o23x495,o23x453])
 (.leaf [o23x495,o23x464,o23x269])
 (.leaf [o23x440,o23x417])))
 (.split [o23x199, o23x381, o23x427, o23x173, o23x383, o23x430, o23x386, o23x514, o23x388,
   o23x431, o23x310, o23x432, o23x481, o23x390, o23x435, o23x436, o23x437, o23x438, o23x392,
   o23x483, o23x393, o23x396, o23x141, o23x234, o23x398, o23x399, o23x468, o23x402, o23x497,
   o23x487, o23x405, o23x472, o23x515, o23x440, o23x516, o23x447, o23x409, o23x474, o23x484,
   o23x517, o23x441, o23x518, o23x477, o23x519, o23x520, o23x463, o23x415] (.leaf [o23x334])
 (.split [o23x521, o23x522, o23x496, o23x174, o23x445, o23x384, o23x204, o23x434, o23x446,
   o23x290, o23x416] (.leaf [o23x334])
 (.leaf [o23x215])
 (.leaf [o23x32,o23x397,o23x470])
 (.leaf [o23x32,o23x397,o23x195]))
 (.leaf [o23x334])
 (.leaf [o23x334])))
 (.split [o23x304, o23x523, o23x307, o23x428, o23x383, o23x429, o23x384, o23x385, o23x524,
   o23x387, o23x388, o23x453, o23x344, o23x525, o23x320, o23x526, o23x397, o23x403, o23x527,
   o23x457, o23x528, o23x500, o23x512, o23x529, o23x530, o23x531, o23x359, o23x361, o23x408,
   o23x532, o23x367, o23x368, o23x441, o23x533, o23x476, o23x411, o23x534, o23x535, o23x536,
   o23x537, o23x490, o23x415, o23x416, o23x420, o23x538, o23x539, o23x332, o23x540, o23x333,
   o23x425] (.leaf [o23x334])
 (.split [o23x495, o23x379, o23x464, o23x269, o23x335, o23x174, o23x541, o23x542, o23x339,
   o23x341, o23x311, o23x465, o23x342, o23x438, o23x543, o23x544, o23x511, o23x404, o23x406,
   o23x357, o23x502, o23x503, o23x365, o23x504, o23x545, o23x509, o23x480, o23x424] (.split
   [o23x305, o23x169, o23x546, o23x454, o23x401] (.leaf [o23x451, o23x296])
 (.leaf [o23x296,o23x348,o23x276])
 (.leaf [o23x296,o23x280,o23x276,o23x547])
 (.leaf [o23x451,o23x317]))
 (.split [o23x129, o23x482, o23x436, o23x175, o23x548, o23x276, o23x362, o23x366, o23x508,
   o23x443] (.leaf [o23x296, o23x400])
 (.leaf [o23x467,o23x296])
 (.leaf [o23x296,o23x549,o23x272])
 (.leaf [o23x400]))
 (.split [o23x296,o23x169,o23x280,o23x436,o23x550,o23x276,o23x547,o23x272] (.leaf [])
 (.leaf [o23x551])
 (.leaf [o23x551])
 (.leaf [o23x305]))
 (.split [o23x280,o23x317,o23x400,o23x401,o23x402,o23x348,o23x366] (.leaf [o23x305])
 (.leaf [o23x175,o23x468,o23x443])
 (.leaf [o23x305,o23x276])
 (.leaf [o23x451,o23x552])))
 (.split [o23x495, o23x464, o23x296, o23x269, o23x169, o23x541, o23x273, o23x542, o23x341,
   o23x546, o23x553, o23x465, o23x342, o23x554, o23x436, o23x454, o23x555, o23x319, o23x556,
   o23x550, o23x543, o23x401, o23x557, o23x404, o23x558, o23x559, o23x503, o23x560, o23x561,
   o23x562, o23x466, o23x547] (.leaf [o23x334])
 (.split [o23x551,o23x178,o23x563,o23x276,o23x424] (.leaf [o23x379,o23x427,o23x564,o23x406])
 (.leaf [o23x335])
 (.leaf [o23x427,o23x565,o23x566])
 (.leaf [o23x335]))
 (.leaf [o23x334])
 (.split [o23x379,o23x305,o23x311,o23x406] (.leaf [o23x334])
 (.leaf [o23x335,o23x276])
 (.leaf [o23x334])
 (.leaf [o23x451,o23x567])))
 (.split [o23x379, o23x305, o23x451, o23x271, o23x568, o23x386, o23x339, o23x340, o23x310,
   o23x341, o23x311, o23x553, o23x342, o23x391, o23x454, o23x317, o23x400, o23x401, o23x405,
   o23x406, o23x357, o23x569, o23x208, o23x370, o23x448, o23x570, o23x378] (.split [o23x303,
   o23x444, o23x462, o23x314, o23x571] (.leaf [o23x334])
 (.leaf [o23x502,o23x503,o23x419])
 (.leaf [o23x334])
 (.leaf [o23x312]))
 (.split [o23x269, o23x335, o23x452, o23x434, o23x502, o23x503, o23x371, o23x572, o23x424] (.leaf
   [o23x303, o23x444, o23x573])
 (.leaf [o23x495,o23x464])
 (.leaf [o23x495,o23x464])
 (.leaf [o23x444,o23x573]))
 (.split [o23x495,o23x464,o23x269,o23x502,o23x503,o23x567] (.leaf [o23x303])
 (.leaf [])
 (.leaf [o23x303])
 (.leaf [o23x303]))
 (.split [o23x303,o23x444,o23x314,o23x402,o23x419,o23x572] (.leaf [o23x334])
 (.leaf [o23x462,o23x392])
 (.leaf [o23x462,o23x502,o23x503])
 (.leaf [o23x334]))))
 (.leaf [o23x334]))
theorem okq23x0f1 : (covered 23 dirs23 (0, 1, 3) (-1, 0, 0) (0, 1, 1) q23x0f1 |||
  (sunMask% [
      "200008000001801z20/4z27/4z219/8008z27/8z860/cz36/2z191/2z205/2z69/2z209/4z37/1",
      "z27/2z33/800400001z19/4z333/88z12/2z37/1z279/98z61/2z140/108z36/8z29/1008z410/",
      "90824z23/2z10/804z51/1z72/9z34/4z89/2000000001z59/10012000000009z34/4z207/4z52",
      "/8z186/1z164/8z30/81z27/14z15/8z143/4001z28/88z81/2z670/81z99/100000000"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
