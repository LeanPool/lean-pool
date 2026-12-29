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


/-- Subdivision tree `q17x0f4` for the tripleq17x0face4 case. -/
noncomputable def q17x0f4 : Tree :=
  (.split [] (.split [o17x1, o17x66, o17x191, o17x117, o17x549, o17x550, o17x551, o17x552,
    o17x534, o17x553, o17x480, o17x473, o17x74, o17x474, o17x439, o17x554, o17x555, o17x556,
    o17x18, o17x557, o17x558, o17x496, o17x559, o17x560, o17x561, o17x562, o17x26, o17x563,
    o17x564, o17x565, o17x566, o17x567] (.leaf [o17x29])
 (.leaf [o17x29])
 (.split [o17x568, o17x569, o17x570, o17x237, o17x571, o17x572, o17x447, o17x77, o17x15, o17x573,
   o17x574, o17x88, o17x575, o17x576, o17x577, o17x578, o17x502] (.leaf [o17x29])
 (.leaf [o17x29])
 (.split [o17x298,o17x233,o17x579] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x232])
 (.leaf []))
 (.split [o17x298,o17x233,o17x580] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x247])
 (.leaf [o17x247])))
 (.split [o17x457, o17x118, o17x481, o17x498, o17x571, o17x572, o17x447, o17x102, o17x122,
   o17x581, o17x537, o17x582, o17x583, o17x584, o17x585] (.leaf [o17x29])
 (.leaf [o17x29])
 (.split [o17x298,o17x233,o17x568,o17x569,o17x580,o17x574,o17x351] (.leaf [])
 (.leaf [o17x4,o17x472])
 (.leaf [o17x247])
 (.leaf [o17x343,o17x586]))
 (.split [o17x570, o17x472, o17x371, o17x230, o17x46, o17x574, o17x229, o17x587, o17x28, o17x351,
   o17x588] (.leaf [o17x298, o17x233, o17x589, o17x4, o17x187, o17x196, o17x77, o17x580, o17x22,
   o17x590])
 (.leaf [o17x2,o17x98,o17x196,o17x158,o17x22])
 (.leaf [o17x298,o17x233,o17x542])
 (.leaf [o17x298,o17x233,o17x4,o17x542,o17x591,o17x22,o17x590]))))
 (.split [o17x113, o17x533, o17x4, o17x480, o17x459, o17x154, o17x474, o17x75, o17x13, o17x80,
   o17x230, o17x581, o17x537, o17x555, o17x558, o17x475, o17x592, o17x84, o17x593, o17x594,
   o17x559, o17x595, o17x89, o17x22, o17x583, o17x596, o17x584, o17x110, o17x597, o17x598,
   o17x115, o17x599, o17x600, o17x590] (.leaf [o17x29])
 (.leaf [o17x29])
 (.split [o17x339, o17x117, o17x98, o17x551, o17x601, o17x481, o17x99, o17x534, o17x553, o17x498,
   o17x472, o17x331, o17x571, o17x572, o17x102, o17x122, o17x602, o17x340, o17x540, o17x603,
   o17x554, o17x604, o17x158, o17x126, o17x591, o17x605, o17x85, o17x560, o17x561, o17x606,
   o17x26, o17x587, o17x607, o17x500, o17x608, o17x609, o17x502, o17x565, o17x610, o17x567]
   (.split [o17x0, o17x1, o17x66, o17x2, o17x549, o17x611, o17x74, o17x612, o17x46, o17x530,
   o17x229, o17x613] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [])
 (.leaf []))
 (.split [o17x0, o17x2, o17x457, o17x327, o17x611, o17x187, o17x34, o17x356, o17x74, o17x332,
   o17x612, o17x46, o17x476] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x66,o17x614,o17x240])
 (.leaf [o17x240,o17x478]))
 (.split [o17x1, o17x66, o17x327, o17x542, o17x371, o17x74, o17x439, o17x615, o17x46, o17x574,
   o17x315, o17x351] (.leaf [o17x2, o17x457, o17x549, o17x196, o17x447, o17x612, o17x229,
   o17x28])
 (.leaf [o17x0,o17x2,o17x549,o17x611,o17x329,o17x530])
 (.leaf [o17x298,o17x233,o17x118,o17x549,o17x329,o17x570,o17x238,o17x564,o17x374])
 (.leaf [o17x616, o17x617, o17x231, o17x329, o17x238, o17x499, o17x618, o17x619, o17x620,
   o17x621, o17x116, o17x374]))
 (.split [o17x2, o17x327, o17x542, o17x187, o17x541, o17x231, o17x329, o17x545, o17x356, o17x614,
   o17x240, o17x499, o17x371, o17x332, o17x622, o17x623, o17x46, o17x320, o17x624, o17x426,
   o17x374, o17x351] (.leaf [o17x0, o17x66, o17x74])
 (.leaf [o17x0,o17x611,o17x34,o17x625,o17x476])
 (.leaf [o17x0,o17x66,o17x342,o17x625,o17x615])
 (.leaf [o17x626,o17x625,o17x238,o17x627,o17x615,o17x281])))
 (.split [o17x2, o17x339, o17x369, o17x98, o17x327, o17x527, o17x481, o17x99, o17x187, o17x534,
   o17x329, o17x472, o17x356, o17x357, o17x371, o17x105, o17x332, o17x622, o17x602, o17x158,
   o17x591, o17x85, o17x496, o17x50, o17x535, o17x482, o17x320, o17x609, o17x502, o17x160]
   (.split [o17x0, o17x504, o17x601, o17x34, o17x498, o17x625, o17x331, o17x102, o17x46, o17x476,
   o17x478, o17x564] (.leaf [])
 (.leaf [o17x172])
 (.leaf [o17x240])
 (.leaf [o17x240,o17x628,o17x334]))
 (.split [o17x172, o17x301, o17x31, o17x264, o17x601, o17x100, o17x34, o17x498, o17x370, o17x473,
   o17x478, o17x322] (.leaf [o17x0])
 (.leaf [o17x0])
 (.leaf [o17x499,o17x102,o17x281])
 (.leaf [o17x479,o17x330,o17x465]))
 (.split [o17x301, o17x626, o17x541, o17x498, o17x625, o17x545, o17x240, o17x331, o17x499,
   o17x102, o17x627, o17x573, o17x46, o17x336, o17x629, o17x322, o17x374, o17x351] (.leaf [o17x0,
   o17x34, o17x334, o17x476, o17x281])
 (.leaf [o17x67,o17x31,o17x630,o17x132,o17x100,o17x34,o17x476])
 (.leaf [o17x67,o17x428,o17x238,o17x572,o17x623,o17x615,o17x607])
 (.leaf [o17x67,o17x31,o17x264,o17x630,o17x428,o17x238]))
 (.split [o17x67, o17x301, o17x479, o17x31, o17x264, o17x132, o17x100, o17x541, o17x240, o17x499,
   o17x46, o17x501, o17x476, o17x500, o17x322, o17x374] (.leaf [o17x34, o17x331, o17x473,
   o17x102])
 (.leaf [o17x172,o17x330,o17x370,o17x473,o17x465])
 (.leaf [o17x238,o17x545,o17x331,o17x629])
 (.leaf [o17x238,o17x545,o17x531]))))
 (.split [o17x298, o17x233, o17x342, o17x391, o17x601, o17x481, o17x541, o17x570, o17x631,
   o17x632, o17x633, o17x545, o17x444, o17x305, o17x539, o17x634, o17x574, o17x557, o17x635,
   o17x636, o17x250, o17x637, o17x535, o17x638, o17x584, o17x639, o17x640, o17x641, o17x642,
   o17x260, o17x567, o17x588] (.split [o17x568, o17x569, o17x549, o17x3, o17x614, o17x454,
   o17x643, o17x308, o17x247, o17x540, o17x644, o17x592, o17x645, o17x646, o17x647, o17x318,
   o17x624, o17x565] (.split [o17x1, o17x66, o17x648] (.leaf [o17x232])
 (.leaf [])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x1,o17x66,o17x586] (.leaf [o17x15])
 (.leaf [o17x15])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x479, o17x343, o17x542, o17x534, o17x614, o17x331, o17x454, o17x643, o17x347,
   o17x649, o17x560, o17x650, o17x651, o17x500, o17x609] (.split [o17x1, o17x66, o17x568,
   o17x569, o17x586, o17x644, o17x126] (.leaf [o17x15])
 (.leaf [o17x118,o17x580])
 (.leaf [])
 (.leaf [o17x533,o17x238]))
 (.split [o17x549, o17x533, o17x154, o17x18, o17x126, o17x558, o17x425, o17x595, o17x292,
   o17x426, o17x565] (.leaf [o17x1, o17x66, o17x498])
 (.leaf [o17x1,o17x66,o17x498,o17x238,o17x591,o17x256,o17x590])
 (.leaf [o17x1,o17x66,o17x393,o17x387,o17x652,o17x238,o17x308,o17x586,o17x591,o17x256])
 (.leaf [o17x234,o17x327,o17x393,o17x256,o17x374]))
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x339, o17x541, o17x238, o17x472, o17x545, o17x304, o17x240, o17x499, o17x371,
   o17x602, o17x340, o17x603, o17x620, o17x644, o17x591, o17x653, o17x560, o17x336, o17x654,
   o17x655, o17x482, o17x577, o17x315, o17x638, o17x587, o17x256, o17x320, o17x651, o17x500,
   o17x641, o17x426, o17x609, o17x322, o17x588] (.split [o17x342, o17x113, o17x327, o17x533,
   o17x542, o17x601, o17x481, o17x534, o17x553, o17x329, o17x632, o17x614, o17x331, o17x643,
   o17x102, o17x347, o17x623, o17x540, o17x581, o17x537, o17x615, o17x619, o17x574, o17x604,
   o17x557, o17x250, o17x656, o17x595, o17x657, o17x317, o17x584, o17x639, o17x642, o17x502,
   o17x597, o17x598, o17x115, o17x610, o17x374, o17x351, o17x590] (.split [o17x298, o17x233,
   o17x98, o17x498, o17x444, o17x154, o17x305, o17x126, o17x84, o17x607, o17x292, o17x565] (.leaf
   [o17x1, o17x66, o17x343, o17x549, o17x4, o17x99, o17x570, o17x158, o17x637])
 (.leaf [o17x616, o17x617, o17x4, o17x99, o17x428, o17x459, o17x658, o17x659, o17x341, o17x158,
   o17x608, o17x599])
 (.leaf [o17x234,o17x479,o17x393,o17x570,o17x454,o17x18,o17x425,o17x637])
 (.leaf [o17x232,o17x234,o17x99,o17x660,o17x570,o17x468]))
 (.split [o17x234, o17x98, o17x99, o17x428, o17x498, o17x387, o17x480, o17x459, o17x154, o17x474,
   o17x572, o17x138, o17x13, o17x105, o17x627, o17x230, o17x573, o17x158, o17x126, o17x84,
   o17x89, o17x629] (.leaf [o17x232, o17x298, o17x117, o17x626, o17x605, o17x607])
 (.leaf [o17x4,o17x626,o17x625,o17x622,o17x57,o17x607])
 (.leaf [o17x232,o17x298,o17x305])
 (.leaf [o17x232,o17x265,o17x626,o17x660,o17x547]))
 (.split [o17x232, o17x298, o17x233, o17x234, o17x660, o17x570, o17x305, o17x425, o17x661,
   o17x637, o17x468, o17x292] (.leaf [])
 (.leaf [])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x232, o17x234, o17x479, o17x98, o17x265, o17x387, o17x660, o17x305, o17x138,
   o17x105, o17x425, o17x637, o17x547, o17x292] (.leaf [o17x298, o17x572, o17x13])
 (.leaf [o17x13,o17x548])
 (.leaf [o17x261])
 (.leaf [o17x261])))
 (.split [o17x234, o17x113, o17x152, o17x98, o17x327, o17x533, o17x481, o17x99, o17x534, o17x329,
   o17x387, o17x458, o17x154, o17x137, o17x138, o17x105, o17x332, o17x627, o17x540, o17x581,
   o17x375, o17x475, o17x496, o17x89, o17x535, o17x284, o17x317, o17x598, o17x374, o17x590]
   (.split [o17x67, o17x542, o17x626, o17x625, o17x480, o17x331, o17x459, o17x474, o17x102,
   o17x13, o17x622, o17x80, o17x623, o17x158, o17x126, o17x84, o17x624] (.leaf [o17x301, o17x4,
   o17x231, o17x614, o17x615, o17x607, o17x629])
 (.leaf [o17x301,o17x31,o17x264,o17x4,o17x231,o17x662])
 (.leaf [o17x232,o17x265,o17x547,o17x57])
 (.leaf [o17x301,o17x264,o17x265,o17x330,o17x662,o17x355,o17x547]))
 (.split [o17x67, o17x301, o17x457, o17x31, o17x264, o17x330, o17x480, o17x355, o17x459, o17x13,
   o17x80, o17x537, o17x158, o17x84, o17x547, o17x517] (.leaf [o17x4, o17x474, o17x102, o17x623])
 (.leaf [o17x4,o17x474,o17x465])
 (.leaf [o17x265,o17x331,o17x539,o17x102])
 (.leaf [o17x159,o17x100,o17x539,o17x155,o17x531]))
 (.split [o17x232, o17x514, o17x542, o17x265, o17x626, o17x553, o17x331, o17x102, o17x548,
   o17x637, o17x547] (.leaf [o17x13])
 (.leaf [o17x13,o17x663,o17x112])
 (.leaf [])
 (.leaf [o17x159]))
 (.split [o17x159, o17x67, o17x31, o17x264, o17x542, o17x265, o17x553, o17x330, o17x539, o17x155,
   o17x80, o17x548] (.leaf [o17x331, o17x459, o17x57])
 (.leaf [o17x457,o17x100,o17x531])
 (.leaf [o17x232])
 (.leaf [o17x232])))
 (.leaf [o17x261])
 (.leaf [o17x261])))
theorem okq17x0f4 : (covered 17 dirs17 (0, 1, 3) (0, 0, 1) (1, 1, 0) q17x0f4 |||
  (sunMask% [
      "az18/4z56/2z20/2z131/2z13/8080000cz54/2z31/4z172/1z20/8200a000000000219099z10/",
      "482z69/201z286/8z76/8z74/4030000000002z32/44004z175/4001z30/1081000000000408z1",
      "2/1z47/1z38/40041z79/1z34/4000080008z66/20000001z27/83350004000819a00100000000",
      "80034280012z176/a0000004z334/5z13/1z18/1e04e04c090201z17/8z149/16z15/2z89/11z4",
      "6/2z243/102008z58/80000005800002z24/40000000008z73/8z183/8020000004z67/8z17/8z",
      "95/500041020000029826000300004000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
