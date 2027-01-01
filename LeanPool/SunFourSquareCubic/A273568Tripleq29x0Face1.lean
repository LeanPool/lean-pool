/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x0f1` for the tripleq29x0face1 case. -/
noncomputable def q29x0f1_part_0000 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0001 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0002 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0003 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0004 : Tree := (.split [o29x370, o29x371, o29x372, o29x373,
    o29x374, o29x375, o29x376, o29x377,
    o29x378, o29x379, o29x380, o29x381, o29x382, o29x383, o29x384, o29x385, o29x386, o29x387,
    o29x388, o29x389, o29x390, o29x391, o29x392, o29x393, o29x394, o29x395, o29x396, o29x397,
    o29x398, o29x399, o29x400, o29x401, o29x402, o29x403, o29x404, o29x405, o29x406, o29x407,
    o29x408] q29x0f1_part_0000 q29x0f1_part_0001 q29x0f1_part_0002 q29x0f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0005 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0006 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0007 : Tree := (.leaf
    [o29x531,o29x532,o29x533,o29x534,o29x535,o29x536,o29x537,o29x538])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0008 : Tree := (.leaf [o29x539, o29x540, o29x541, o29x533,
    o29x385, o29x158, o29x534, o29x388, o29x542,
   o29x543, o29x537, o29x544, o29x538])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0009 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0010 : Tree := (.split [o29x513, o29x320, o29x244, o29x514,
    o29x515, o29x516, o29x205, o29x517, o29x518,
   o29x182, o29x519, o29x194, o29x520, o29x521, o29x522, o29x523, o29x524, o29x525, o29x526,
   o29x527, o29x528, o29x529, o29x530] q29x0f1_part_0006 q29x0f1_part_0007 q29x0f1_part_0008
    q29x0f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0011 : Tree := (.leaf [o29x531, o29x373, o29x379,
   o29x159, o29x551])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0012 : Tree := (.leaf
    [o29x268,o29x541,o29x517,o29x159,o29x521,o29x552,o29x537,o29x527,o29x538])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0013 : Tree := (.leaf
    [o29x553,o29x269,o29x373,o29x541,o29x159,o29x521,o29x552,o29x537,o29x551])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0014 : Tree := (.leaf
    [o29x531,o29x373,o29x517,o29x159,o29x526,o29x527])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0015 : Tree := (.split [o29x371, o29x539, o29x320, o29x244,
    o29x299, o29x545, o29x540, o29x375, o29x546,
   o29x515, o29x547, o29x344, o29x518, o29x383, o29x385, o29x548, o29x520, o29x549, o29x388,
   o29x542, o29x543, o29x523, o29x525, o29x550, o29x544] q29x0f1_part_0011 q29x0f1_part_0012
    q29x0f1_part_0013 q29x0f1_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0016 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0017 : Tree := (.split [o29x470, o29x471, o29x472, o29x473,
    o29x256,
   o29x474, o29x475, o29x374, o29x476, o29x477, o29x478, o29x479, o29x480, o29x481, o29x482,
   o29x483, o29x484, o29x485, o29x486, o29x487, o29x488, o29x489, o29x490, o29x491, o29x492,
   o29x493, o29x494, o29x495, o29x496, o29x497, o29x498, o29x499, o29x500, o29x501, o29x502,
   o29x503, o29x504, o29x505, o29x506, o29x507, o29x508, o29x509, o29x335, o29x510, o29x511,
   o29x512] q29x0f1_part_0005 q29x0f1_part_0010 q29x0f1_part_0015 q29x0f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0018 : Tree := (.leaf [o29x470, o29x471, o29x477, o29x532,
    o29x581, o29x500,
   o29x502, o29x582, o29x526])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0019 : Tree := (.leaf [o29x255,o29x40])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0020 : Tree := (.leaf
    [o29x268,o29x158,o29x583,o29x584,o29x83,o29x585])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0021 : Tree := (.leaf
    [o29x40,o29x226,o29x586,o29x500,o29x502,o29x526])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0022 : Tree := (.split [o29x472, o29x541, o29x478, o29x573,
    o29x516, o29x486, o29x241, o29x574, o29x575, o29x520,
   o29x534, o29x496, o29x576, o29x522, o29x294, o29x395, o29x577, o29x523, o29x578, o29x579,
   o29x528, o29x580, o29x512] q29x0f1_part_0018 q29x0f1_part_0019 q29x0f1_part_0020
    q29x0f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0023 : Tree := (.leaf [o29x523])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0024 : Tree := (.leaf [o29x587])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0025 : Tree := (.leaf [o29x587,o29x523])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0026 : Tree := (.leaf [o29x587])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0027 : Tree := (.split [o29x255, o29x40, o29x472, o29x149,
    o29x573, o29x516, o29x294, o29x395, o29x577,
   o29x578] q29x0f1_part_0023 q29x0f1_part_0024 q29x0f1_part_0025 q29x0f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0028 : Tree := (.leaf [o29x255, o29x595, o29x472, o29x516,
    o29x395, o29x512])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0029 : Tree := (.leaf [o29x255,o29x595,o29x516,o29x395])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0030 : Tree := (.leaf [o29x255,o29x595,o29x553])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0031 : Tree := (.leaf
    [o29x255,o29x40,o29x472,o29x516,o29x294,o29x395,o29x578])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0032 : Tree := (.split [o29x268, o29x541, o29x478, o29x573,
    o29x486, o29x588, o29x589, o29x158, o29x520,
   o29x583, o29x534, o29x590, o29x584, o29x576, o29x522, o29x591, o29x523, o29x83, o29x592,
   o29x593, o29x594] q29x0f1_part_0028 q29x0f1_part_0029 q29x0f1_part_0030 q29x0f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0033 : Tree := (.leaf [o29x235])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0034 : Tree := (.leaf [o29x107,o29x577])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0035 : Tree := (.leaf [o29x577])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0036 : Tree := (.leaf [o29x235])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0037 : Tree := (.split [o29x255, o29x40, o29x472, o29x573,
    o29x516, o29x486, o29x294, o29x395, o29x526,
   o29x578, o29x528] q29x0f1_part_0033 q29x0f1_part_0034 q29x0f1_part_0035 q29x0f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0038 : Tree := (.split [o29x554, o29x473, o29x513, o29x555,
    o29x320, o29x244, o29x474, o29x475, o29x556,
   o29x374, o29x557, o29x514, o29x154, o29x375, o29x546, o29x533, o29x515, o29x558, o29x482,
   o29x205, o29x517, o29x484, o29x559, o29x488, o29x278, o29x490, o29x560, o29x519, o29x280,
   o29x194, o29x159, o29x281, o29x492, o29x495, o29x536, o29x561, o29x562, o29x563, o29x564,
   o29x565, o29x566, o29x503, o29x567, o29x568, o29x505, o29x569, o29x537, o29x506, o29x524,
   o29x525, o29x509, o29x527, o29x538, o29x570, o29x571, o29x572, o29x529, o29x530]
    q29x0f1_part_0022 q29x0f1_part_0027 q29x0f1_part_0032 q29x0f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0039 : Tree := (.leaf [o29x539, o29x478, o29x505])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0040 : Tree := (.leaf [o29x513,o29x478,o29x196,o29x505])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0041 : Tree := (.leaf [o29x199])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0042 : Tree := (.leaf [o29x513,o29x478,o29x505])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0043 : Tree := (.split [o29x595, o29x470, o29x471, o29x553,
    o29x477, o29x540, o29x479, o29x388,
   o29x542, o29x500, o29x606, o29x502, o29x543, o29x512] q29x0f1_part_0039 q29x0f1_part_0040
    q29x0f1_part_0041 q29x0f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0044 : Tree := (.leaf [o29x470, o29x477, o29x478, o29x479])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0045 : Tree := (.leaf [o29x196,o29x590,o29x608])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0046 : Tree := (.leaf [o29x196,o29x590,o29x608])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0047 : Tree := (.leaf [o29x478,o29x576,o29x609,o29x395])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0048 : Tree := (.split [o29x595, o29x554, o29x553, o29x513,
    o29x514, o29x154, o29x559, o29x588, o29x490,
   o29x583, o29x584, o29x536, o29x607, o29x565, o29x606, o29x568, o29x572, o29x580]
    q29x0f1_part_0044 q29x0f1_part_0045 q29x0f1_part_0046 q29x0f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0049 : Tree := (.leaf [o29x477, o29x512])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0050 : Tree := (.leaf [o29x554,o29x559,o29x608])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0051 : Tree := (.leaf [o29x554])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0052 : Tree := (.leaf [o29x554,o29x477])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0053 : Tree := (.split [o29x595, o29x470, o29x471, o29x553,
    o29x513, o29x479, o29x196, o29x388, o29x584,
   o29x542, o29x606, o29x543] q29x0f1_part_0049 q29x0f1_part_0050 q29x0f1_part_0051
    q29x0f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0054 : Tree := (.leaf [o29x553, o29x540, o29x154, o29x611,
    o29x549, o29x388, o29x542,
   o29x524, o29x551])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0055 : Tree := (.leaf [o29x595,o29x554,o29x559])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0056 : Tree := (.leaf [o29x595,o29x553,o29x542,o29x606])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0057 : Tree := (.leaf
    [o29x154,o29x241,o29x535,o29x570,o29x528])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0058 : Tree := (.split [o29x470, o29x471, o29x513, o29x514,
    o29x477, o29x478, o29x158, o29x491, o29x496,
   o29x536, o29x500, o29x502, o29x609, o29x505, o29x395, o29x610, o29x507, o29x525, o29x585,
   o29x538, o29x512] q29x0f1_part_0054 q29x0f1_part_0055 q29x0f1_part_0056 q29x0f1_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0059 : Tree := (.split [o29x472, o29x473, o29x256, o29x320,
    o29x244, o29x474, o29x475, o29x299, o29x557,
   o29x596, o29x268, o29x354, o29x375, o29x541, o29x546, o29x515, o29x482, o29x344, o29x517,
   o29x484, o29x518, o29x486, o29x597, o29x488, o29x385, o29x519, o29x548, o29x159, o29x520,
   o29x534, o29x492, o29x493, o29x521, o29x495, o29x561, o29x562, o29x598, o29x563, o29x599,
   o29x600, o29x566, o29x499, o29x552, o29x503, o29x601, o29x522, o29x537, o29x506, o29x523,
   o29x602, o29x603, o29x593, o29x509, o29x335, o29x527, o29x571, o29x604, o29x605, o29x511,
   o29x529] q29x0f1_part_0043 q29x0f1_part_0048 q29x0f1_part_0053 q29x0f1_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0060 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0061 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0062 : Tree := (.leaf [o29x255,o29x484])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0063 : Tree := (.leaf [o29x554,o29x40,o29x484])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0064 : Tree := (.leaf
    [o29x40,o29x107,o29x186,o29x630,o29x631])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0065 : Tree := (.split [o29x624, o29x474, o29x154, o29x546,
    o29x533, o29x573, o29x625, o29x488, o29x519,
   o29x281, o29x61, o29x626, o29x564, o29x627, o29x628, o29x629, o29x232, o29x538] q29x0f1_part_0061
    q29x0f1_part_0062 q29x0f1_part_0063 q29x0f1_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0066 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0067 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0068 : Tree := (.split [o29x235, o29x472, o29x256, o29x244,
    o29x374, o29x514, o29x596, o29x478, o29x532,
   o29x612, o29x517, o29x486, o29x182, o29x487, o29x241, o29x613, o29x581, o29x207, o29x490,
   o29x575, o29x614, o29x615, o29x209, o29x280, o29x159, o29x210, o29x521, o29x496, o29x562,
   o29x598, o29x586, o29x565, o29x576, o29x616, o29x566, o29x500, o29x502, o29x617, o29x618,
   o29x619, o29x503, o29x620, o29x505, o29x621, o29x294, o29x395, o29x537, o29x582, o29x525,
   o29x509, o29x526, o29x622, o29x623, o29x527] q29x0f1_part_0060 q29x0f1_part_0065
    q29x0f1_part_0066 q29x0f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0069 : Tree := (.split [o29x236, o29x410, o29x411, o29x412,
    o29x413, o29x414, o29x415, o29x416, o29x417,
   o29x418, o29x419, o29x420, o29x421, o29x422, o29x423, o29x424, o29x425, o29x426, o29x427,
   o29x428, o29x429, o29x430, o29x431, o29x432, o29x433, o29x434, o29x435, o29x436, o29x437,
   o29x438, o29x439, o29x440, o29x441, o29x442, o29x443, o29x444, o29x239, o29x445, o29x446,
   o29x447, o29x448, o29x449, o29x450, o29x451, o29x452, o29x453, o29x454, o29x455, o29x456,
   o29x457, o29x458, o29x459, o29x460, o29x461, o29x462, o29x463, o29x464, o29x298, o29x465,
   o29x466, o29x467, o29x468, o29x469] q29x0f1_part_0017 q29x0f1_part_0038 q29x0f1_part_0059
    q29x0f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0070 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0071 : Tree := (.leaf [o29x539, o29x356, o29x661])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0072 : Tree := (.leaf [o29x356,o29x493,o29x662])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0073 : Tree := (.leaf [o29x356,o29x661])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0074 : Tree := (.leaf [o29x539,o29x391])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0075 : Tree := (.split [o29x372, o29x199, o29x657, o29x658,
    o29x379, o29x383,
   o29x659, o29x660] q29x0f1_part_0071 q29x0f1_part_0072 q29x0f1_part_0073 q29x0f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0076 : Tree := (.leaf [o29x356, o29x658, o29x379, o29x493,
    o29x665, o29x347])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0077 : Tree := (.leaf
    [o29x554,o29x666,o29x356,o29x244,o29x493])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0078 : Tree := (.leaf
    [o29x666,o29x356,o29x343,o29x658,o29x379,o29x665,o29x347])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0079 : Tree := (.leaf
    [o29x244,o29x374,o29x379,o29x493,o29x604])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0080 : Tree := (.split [o29x555, o29x199, o29x548, o29x663,
    o29x566, o29x135, o29x662, o29x664] q29x0f1_part_0076 q29x0f1_part_0077 q29x0f1_part_0078
    q29x0f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0081 : Tree := (.leaf [o29x391])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0082 : Tree := (.leaf [o29x666,o29x343])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0083 : Tree := (.leaf [o29x666,o29x343])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0084 : Tree := (.leaf [o29x372])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0085 : Tree := (.split [o29x356, o29x199, o29x658, o29x379,
    o29x383, o29x665, o29x347, o29x662, o29x667,
   o29x668] q29x0f1_part_0081 q29x0f1_part_0082 q29x0f1_part_0083 q29x0f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0086 : Tree := (.leaf [o29x372, o29x658, o29x660])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0087 : Tree := (.leaf [o29x244,o29x477])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0088 : Tree := (.leaf [o29x372,o29x658,o29x660])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0089 : Tree := (.leaf [o29x477,o29x478,o29x347])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0090 : Tree := (.split [o29x256, o29x199, o29x374, o29x379,
    o29x383, o29x493, o29x663, o29x433, o29x604] q29x0f1_part_0086 q29x0f1_part_0087
    q29x0f1_part_0088 q29x0f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0091 : Tree := (.split [o29x595, o29x470, o29x553, o29x410,
    o29x411, o29x320, o29x150, o29x650, o29x269,
   o29x474, o29x354, o29x412, o29x344, o29x651, o29x652, o29x486, o29x488, o29x653, o29x422,
   o29x426, o29x520, o29x654, o29x495, o29x435, o29x606, o29x552, o29x503, o29x453, o29x655,
   o29x656, o29x511, o29x551] q29x0f1_part_0075 q29x0f1_part_0080 q29x0f1_part_0085
    q29x0f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0092 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0093 : Tree := (.leaf [o29x470,o29x675,o29x676])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0094 : Tree := (.leaf [o29x343])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0095 : Tree := (.leaf [o29x343,o29x258,o29x675])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0096 : Tree := (.leaf [o29x470])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0097 : Tree := (.split [o29x666,o29x320,o29x652,o29x674]
    q29x0f1_part_0093 q29x0f1_part_0094 q29x0f1_part_0095 q29x0f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0098 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0099 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0100 : Tree := (.leaf [o29x539])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0101 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0102 : Tree := (.leaf [o29x539])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0103 : Tree := (.split [o29x470,o29x372,o29x485,o29x422]
    q29x0f1_part_0099 q29x0f1_part_0100 q29x0f1_part_0101 q29x0f1_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0104 : Tree := (.split [o29x595, o29x553, o29x356, o29x411,
    o29x150, o29x650, o29x269, o29x474, o29x199,
   o29x658, o29x188, o29x340, o29x379, o29x344, o29x651, o29x383, o29x669, o29x488, o29x653,
   o29x520, o29x583, o29x665, o29x495, o29x430, o29x347, o29x606, o29x670, o29x391, o29x671,
   o29x672, o29x655, o29x656, o29x662, o29x667, o29x673, o29x338, o29x511] q29x0f1_part_0092
    q29x0f1_part_0097 q29x0f1_part_0098 q29x0f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0105 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0107 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0108 : Tree := (.leaf [o29x687])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0109 : Tree := (.split [o29x370, o29x531, o29x681, o29x682,
    o29x380, o29x683, o29x684, o29x685, o29x390,
   o29x686] q29x0f1_part_0105 q29x0f1_part_0106 q29x0f1_part_0107 q29x0f1_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0110 : Tree := (.leaf [o29x370, o29x531, o29x681])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0111 : Tree := (.leaf [o29x595,o29x256])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0112 : Tree := (.leaf [o29x595,o29x256,o29x658,o29x660])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0113 : Tree := (.leaf [o29x531,o29x256,o29x681,o29x689])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0114 : Tree := (.split [o29x411, o29x474, o29x657, o29x545,
    o29x478, o29x414, o29x611, o29x688, o29x493,
   o29x440, o29x503, o29x460] q29x0f1_part_0110 q29x0f1_part_0111 q29x0f1_part_0112
    q29x0f1_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0115 : Tree := (.leaf [o29x370,o29x661])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0116 : Tree := (.leaf [o29x503])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0117 : Tree := (.leaf [o29x370,o29x661])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0118 : Tree := (.leaf [o29x370])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0119 : Tree := (.split
    [o29x595,o29x553,o29x411,o29x650,o29x681,o29x657,o29x391] q29x0f1_part_0115 q29x0f1_part_0116
    q29x0f1_part_0117 q29x0f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0120 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0121 : Tree := (.leaf [o29x460])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0122 : Tree := (.leaf [o29x390])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0123 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0124 : Tree := (.split [o29x370, o29x531, o29x681, o29x478,
    o29x414, o29x483, o29x380, o29x683, o29x685,
   o29x689] q29x0f1_part_0120 q29x0f1_part_0121 q29x0f1_part_0122 q29x0f1_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0125 : Tree := (.split [o29x470, o29x372, o29x539, o29x331,
    o29x410, o29x373, o29x374, o29x677, o29x413,
   o29x546, o29x376, o29x678, o29x547, o29x379, o29x344, o29x485, o29x486, o29x383, o29x488,
   o29x422, o29x679, o29x495, o29x500, o29x502, o29x680, o29x393, o29x453, o29x459, o29x656]
    q29x0f1_part_0109 q29x0f1_part_0114 q29x0f1_part_0119 q29x0f1_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0126 : Tree := (.split [o29x371, o29x632, o29x475, o29x556,
    o29x476, o29x540, o29x375, o29x479, o29x633,
   o29x378, o29x481, o29x482, o29x518, o29x420, o29x634, o29x487, o29x385, o29x635, o29x491,
   o29x427, o29x549, o29x388, o29x636, o29x494, o29x637, o29x638, o29x499, o29x542, o29x639,
   o29x501, o29x438, o29x543, o29x640, o29x641, o29x642, o29x601, o29x447, o29x643, o29x452,
   o29x644, o29x506, o29x645, o29x646, o29x647, o29x544, o29x648, o29x399, o29x403, o29x404,
   o29x405, o29x408, o29x649] q29x0f1_part_0070 q29x0f1_part_0091 q29x0f1_part_0104
    q29x0f1_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0127 : Tree := (.leaf [o29x409])
/-- Generated certificate helper. -/
noncomputable def q29x0f1_part_0128 : Tree := (.split [] q29x0f1_part_0004 q29x0f1_part_0069
    q29x0f1_part_0126 q29x0f1_part_0127)

/-- Generated certificate tree. -/
noncomputable def q29x0f1 : Tree := q29x0f1_part_0128
theorem okq29x0f1 : (covered 29 dirs29 (0, 1, 3) (-1, 0, 0) (0, 1, 1) q29x0f1 |||
  (sunMask% [
      "1z210/42100000010800000001z74/11z13/440000000001z68/24z33/802z178/2cz12/100000",
      "002z95/280004100000002z12/8z182/21z35/480004z15/400082z12/1z67/4z303/404z13/1z",
      "55/2z228/4z99/84z77/5100400000000088020000000014a10000000025000000000284z11/2z",
      "208/c04z10/808001z63/488z33/8z11/4z60/b3z33/12000000220018z603/244z33/44z10/2z",
      "84/4z280/8z43/8z59/80401z44/4z295/104z26/1z117/900008z117/8z147/2z264/2z60/800",
      "4z68/8008z444/2z64/8z344/40100000002z37/a048z57/8120000002z19/2z622/21z169/18z",
      "66/2z102/2z108/4z92/1z94/804z12/1z202/4z116/20100008z130/2z133/9z80/2z211/4z36",
      "9/2208z32/1z17/4z149/1008z1017/2001z163/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
