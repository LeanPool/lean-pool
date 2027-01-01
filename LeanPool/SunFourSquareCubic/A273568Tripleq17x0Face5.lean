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


/-- Subdivision tree `q17x0f5` for the tripleq17x0face5 case. -/
noncomputable def q17x0f5_part_0000 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0001 : Tree := (.leaf [o17x122])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0002 : Tree := (.leaf [o17x122])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0003 : Tree := (.leaf [o17x122])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0004 : Tree := (.leaf [o17x122])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0005 : Tree := (.split [o17x1,o17x193] q17x0f5_part_0001
    q17x0f5_part_0002 q17x0f5_part_0003 q17x0f5_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0006 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0007 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0008 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0009 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0010 : Tree := (.split [o17x378,o17x677,o17x678,o17x679]
    q17x0f5_part_0006 q17x0f5_part_0007 q17x0f5_part_0008 q17x0f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0011 : Tree := (.leaf [o17x193,o17x679])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0012 : Tree := (.leaf [o17x193,o17x130])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0013 : Tree := (.leaf [o17x130,o17x681,o17x678])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0014 : Tree := (.leaf [o17x130,o17x681,o17x678])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0015 : Tree := (.split [o17x68,o17x680,o17x135]
    q17x0f5_part_0011 q17x0f5_part_0012 q17x0f5_part_0013 q17x0f5_part_0014)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0016 : Tree := (.split [o17x32, o17x70, o17x194, o17x181,
    o17x180,
    o17x224, o17x671, o17x672, o17x226, o17x125, o17x673, o17x674, o17x207, o17x208, o17x675,
    o17x25, o17x676] q17x0f5_part_0000 q17x0f5_part_0005 q17x0f5_part_0010 q17x0f5_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0017 : Tree := (.leaf [o17x4, o17x122])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0018 : Tree := (.leaf [o17x4,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0019 : Tree := (.leaf [o17x130])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0020 : Tree := (.leaf [o17x130])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0021 : Tree := (.split [o17x193] q17x0f5_part_0017
    q17x0f5_part_0018 q17x0f5_part_0019 q17x0f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0022 : Tree := (.leaf [o17x193,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0023 : Tree := (.leaf [o17x66,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0024 : Tree := (.leaf [o17x185,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0025 : Tree := (.leaf [o17x185,o17x39])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0026 : Tree := (.split [o17x130,o17x136] q17x0f5_part_0022
    q17x0f5_part_0023 q17x0f5_part_0024 q17x0f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0027 : Tree := (.leaf [o17x680])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0028 : Tree := (.leaf [o17x136])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0029 : Tree := (.leaf [o17x680,o17x681,o17x678])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0030 : Tree := (.leaf [o17x680,o17x185])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0031 : Tree := (.split [o17x130] q17x0f5_part_0027
    q17x0f5_part_0028 q17x0f5_part_0029 q17x0f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0036 : Tree := (.split [o17x130,o17x136,o17x185]
    q17x0f5_part_0032 q17x0f5_part_0033 q17x0f5_part_0034 q17x0f5_part_0035)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0037 : Tree := (.split [o17x68, o17x70, o17x194, o17x121,
    o17x414, o17x215, o17x135, o17x180, o17x671, o17x226,
   o17x218, o17x175, o17x674, o17x208] q17x0f5_part_0021 q17x0f5_part_0026 q17x0f5_part_0031
    q17x0f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0038 : Tree := (.leaf [o17x378, o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0039 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0040 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0041 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0042 : Tree := (.leaf [o17x5])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0043 : Tree := (.split [o17x143] q17x0f5_part_0039
    q17x0f5_part_0040 q17x0f5_part_0041 q17x0f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0048 : Tree := (.split [o17x378] q17x0f5_part_0044
    q17x0f5_part_0045 q17x0f5_part_0046 q17x0f5_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0049 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0050 : Tree := (.leaf [o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0051 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0052 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0053 : Tree := (.split [] q17x0f5_part_0049 q17x0f5_part_0050
    q17x0f5_part_0051 q17x0f5_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0054 : Tree := (.split [o17x130, o17x114, o17x32, o17x194,
    o17x680, o17x181, o17x11, o17x224, o17x671, o17x672,
   o17x681, o17x675, o17x682, o17x683, o17x25, o17x676, o17x290, o17x678, o17x437, o17x684]
    q17x0f5_part_0038 q17x0f5_part_0043 q17x0f5_part_0048 q17x0f5_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0055 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0056 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0057 : Tree := (.leaf [o17x684])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0058 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0059 : Tree := (.split [o17x680, o17x686, o17x671, o17x674,
    o17x25, o17x190,
   o17x678] q17x0f5_part_0055 q17x0f5_part_0056 q17x0f5_part_0057 q17x0f5_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0060 : Tree := (.leaf [o17x68,o17x680])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0061 : Tree := (.leaf [o17x136,o17x226,o17x688])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0062 : Tree := (.leaf [o17x680,o17x25,o17x678])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0063 : Tree := (.leaf [o17x162,o17x25,o17x678])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0064 : Tree := (.split
    [o17x686,o17x135,o17x185,o17x314,o17x687] q17x0f5_part_0060 q17x0f5_part_0061 q17x0f5_part_0062
    q17x0f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0065 : Tree := (.leaf [o17x143,o17x684])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0066 : Tree := (.leaf [o17x378,o17x686])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0067 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0068 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0069 : Tree := (.split
    [o17x449,o17x419,o17x185,o17x11,o17x25,o17x437] q17x0f5_part_0065 q17x0f5_part_0066
    q17x0f5_part_0067 q17x0f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0070 : Tree := (.leaf [o17x378,o17x449,o17x419,o17x143])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0071 : Tree := (.split [o17x130, o17x114, o17x414, o17x181,
    o17x7, o17x180, o17x224, o17x681, o17x274, o17x377,
   o17x675, o17x290, o17x685] q17x0f5_part_0059 q17x0f5_part_0064 q17x0f5_part_0069
    q17x0f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0072 : Tree := (.split [o17x170, o17x354, o17x129, o17x664,
    o17x220, o17x429, o17x97, o17x221,
    o17x161, o17x214, o17x119, o17x120, o17x173, o17x101, o17x153, o17x440, o17x182, o17x10,
    o17x665, o17x216, o17x223, o17x434, o17x45, o17x666, o17x123, o17x128, o17x667, o17x668,
    o17x669, o17x670, o17x384, o17x222] q17x0f5_part_0016 q17x0f5_part_0037 q17x0f5_part_0054
    q17x0f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0073 : Tree := (.leaf [o17x664, o17x31, o17x4])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0074 : Tree := (.leaf [o17x31,o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0075 : Tree := (.leaf [o17x664,o17x31,o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0076 : Tree := (.leaf [o17x31,o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0077 : Tree := (.split [o17x354, o17x67,
   o17x94, o17x68, o17x429, o17x70, o17x71, o17x35, o17x121, o17x182, o17x217, o17x39, o17x79,
   o17x179, o17x57, o17x186] q17x0f5_part_0073 q17x0f5_part_0074 q17x0f5_part_0075
    q17x0f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0078 : Tree := (.leaf [o17x79])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0079 : Tree := (.leaf [o17x8])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0080 : Tree := (.leaf [o17x79])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0081 : Tree := (.leaf [o17x162])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0082 : Tree := (.split [o17x94, o17x429, o17x31, o17x32,
    o17x70, o17x35, o17x121, o17x696, o17x182, o17x137,
   o17x39, o17x78, o17x183, o17x697, o17x57, o17x157, o17x112] q17x0f5_part_0078 q17x0f5_part_0079
    q17x0f5_part_0080 q17x0f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0083 : Tree := (.leaf [o17x68, o17x220, o17x221])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0084 : Tree := (.leaf [o17x67,o17x31,o17x183])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0085 : Tree := (.leaf [o17x220,o17x221])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0086 : Tree := (.leaf [o17x31,o17x183])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0087 : Tree := (.split [o17x354, o17x94, o17x664, o17x429,
    o17x70, o17x121, o17x696, o17x182, o17x79, o17x420,
   o17x186, o17x112] q17x0f5_part_0083 q17x0f5_part_0084 q17x0f5_part_0085 q17x0f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0088 : Tree := (.leaf [o17x79, o17x420, o17x697])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0089 : Tree := (.leaf [o17x159,o17x165,o17x57])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0090 : Tree := (.leaf [o17x664,o17x79,o17x420])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0091 : Tree := (.leaf [o17x159,o17x165,o17x669])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0092 : Tree := (.split [o17x67, o17x94, o17x429, o17x31,
    o17x70, o17x162, o17x35, o17x121, o17x696, o17x39,
   o17x183, o17x186, o17x112] q17x0f5_part_0088 q17x0f5_part_0089 q17x0f5_part_0090
    q17x0f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0093 : Tree := (.split [o17x170, o17x129, o17x96, o17x97,
   o17x214, o17x194, o17x120, o17x132, o17x101, o17x181, o17x153, o17x135, o17x136, o17x9,
   o17x180, o17x10, o17x692, o17x143, o17x42, o17x693, o17x199, o17x435, o17x123, o17x146,
   o17x108, o17x478, o17x58, o17x290, o17x694, o17x695, o17x438] q17x0f5_part_0077 q17x0f5_part_0082
    q17x0f5_part_0087 q17x0f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0094 : Tree := (.leaf [o17x165, o17x55])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0095 : Tree := (.leaf [o17x165,o17x55])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0096 : Tree := (.leaf [o17x165])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0097 : Tree := (.leaf [o17x165])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0098 : Tree := (.split [o17x170, o17x159, o17x97, o17x31,
    o17x33, o17x153] q17x0f5_part_0094 q17x0f5_part_0095 q17x0f5_part_0096 q17x0f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0099 : Tree := (.leaf [o17x153])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0100 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0101 : Tree := (.leaf [o17x700])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0102 : Tree := (.leaf [o17x68])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0103 : Tree := (.split [o17x159, o17x262, o17x152, o17x31,
    o17x98, o17x33, o17x155, o17x140, o17x158, o17x165] q17x0f5_part_0099 q17x0f5_part_0100
    q17x0f5_part_0101 q17x0f5_part_0102)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0104 : Tree := (.leaf [o17x33,o17x181])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0105 : Tree := (.leaf [o17x33,o17x153])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0106 : Tree := (.leaf [o17x181,o17x153,o17x511])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0107 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0108 : Tree := (.split
    [o17x170,o17x159,o17x97,o17x31,o17x165,o17x186] q17x0f5_part_0104 q17x0f5_part_0105
    q17x0f5_part_0106 q17x0f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0109 : Tree := (.leaf [o17x33])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0110 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0111 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0112 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0113 : Tree := (.split [o17x159, o17x262, o17x504, o17x98,
    o17x630, o17x38, o17x140, o17x171, o17x701, o17x158,
   o17x511, o17x186] q17x0f5_part_0109 q17x0f5_part_0110 q17x0f5_part_0111 q17x0f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0114 : Tree := (.split [o17x67, o17x94, o17x30, o17x96,
    o17x114, o17x32, o17x162, o17x120, o17x132, o17x100,
   o17x35, o17x506, o17x101, o17x135, o17x136, o17x137, o17x104, o17x698, o17x39, o17x78,
   o17x622, o17x143, o17x42, o17x45, o17x169, o17x48, o17x49, o17x51, o17x107, o17x525, o17x90,
   o17x164, o17x146, o17x510, o17x699, o17x91, o17x108, o17x57, o17x58, o17x290, o17x670,
   o17x112] q17x0f5_part_0098 q17x0f5_part_0103 q17x0f5_part_0108 q17x0f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0115 : Tree := (.leaf [o17x94,
   o17x220, o17x688, o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0116 : Tree := (.leaf [o17x94,o17x9,o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0117 : Tree := (.leaf [o17x220,o17x687])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0118 : Tree := (.leaf [o17x94,o17x112])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0119 : Tree := (.split [o17x664, o17x429, o17x221, o17x114,
    o17x120, o17x101, o17x686,
   o17x136, o17x7, o17x182, o17x692, o17x123, o17x420, o17x675, o17x669, o17x478] q17x0f5_part_0115
    q17x0f5_part_0116 q17x0f5_part_0117 q17x0f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0120 : Tree := (.leaf [o17x664, o17x429, o17x686,
   o17x9, o17x137, o17x79, o17x693, o17x58, o17x694])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0121 : Tree := (.leaf [o17x159,o17x67])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0122 : Tree := (.leaf [o17x159,o17x262,o17x429,o17x693])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0123 : Tree := (.leaf [o17x172,o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0124 : Tree := (.split [o17x94, o17x120, o17x132, o17x101,
    o17x136, o17x199, o17x183, o17x165, o17x669,
   o17x703, o17x478, o17x704, o17x695, o17x438, o17x112] q17x0f5_part_0120 q17x0f5_part_0121
    q17x0f5_part_0122 q17x0f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0125 : Tree := (.leaf [o17x419, o17x7, o17x182,
   o17x224, o17x692])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0126 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0127 : Tree := (.leaf
    [o17x419,o17x7,o17x182,o17x224,o17x692])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0128 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0129 : Tree := (.split [o17x378, o17x221, o17x120, o17x123,
    o17x420, o17x452] q17x0f5_part_0125 q17x0f5_part_0126 q17x0f5_part_0127 q17x0f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0130 : Tree := (.leaf [o17x172,o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0131 : Tree := (.split [o17x170, o17x354, o17x129, o17x97,
    o17x214, o17x162, o17x696, o17x181, o17x180, o17x10,
   o17x143, o17x274, o17x197, o17x434, o17x435, o17x667, o17x377, o17x702, o17x108, o17x186,
   o17x290, o17x190] q17x0f5_part_0119 q17x0f5_part_0124 q17x0f5_part_0129 q17x0f5_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0132 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0133 : Tree := (.leaf [o17x32,o17x35,o17x38,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0134 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0135 : Tree := (.leaf [o17x35,o17x707,o17x548])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0136 : Tree := (.split [o17x96, o17x504,
   o17x49, o17x706, o17x146, o17x91, o17x108, o17x495, o17x511] q17x0f5_part_0132 q17x0f5_part_0133
    q17x0f5_part_0134 q17x0f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0137 : Tree := (.leaf [o17x32, o17x91, o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0138 : Tree := (.leaf [o17x514,o17x51,o17x548,o17x110])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0139 : Tree := (.leaf [o17x514,o17x707,o17x548])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0140 : Tree := (.leaf [o17x514,o17x471,o17x51,o17x548])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0141 : Tree := (.split [o17x96, o17x504, o17x98, o17x35,
    o17x38, o17x49, o17x146, o17x108, o17x495, o17x511] q17x0f5_part_0137 q17x0f5_part_0138
    q17x0f5_part_0139 q17x0f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0142 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0143 : Tree := (.leaf [o17x96,o17x514,o17x108,o17x511])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0144 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0145 : Tree := (.leaf [o17x96,o17x514,o17x108,o17x511])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0146 : Tree := (.split
    [o17x504,o17x153,o17x361,o17x49,o17x706,o17x707,o17x548,o17x667] q17x0f5_part_0142
    q17x0f5_part_0143 q17x0f5_part_0144 q17x0f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0147 : Tree := (.leaf [o17x49, o17x707])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0148 : Tree := (.leaf [o17x471,o17x49,o17x707])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0149 : Tree := (.leaf [o17x471,o17x49,o17x707])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0150 : Tree := (.leaf [o17x471,o17x348])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0151 : Tree := (.split [o17x96, o17x504, o17x514, o17x505,
    o17x356, o17x153, o17x361, o17x548, o17x146,
   o17x108, o17x511] q17x0f5_part_0147 q17x0f5_part_0148 q17x0f5_part_0149 q17x0f5_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0152 : Tree := (.split [o17x172, o17x159, o17x30, o17x262,
    o17x100, o17x140, o17x78, o17x143, o17x512, o17x107,
   o17x525, o17x705, o17x381, o17x90, o17x164, o17x522, o17x478] q17x0f5_part_0136 q17x0f5_part_0141
    q17x0f5_part_0146 q17x0f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0153 : Tree := (.split [o17x130, o17x131, o17x161, o17x166,
    o17x133, o17x167, o17x414, o17x168, o17x519,
   o17x185, o17x163, o17x359, o17x441, o17x103, o17x139, o17x141, o17x174, o17x272, o17x364,
   o17x689, o17x200, o17x128, o17x203, o17x690, o17x177, o17x145, o17x314, o17x691, o17x516,
   o17x383, o17x184, o17x150, o17x61, o17x222] q17x0f5_part_0093 q17x0f5_part_0114 q17x0f5_part_0131
    q17x0f5_part_0152)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0156 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0158 : Tree := (.split [o17x170] q17x0f5_part_0154
    q17x0f5_part_0155 q17x0f5_part_0156 q17x0f5_part_0157)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0159 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0160 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0161 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0162 : Tree := (.leaf [o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0163 : Tree := (.split [] q17x0f5_part_0159 q17x0f5_part_0160
    q17x0f5_part_0161 q17x0f5_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0164 : Tree := (.leaf [o17x170,o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0165 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0166 : Tree := (.leaf [o17x236])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0167 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0168 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0169 : Tree := (.split [o17x362] q17x0f5_part_0165
    q17x0f5_part_0166 q17x0f5_part_0167 q17x0f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0170 : Tree := (.split [o17x354, o17x263, o17x161, o17x712,
    o17x395, o17x244,
   o17x182, o17x223, o17x713, o17x672, o17x714, o17x456, o17x715, o17x45, o17x716, o17x717,
   o17x249, o17x718, o17x684, o17x670] q17x0f5_part_0158 q17x0f5_part_0163 q17x0f5_part_0164
    q17x0f5_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0171 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0172 : Tree := (.leaf [o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0173 : Tree := (.leaf [o17x362,o17x672])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0174 : Tree := (.leaf [o17x170,o17x720])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0175 : Tree := (.split [o17x429, o17x221, o17x244, o17x180,
    o17x693,
   o17x456] q17x0f5_part_0171 q17x0f5_part_0172 q17x0f5_part_0173 q17x0f5_part_0174)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0176 : Tree := (.leaf [o17x170,o17x429,o17x221,o17x362])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0177 : Tree := (.leaf [o17x672])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0178 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0179 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0180 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0181 : Tree := (.split
    [o17x712,o17x720,o17x713,o17x388,o17x714,o17x249,o17x721] q17x0f5_part_0177 q17x0f5_part_0178
    q17x0f5_part_0179 q17x0f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0182 : Tree := (.leaf [o17x712,o17x693,o17x714])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0183 : Tree := (.leaf [o17x167,o17x714,o17x249])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0184 : Tree := (.leaf [o17x300,o17x712])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0185 : Tree := (.leaf [o17x358,o17x723,o17x147])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0186 : Tree := (.split
    [o17x720,o17x359,o17x180,o17x722,o17x86] q17x0f5_part_0182 q17x0f5_part_0183 q17x0f5_part_0184
    q17x0f5_part_0185)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0187 : Tree := (.split [o17x354, o17x161, o17x214, o17x185,
    o17x182, o17x246, o17x223, o17x45, o17x719,
   o17x169, o17x718, o17x670, o17x61] q17x0f5_part_0175 q17x0f5_part_0176 q17x0f5_part_0181
    q17x0f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0188 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0189 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0190 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0191 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0192 : Tree := (.split [o17x170,
   o17x724, o17x725, o17x714] q17x0f5_part_0188 q17x0f5_part_0189 q17x0f5_part_0190
    q17x0f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0193 : Tree := (.leaf [o17x354,o17x714,o17x670])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0194 : Tree := (.leaf [o17x354,o17x714,o17x670])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0195 : Tree := (.leaf [o17x392,o17x725])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0196 : Tree := (.leaf [o17x354,o17x392])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0197 : Tree := (.split [o17x300,o17x712,o17x359]
    q17x0f5_part_0193 q17x0f5_part_0194 q17x0f5_part_0195 q17x0f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0198 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0199 : Tree := (.leaf [o17x347])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0200 : Tree := (.leaf [o17x347])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0201 : Tree := (.leaf [o17x347])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0202 : Tree := (.leaf [o17x347])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0203 : Tree := (.split [o17x233,o17x392] q17x0f5_part_0199
    q17x0f5_part_0200 q17x0f5_part_0201 q17x0f5_part_0202)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0204 : Tree := (.split [o17x263, o17x302, o17x395, o17x185,
    o17x182, o17x223, o17x713, o17x715, o17x249,
   o17x417, o17x721, o17x718, o17x400, o17x401, o17x418, o17x424, o17x684] q17x0f5_part_0192
    q17x0f5_part_0197 q17x0f5_part_0198 q17x0f5_part_0203)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0205 : Tree := (.leaf [o17x712, o17x714,
   o17x670])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0206 : Tree := (.leaf [o17x712,o17x180])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0207 : Tree := (.leaf [o17x712])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0208 : Tree := (.leaf [o17x358])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0209 : Tree := (.split [o17x354] q17x0f5_part_0205
    q17x0f5_part_0206 q17x0f5_part_0207 q17x0f5_part_0208)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0213 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0214 : Tree := (.split [o17x354,o17x358,o17x180]
    q17x0f5_part_0210 q17x0f5_part_0211 q17x0f5_part_0212 q17x0f5_part_0213)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0215 : Tree := (.leaf [o17x354])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0216 : Tree := (.leaf [o17x354])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0217 : Tree := (.leaf [o17x238,o17x347])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0218 : Tree := (.leaf [o17x238,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0219 : Tree := (.split [o17x392] q17x0f5_part_0215
    q17x0f5_part_0216 q17x0f5_part_0217 q17x0f5_part_0218)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0220 : Tree := (.leaf [o17x180,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0221 : Tree := (.leaf [o17x180,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0222 : Tree := (.leaf [o17x392,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0223 : Tree := (.leaf [o17x298,o17x271])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0224 : Tree := (.split [o17x354,o17x358] q17x0f5_part_0220
    q17x0f5_part_0221 q17x0f5_part_0222 q17x0f5_part_0223)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0225 : Tree := (.split [o17x300, o17x302, o17x214, o17x413,
    o17x344, o17x395, o17x185, o17x359, o17x713,
   o17x721, o17x400, o17x383, o17x424, o17x438] q17x0f5_part_0209 q17x0f5_part_0214
    q17x0f5_part_0219 q17x0f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0226 : Tree := (.split [o17x378, o17x352, o17x708, o17x228,
    o17x130, o17x449, o17x131, o17x114, o17x419,
   o17x379, o17x328, o17x414, o17x345, o17x346, o17x415, o17x181, o17x709, o17x243, o17x441,
   o17x224, o17x139, o17x681, o17x176, o17x420, o17x422, o17x710, o17x707, o17x290, o17x711,
   o17x452, o17x353, o17x350] q17x0f5_part_0170 q17x0f5_part_0187 q17x0f5_part_0204
    q17x0f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0227 : Tree := (.leaf [o17x221, o17x182, o17x246, o17x224,
   o17x728])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0228 : Tree := (.leaf [o17x172])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0229 : Tree := (.leaf
    [o17x221,o17x182,o17x246,o17x224,o17x728])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0230 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0231 : Tree := (.split [o17x170,
   o17x419, o17x345, o17x434, o17x350, o17x222] q17x0f5_part_0227 q17x0f5_part_0228
    q17x0f5_part_0229 q17x0f5_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0232 : Tree := (.leaf [o17x172,o17x170])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0233 : Tree := (.leaf [o17x228, o17x722])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0234 : Tree := (.leaf [o17x324,o17x334])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0235 : Tree := (.leaf [o17x228,o17x324,o17x334,o17x723])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0236 : Tree := (.leaf [o17x324,o17x242,o17x334])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0237 : Tree := (.split [o17x708, o17x449, o17x161, o17x419,
    o17x328, o17x720, o17x345, o17x358, o17x246,
   o17x224, o17x728, o17x729, o17x710, o17x548, o17x282, o17x350] q17x0f5_part_0233
    q17x0f5_part_0234 q17x0f5_part_0235 q17x0f5_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0238 : Tree := (.leaf [o17x172, o17x30, o17x449,
   o17x732])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0239 : Tree := (.leaf [o17x172,o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0240 : Tree := (.leaf
    [o17x708,o17x449,o17x720,o17x242,o17x357,o17x310,o17x733,o17x282,o17x732])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0241 : Tree := (.leaf [o17x172,o17x30])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0242 : Tree := (.split [o17x324, o17x328, o17x345, o17x355,
    o17x358, o17x730, o17x729, o17x218, o17x334,
   o17x731, o17x710, o17x376, o17x548, o17x411, o17x386] q17x0f5_part_0238 q17x0f5_part_0239
    q17x0f5_part_0240 q17x0f5_part_0241)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0243 : Tree := (.split [o17x378, o17x352, o17x130, o17x131,
   o17x727, o17x167, o17x414, o17x185, o17x243, o17x223, o17x362, o17x388, o17x45, o17x169,
   o17x690, o17x707, o17x348, o17x164, o17x451, o17x452, o17x412, o17x61] q17x0f5_part_0231
    q17x0f5_part_0232 q17x0f5_part_0237 q17x0f5_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0244 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0245 : Tree := (.leaf [o17x325,o17x504,o17x348,o17x493])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0246 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0247 : Tree := (.leaf [o17x325,o17x504,o17x348,o17x493])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0248 : Tree := (.split [o17x514,
   o17x139, o17x140, o17x177, o17x707, o17x283, o17x667, o17x478] q17x0f5_part_0244
    q17x0f5_part_0245 q17x0f5_part_0246 q17x0f5_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0249 : Tree := (.leaf [o17x505, o17x283, o17x667])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0250 : Tree := (.leaf [o17x505,o17x108])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0251 : Tree := (.leaf [o17x283,o17x667])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0252 : Tree := (.leaf [o17x505,o17x283,o17x667])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0253 : Tree := (.split [o17x325, o17x504, o17x514, o17x471,
    o17x138, o17x139, o17x140, o17x367, o17x348,
   o17x493, o17x478] q17x0f5_part_0249 q17x0f5_part_0250 q17x0f5_part_0251 q17x0f5_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0254 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0255 : Tree := (.leaf [o17x267,o17x667,o17x478])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0256 : Tree := (.leaf [o17x378])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0257 : Tree := (.leaf [o17x263,o17x267,o17x268,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0258 : Tree := (.split [o17x325, o17x514, o17x312, o17x367,
    o17x348, o17x544, o17x493, o17x283, o17x734] q17x0f5_part_0254 q17x0f5_part_0255
    q17x0f5_part_0256 q17x0f5_part_0257)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0259 : Tree := (.leaf [o17x504, o17x667, o17x478])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0260 : Tree := (.leaf [o17x504,o17x505,o17x336,o17x287])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0261 : Tree := (.leaf [o17x263,o17x312,o17x336])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0262 : Tree := (.leaf [o17x504,o17x336,o17x281,o17x287])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0263 : Tree := (.split [o17x325, o17x514, o17x267, o17x268,
    o17x367, o17x348, o17x544, o17x493, o17x283] q17x0f5_part_0259 q17x0f5_part_0260
    q17x0f5_part_0261 q17x0f5_part_0262)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0264 : Tree := (.split [o17x172, o17x159, o17x30, o17x262,
    o17x330, o17x361, o17x309, o17x362, o17x512,
   o17x548, o17x164, o17x522, o17x337, o17x691, o17x516, o17x179, o17x319] q17x0f5_part_0248
    q17x0f5_part_0253 q17x0f5_part_0258 q17x0f5_part_0263)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0265 : Tree := (.leaf [o17x228, o17x419])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0266 : Tree := (.leaf [o17x264,o17x386])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0267 : Tree := (.leaf [o17x300,o17x228,o17x419])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0268 : Tree := (.leaf [o17x301,o17x264,o17x281])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0269 : Tree := (.split [o17x708, o17x130, o17x324, o17x449,
    o17x302, o17x727, o17x344,
   o17x224, o17x310, o17x334, o17x710, o17x164] q17x0f5_part_0265 q17x0f5_part_0266
    q17x0f5_part_0267 q17x0f5_part_0268)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0270 : Tree := (.leaf [o17x708, o17x310, o17x710])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0271 : Tree := (.leaf [o17x172,o17x710,o17x376])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0272 : Tree := (.leaf [o17x310,o17x276,o17x710])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0273 : Tree := (.leaf [o17x172,o17x376,o17x281])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0274 : Tree := (.split [o17x301, o17x324, o17x449, o17x264,
    o17x302, o17x513, o17x727, o17x267, o17x167,
   o17x271, o17x334, o17x164, o17x386] q17x0f5_part_0270 q17x0f5_part_0271 q17x0f5_part_0272
    q17x0f5_part_0273)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0275 : Tree := (.leaf [o17x419, o17x334])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0276 : Tree := (.leaf [o17x264,o17x334])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0277 : Tree := (.leaf [o17x419,o17x238])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0278 : Tree := (.leaf [o17x264,o17x334])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0279 : Tree := (.split [o17x300, o17x301, o17x130, o17x324,
    o17x449, o17x302, o17x267, o17x344, o17x303,
   o17x224, o17x416, o17x271, o17x310, o17x381, o17x281, o17x164] q17x0f5_part_0275
    q17x0f5_part_0276 q17x0f5_part_0277 q17x0f5_part_0278)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0280 : Tree := (.leaf [o17x310])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0281 : Tree := (.leaf [o17x167])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0282 : Tree := (.leaf [o17x310])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0283 : Tree := (.leaf [o17x245])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0284 : Tree := (.split [o17x324, o17x449, o17x263, o17x264,
    o17x302, o17x513, o17x727, o17x267, o17x357,
   o17x224, o17x271, o17x309, o17x276, o17x334, o17x281, o17x372, o17x386] q17x0f5_part_0280
    q17x0f5_part_0281 q17x0f5_part_0282 q17x0f5_part_0283)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0285 : Tree := (.split [o17x378, o17x352, o17x325, o17x131,
    o17x328, o17x414, o17x345, o17x395, o17x355,
   o17x242, o17x185, o17x243, o17x358, o17x359, o17x223, o17x139, o17x728, o17x362, o17x730,
   o17x218, o17x45, o17x733, o17x367, o17x348, o17x548, o17x282, o17x451, o17x411, o17x732,
   o17x296, o17x350] q17x0f5_part_0269 q17x0f5_part_0274 q17x0f5_part_0279 q17x0f5_part_0284)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0286 : Tree := (.leaf [o17x223, o17x139, o17x493])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0287 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0288 : Tree := (.leaf [o17x266,o17x223])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0289 : Tree := (.leaf [o17x266,o17x139])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0290 : Tree := (.split [o17x172, o17x378, o17x131, o17x264,
    o17x376, o17x164] q17x0f5_part_0286 q17x0f5_part_0287 q17x0f5_part_0288 q17x0f5_part_0289)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0291 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0292 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0293 : Tree := (.leaf [o17x266])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0294 : Tree := (.leaf [o17x159])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0295 : Tree := (.split [o17x172, o17x30, o17x327, o17x514,
    o17x662, o17x268, o17x361, o17x376, o17x336,
   o17x493, o17x164, o17x737, o17x374] q17x0f5_part_0291 q17x0f5_part_0292 q17x0f5_part_0293
    q17x0f5_part_0294)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0296 : Tree := (.leaf [o17x376])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0297 : Tree := (.leaf [o17x376])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0298 : Tree := (.leaf [o17x376,o17x279])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0299 : Tree := (.leaf [o17x376,o17x279])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0300 : Tree := (.split
    [o17x172,o17x378,o17x131,o17x264,o17x266,o17x139] q17x0f5_part_0296 q17x0f5_part_0297
    q17x0f5_part_0298 q17x0f5_part_0299)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0301 : Tree := (.leaf [o17x738])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0302 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0303 : Tree := (.leaf [o17x131,o17x371])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0304 : Tree := (.leaf [o17x300])
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0305 : Tree := (.split [o17x172, o17x30, o17x369, o17x327,
    o17x264, o17x266, o17x370, o17x361, o17x376,
   o17x374] q17x0f5_part_0301 q17x0f5_part_0302 q17x0f5_part_0303 q17x0f5_part_0304)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0306 : Tree := (.split [o17x262, o17x301, o17x324, o17x325,
    o17x263, o17x161, o17x328, o17x513, o17x267,
   o17x330, o17x167, o17x345, o17x355, o17x168, o17x357, o17x358, o17x359, o17x735, o17x271,
   o17x309, o17x627, o17x362, o17x681, o17x45, o17x334, o17x312, o17x518, o17x736, o17x367,
   o17x348, o17x281, o17x282, o17x283, o17x377, o17x285, o17x337, o17x287, o17x516, o17x319,
   o17x186, o17x290, o17x296] q17x0f5_part_0290 q17x0f5_part_0295 q17x0f5_part_0300
    q17x0f5_part_0305)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0307 : Tree := (.split [o17x354, o17x97, o17x114, o17x214,
    o17x162, o17x127, o17x192, o17x134, o17x153,
   o17x135, o17x440, o17x72, o17x180, o17x489, o17x104, o17x360, o17x142, o17x274, o17x171,
   o17x385, o17x175, o17x420, o17x86, o17x87, o17x525, o17x705, o17x382, o17x404, o17x702,
   o17x726, o17x409, o17x147, o17x62, o17x353] q17x0f5_part_0243 q17x0f5_part_0264 q17x0f5_part_0285
    q17x0f5_part_0306)
/-- Generated certificate helper. -/
noncomputable def q17x0f5_part_0308 : Tree := (.split [] q17x0f5_part_0072 q17x0f5_part_0153
    q17x0f5_part_0226 q17x0f5_part_0307)

/-- Generated certificate tree. -/
noncomputable def q17x0f5 : Tree := q17x0f5_part_0308
theorem okq17x0f5 : (covered 17 dirs17 (0, 1, 3) (0, 0, -1) (1, 1, 0) q17x0f5 |||
  (sunMask% [
      "401200000024z23/8z40/100400000008z38/8z46/1z94/8060000000cz21/1z67/2z155/8z126",
      "/208z19/4z14/8z396/2z156/1010024000004z102/2404800000008z47/4z39/2z10/1z22/2z7",
      "6/700010002z44/2z36/1z295/2z36/2z439/4z66/208000004000000004z65/4z63/8z36/8480",
      "000024z13/8z90/1018000000cz18/4z103/4z134/2020000001z139/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
