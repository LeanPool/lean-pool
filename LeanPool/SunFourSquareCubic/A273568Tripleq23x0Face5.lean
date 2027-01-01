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


/-- Subdivision tree `q23x0f5` for the tripleq23x0face5 case. -/
noncomputable def q23x0f5_part_0000 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0001 : Tree := (.leaf [o23x293])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0005 : Tree := (.split
    [o23x1,o23x245,o23x130,o23x270,o23x88,o23x247,o23x110,o23x125] q23x0f5_part_0001
    q23x0f5_part_0002 q23x0f5_part_0003 q23x0f5_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0006 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0007 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0008 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0009 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0010 : Tree := (.split
    [o23x495,o23x427,o23x270,o23x553,o23x540] q23x0f5_part_0006 q23x0f5_part_0007 q23x0f5_part_0008
    q23x0f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0011 : Tree := (.leaf [o23x245,o23x130,o23x88])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0012 : Tree := (.leaf [o23x245,o23x172,o23x130,o23x110])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0013 : Tree := (.leaf [o23x172,o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0014 : Tree := (.leaf [o23x172,o23x130,o23x510])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0015 : Tree := (.split
    [o23x80,o23x427,o23x270,o23x553,o23x247,o23x556] q23x0f5_part_0011 q23x0f5_part_0012
    q23x0f5_part_0013 q23x0f5_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0016 : Tree := (.split [o23x269, o23x127, o23x4, o23x129,
    o23x170, o23x273, o23x246,
    o23x263, o23x83, o23x453, o23x86, o23x264, o23x889, o23x248, o23x12, o23x136, o23x890,
    o23x576, o23x277, o23x18, o23x528, o23x250, o23x251, o23x274, o23x107, o23x276, o23x20,
    o23x411, o23x891] q23x0f5_part_0000 q23x0f5_part_0005 q23x0f5_part_0010 q23x0f5_part_0015)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0017 : Tree := (.leaf [o23x33, o23x269])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0018 : Tree := (.leaf [o23x33,o23x193])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0019 : Tree := (.leaf [o23x172,o23x553])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0020 : Tree := (.leaf [o23x172,o23x33])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0021 : Tree := (.split [o23x245, o23x127, o23x85, o23x18,
    o23x251,
   o23x107, o23x276, o23x125] q23x0f5_part_0017 q23x0f5_part_0018 q23x0f5_part_0019
    q23x0f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0022 : Tree := (.leaf [o23x245])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0023 : Tree := (.leaf [o23x78])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0024 : Tree := (.leaf [o23x453,o23x528])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0025 : Tree := (.leaf [o23x453,o23x528])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0026 : Tree := (.split
    [o23x172,o23x33,o23x5,o23x85,o23x894,o23x18,o23x251,o23x143,o23x57] q23x0f5_part_0022
    q23x0f5_part_0023 q23x0f5_part_0024 q23x0f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0027 : Tree := (.leaf [o23x85])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0028 : Tree := (.leaf [o23x33,o23x85])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0031 : Tree := (.split
    [o23x172,o23x427,o23x127,o23x453,o23x553,o23x18,o23x528,o23x251,o23x276] q23x0f5_part_0027
    q23x0f5_part_0028 q23x0f5_part_0029 q23x0f5_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0032 : Tree := (.leaf [o23x85,o23x553,o23x18])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0033 : Tree := (.leaf [o23x85,o23x18,o23x143,o23x57])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0034 : Tree := (.leaf [o23x553,o23x18,o23x701])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0035 : Tree := (.leaf [o23x553,o23x701,o23x57])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0036 : Tree := (.split
    [o23x172,o23x33,o23x427,o23x127,o23x453,o23x528] q23x0f5_part_0032 q23x0f5_part_0033
    q23x0f5_part_0034 q23x0f5_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0037 : Tree := (.split [o23x80, o23x4, o23x173, o23x129,
    o23x130, o23x174, o23x34, o23x263, o23x233, o23x86,
   o23x264, o23x88, o23x892, o23x247, o23x12, o23x136, o23x711, o23x576, o23x275, o23x250,
   o23x110, o23x893, o23x231, o23x601] q23x0f5_part_0021 q23x0f5_part_0026 q23x0f5_part_0031
    q23x0f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0038 : Tree := (.leaf [o23x526])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0040 : Tree := (.leaf [o23x130])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0041 : Tree := (.leaf [o23x896])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0042 : Tree := (.split [o23x495,
   o23x270, o23x86, o23x589, o23x540] q23x0f5_part_0038 q23x0f5_part_0039 q23x0f5_part_0040
    q23x0f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0043 : Tree := (.leaf [o23x495,o23x270])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0044 : Tree := (.leaf [o23x80,o23x270])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0045 : Tree := (.leaf [o23x495,o23x270,o23x540])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0046 : Tree := (.leaf [o23x701,o23x897])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0047 : Tree := (.split
    [o23x246,o23x86,o23x250,o23x589,o23x536,o23x539] q23x0f5_part_0043 q23x0f5_part_0044
    q23x0f5_part_0045 q23x0f5_part_0046)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0048 : Tree := (.leaf [o23x130,o23x86,o23x589])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0049 : Tree := (.leaf [o23x86,o23x589])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0050 : Tree := (.leaf [o23x130,o23x19,o23x589,o23x331])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0051 : Tree := (.leaf [o23x541,o23x19,o23x589])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0052 : Tree := (.split [o23x495,o23x270,o23x540,o23x896]
    q23x0f5_part_0048 q23x0f5_part_0049 q23x0f5_part_0050 q23x0f5_part_0051)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0053 : Tree := (.leaf [o23x495, o23x270, o23x86, o23x589,
   o23x540, o23x896])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0054 : Tree := (.leaf [o23x86,o23x589])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0055 : Tree := (.leaf [o23x495,o23x128,o23x270,o23x541])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0056 : Tree := (.leaf [o23x495,o23x128,o23x898,o23x896])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0057 : Tree := (.split [o23x701, o23x897, o23x536, o23x539,
    o23x332] q23x0f5_part_0053 q23x0f5_part_0054 q23x0f5_part_0055 q23x0f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0058 : Tree := (.split [o23x172, o23x269, o23x427, o23x127,
    o23x4, o23x170, o23x263, o23x453, o23x553, o23x264,
   o23x436, o23x574, o23x889, o23x618, o23x556, o23x592, o23x576, o23x18, o23x528, o23x895,
   o23x500, o23x251, o23x276, o23x411, o23x547, o23x570, o23x609, o23x510] q23x0f5_part_0042
    q23x0f5_part_0047 q23x0f5_part_0052 q23x0f5_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0059 : Tree := (.leaf [o23x80, o23x247])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0060 : Tree := (.leaf
    [o23x80,o23x247,o23x701,o23x893,o23x649])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0061 : Tree := (.leaf [o23x701,o23x897,o23x536,o23x539])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0062 : Tree := (.leaf [o23x80,o23x701,o23x649])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0063 : Tree := (.split [o23x4, o23x246,
   o23x233, o23x462, o23x86, o23x264, o23x889, o23x576, o23x275, o23x18, o23x250, o23x251,
   o23x276, o23x510] q23x0f5_part_0059 q23x0f5_part_0060 q23x0f5_part_0061 q23x0f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0064 : Tree := (.leaf [o23x80, o23x247, o23x175, o23x18,
    o23x250, o23x276])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0065 : Tree := (.leaf
    [o23x33,o23x246,o23x87,o23x247,o23x175,o23x57])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0066 : Tree := (.leaf [o23x246,o23x18,o23x276,o23x900])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0067 : Tree := (.leaf
    [o23x87,o23x344,o23x741,o23x276,o23x900,o23x901,o23x902])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0068 : Tree := (.split [o23x4, o23x233, o23x86, o23x264,
    o23x91, o23x889, o23x576, o23x275, o23x110, o23x701,
   o23x893, o23x649] q23x0f5_part_0064 q23x0f5_part_0065 q23x0f5_part_0066 q23x0f5_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0069 : Tree := (.leaf [o23x86, o23x275])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0070 : Tree := (.leaf [o23x495,o23x86,o23x275])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0071 : Tree := (.leaf [o23x495,o23x128])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0072 : Tree := (.leaf [o23x495,o23x128])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0073 : Tree := (.split [o23x4, o23x462, o23x264, o23x889,
    o23x544, o23x18, o23x251, o23x276, o23x701, o23x897,
   o23x536, o23x903, o23x539, o23x332, o23x904] q23x0f5_part_0069 q23x0f5_part_0070
    q23x0f5_part_0071 q23x0f5_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0074 : Tree := (.leaf [o23x462, o23x86, o23x264,
   o23x18, o23x904])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0075 : Tree := (.leaf [o23x264,o23x344,o23x893,o23x902])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0076 : Tree := (.leaf [o23x462,o23x905])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0077 : Tree := (.leaf
    [o23x41,o23x344,o23x176,o23x743,o23x906,o23x902])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0078 : Tree := (.split [o23x495, o23x128, o23x889, o23x544,
    o23x276, o23x649] q23x0f5_part_0074 q23x0f5_part_0075 q23x0f5_part_0076 q23x0f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0079 : Tree := (.split [o23x172, o23x427, o23x127, o23x173,
    o23x174, o23x429, o23x899, o23x453, o23x553,
   o23x136, o23x556, o23x528, o23x500, o23x460, o23x411, o23x664] q23x0f5_part_0063
    q23x0f5_part_0068 q23x0f5_part_0073 q23x0f5_part_0078)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0080 : Tree := (.split [o23x211, o23x467, o23x168, o23x278,
    o23x271, o23x169, o23x157, o23x499,
    o23x135, o23x883, o23x884, o23x281, o23x585, o23x140, o23x265, o23x266, o23x403, o23x178,
    o23x194, o23x179, o23x885, o23x267, o23x586, o23x219, o23x109, o23x121, o23x448, o23x619,
    o23x505, o23x886, o23x887, o23x291, o23x68, o23x228, o23x258, o23x230, o23x71, o23x888,
    o23x289, o23x272] q23x0f5_part_0016 q23x0f5_part_0037 q23x0f5_part_0058 q23x0f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0081 : Tree := (.leaf [o23x278, o23x271, o23x884])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0082 : Tree := (.leaf [o23x84,o23x141,o23x76])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0083 : Tree := (.leaf [o23x271,o23x453,o23x884])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0084 : Tree := (.leaf [o23x84,o23x141,o23x76])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0085 : Tree := (.split [o23x467, o23x79, o23x126, o23x80,
    o23x246, o23x85,
   o23x281, o23x12, o23x48, o23x63, o23x258] q23x0f5_part_0081 q23x0f5_part_0082 q23x0f5_part_0083
    q23x0f5_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0086 : Tree := (.leaf [o23x80, o23x281,
   o23x120, o23x258])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0087 : Tree := (.leaf [o23x181,o23x701,o23x120])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0088 : Tree := (.leaf [o23x281,o23x701])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0089 : Tree := (.leaf [o23x181,o23x701,o23x120])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0090 : Tree := (.split [o23x79, o23x126, o23x128, o23x35,
    o23x84, o23x85, o23x149, o23x39, o23x40, o23x92,
   o23x12, o23x141, o23x100, o23x218, o23x48, o23x63, o23x188, o23x76] q23x0f5_part_0086
    q23x0f5_part_0087 q23x0f5_part_0088 q23x0f5_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0091 : Tree := (.leaf [o23x80, o23x271,
   o23x528])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0092 : Tree := (.leaf [o23x79,o23x84,o23x48])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0093 : Tree := (.leaf [o23x271,o23x86,o23x528,o23x411])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0094 : Tree := (.leaf [o23x84,o23x528,o23x48])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0095 : Tree := (.split [o23x467, o23x126, o23x278, o23x427,
    o23x127, o23x130, o23x35, o23x453, o23x264,
   o23x884, o23x281, o23x701, o23x197, o23x914, o23x121, o23x258] q23x0f5_part_0091
    q23x0f5_part_0092 q23x0f5_part_0093 q23x0f5_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0096 : Tree := (.leaf [o23x467, o23x453, o23x281])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0097 : Tree := (.leaf [o23x199,o23x35,o23x92,o23x197])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0098 : Tree := (.leaf [o23x467,o23x453,o23x281])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0099 : Tree := (.leaf [o23x199,o23x445])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0100 : Tree := (.split [o23x79, o23x126, o23x427, o23x128,
    o23x337, o23x84, o23x149, o23x141, o23x703, o23x915,
   o23x48, o23x701, o23x188, o23x916, o23x76] q23x0f5_part_0096 q23x0f5_part_0097 q23x0f5_part_0098
    q23x0f5_part_0099)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0101 : Tree := (.split [o23x211, o23x168, o23x33, o23x169,
    o23x129, o23x157,
   o23x581, o23x911, o23x135, o23x38, o23x88, o23x883, o23x91, o23x11, o23x892, o23x42, o23x136,
   o23x96, o23x265, o23x266, o23x177, o23x403, o23x46, o23x741, o23x714, o23x267, o23x222,
   o23x143, o23x664, o23x225, o23x912, o23x61, o23x226, o23x62, o23x65, o23x227, o23x901,
   o23x190, o23x291, o23x75, o23x913] q23x0f5_part_0085 q23x0f5_part_0090 q23x0f5_part_0095
    q23x0f5_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0102 : Tree := (.leaf [o23x168, o23x157, o23x197])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0103 : Tree := (.leaf [o23x157,o23x445,o23x82])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0104 : Tree := (.leaf [o23x168,o23x157])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0105 : Tree := (.leaf [o23x445,o23x82])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0106 : Tree := (.split [o23x211, o23x199, o23x34, o23x204,
    o23x35, o23x911, o23x883,
   o23x92, o23x10, o23x664] q23x0f5_part_0102 q23x0f5_part_0103 q23x0f5_part_0104 q23x0f5_part_0105)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0107 : Tree := (.leaf [o23x34, o23x35, o23x883, o23x40,
   o23x664])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0108 : Tree := (.leaf [o23x80,o23x35,o23x207])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0109 : Tree := (.leaf
    [o23x35,o23x883,o23x202,o23x207,o23x918,o23x664])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0110 : Tree := (.leaf [o23x80,o23x626,o23x207,o23x664])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0111 : Tree := (.split [o23x199, o23x200, o23x445, o23x204,
    o23x82, o23x134, o23x201, o23x10, o23x43, o23x266,
   o23x198, o23x689, o23x180, o23x208, o23x209, o23x699] q23x0f5_part_0107 q23x0f5_part_0108
    q23x0f5_part_0109 q23x0f5_part_0110)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0112 : Tree := (.leaf [o23x168, o23x157, o23x34,
   o23x35, o23x911, o23x92, o23x10])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0113 : Tree := (.leaf [o23x911,o23x10,o23x152,o23x63])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0114 : Tree := (.leaf [o23x168,o23x157,o23x911,o23x10])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0115 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0116 : Tree := (.split [o23x211, o23x199, o23x445, o23x204,
    o23x883, o23x664] q23x0f5_part_0112 q23x0f5_part_0113 q23x0f5_part_0114 q23x0f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0117 : Tree := (.leaf [o23x134, o23x883, o23x468,
   o23x403, o23x198, o23x180, o23x912])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0118 : Tree := (.leaf [o23x215,o23x514,o23x134,o23x198])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0119 : Tree := (.leaf
    [o23x215,o23x427,o23x514,o23x403,o23x198,o23x912])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0120 : Tree := (.leaf
    [o23x215,o23x427,o23x514,o23x403,o23x198,o23x702,o23x410])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0121 : Tree := (.split [o23x199, o23x200, o23x445, o23x204,
    o23x201, o23x202, o23x266, o23x626, o23x207,
   o23x208, o23x209, o23x664, o23x152, o23x699, o23x414] q23x0f5_part_0117 q23x0f5_part_0118
    q23x0f5_part_0119 q23x0f5_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0122 : Tree := (.split [o23x79, o23x126, o23x32, o23x33,
    o23x127, o23x128, o23x129, o23x337, o23x131, o23x132,
   o23x84, o23x149, o23x38, o23x88, o23x91, o23x11, o23x42, o23x136, o23x137, o23x192, o23x138,
   o23x917, o23x141, o23x96, o23x98, o23x177, o23x703, o23x205, o23x212, o23x46, o23x716, o23x48,
   o23x181, o23x143, o23x182, o23x447, o23x21, o23x363, o23x723, o23x52, o23x117, o23x118,
   o23x184, o23x701, o23x120, o23x225, o23x186, o23x62, o23x188, o23x695, o23x190, o23x72,
   o23x75, o23x76, o23x721] q23x0f5_part_0106 q23x0f5_part_0111 q23x0f5_part_0116 q23x0f5_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0123 : Tree := (.leaf [o23x271, o23x581, o23x86, o23x553])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0124 : Tree := (.leaf
    [o23x126,o23x130,o23x581,o23x84,o23x344,o23x75])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0125 : Tree := (.leaf [o23x271,o23x581,o23x899,o23x553])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0126 : Tree := (.leaf
    [o23x126,o23x553,o23x556,o23x276,o23x120,o23x75])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0127 : Tree := (.split [o23x278, o23x33, o23x169, o23x429,
    o23x279,
   o23x911, o23x149, o23x135, o23x264, o23x88, o23x884, o23x281, o23x923, o23x96, o23x175,
   o23x741, o23x528, o23x500, o23x143, o23x411, o23x65, o23x901, o23x190, o23x258] q23x0f5_part_0123
    q23x0f5_part_0124 q23x0f5_part_0125 q23x0f5_part_0126)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0128 : Tree := (.leaf [o23x581, o23x279, o23x281, o23x923,
    o23x48, o23x190])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0129 : Tree := (.leaf [o23x199,o23x79,o23x48])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0130 : Tree := (.leaf [o23x199,o23x200])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0131 : Tree := (.leaf [o23x215,o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0132 : Tree := (.split [o23x126, o23x33, o23x169, o23x128,
    o23x84, o23x149, o23x88, o23x344, o23x141, o23x96,
   o23x703, o23x46, o23x143, o23x924, o23x120, o23x373, o23x62, o23x925, o23x75, o23x76]
    q23x0f5_part_0128 q23x0f5_part_0129 q23x0f5_part_0130 q23x0f5_part_0131)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0133 : Tree := (.leaf [o23x169, o23x149])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0134 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0135 : Tree := (.leaf [o23x169,o23x175])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0136 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0137 : Tree := (.split [o23x495, o23x128, o23x429, o23x135,
    o23x553, o23x344, o23x528, o23x743, o23x926,
   o23x276, o23x906, o23x927, o23x258, o23x424] q23x0f5_part_0133 q23x0f5_part_0134
    q23x0f5_part_0135 q23x0f5_part_0136)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0138 : Tree := (.leaf [o23x215,o23x495])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0139 : Tree := (.split [o23x211, o23x467, o23x168, o23x427,
    o23x127, o23x129, o23x157, o23x453, o23x883,
   o23x919, o23x91, o23x42, o23x136, o23x544, o23x266, o23x177, o23x403, o23x915, o23x920,
   o23x222, o23x356, o23x921, o23x664, o23x701, o23x914, o23x121, o23x225, o23x912, o23x226,
   o23x493, o23x448, o23x66, o23x922] q23x0f5_part_0127 q23x0f5_part_0132 q23x0f5_part_0137
    q23x0f5_part_0138)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0140 : Tree := (.leaf [o23x211])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0141 : Tree := (.leaf [o23x626,o23x533,o23x699])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0142 : Tree := (.leaf [o23x211])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0143 : Tree := (.leaf [o23x707,o23x626,o23x699])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0144 : Tree := (.split [o23x129, o23x91, o23x96, o23x403,
    o23x186, o23x912] q23x0f5_part_0140 q23x0f5_part_0141 q23x0f5_part_0142 q23x0f5_part_0143)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0145 : Tree := (.leaf [o23x129,o23x96])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0146 : Tree := (.leaf [o23x198,o23x410])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0147 : Tree := (.leaf [o23x386])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0148 : Tree := (.leaf [o23x386])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0149 : Tree := (.split
    [o23x91,o23x707,o23x626,o23x403,o23x533,o23x186,o23x699] q23x0f5_part_0145 q23x0f5_part_0146
    q23x0f5_part_0147 q23x0f5_part_0148)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0150 : Tree := (.leaf [o23x211])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0152 : Tree := (.leaf [o23x211])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0154 : Tree := (.split [o23x129, o23x386, o23x436, o23x707,
    o23x626, o23x403, o23x370, o23x533, o23x476] q23x0f5_part_0150 q23x0f5_part_0151
    q23x0f5_part_0152 q23x0f5_part_0153)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0155 : Tree := (.leaf [o23x347,o23x403])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0156 : Tree := (.leaf [o23x518])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0157 : Tree := (.leaf [o23x129,o23x290,o23x370,o23x518])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0158 : Tree := (.leaf
    [o23x347,o23x290,o23x370,o23x518,o23x705])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0159 : Tree := (.split
    [o23x386,o23x436,o23x707,o23x626,o23x236,o23x533] q23x0f5_part_0155 q23x0f5_part_0156
    q23x0f5_part_0157 q23x0f5_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0160 : Tree := (.split [o23x215, o23x199, o23x32, o23x200,
    o23x427, o23x132, o23x514, o23x686, o23x481,
   o23x919, o23x192, o23x917, o23x141, o23x544, o23x266, o23x688, o23x468, o23x177, o23x703,
   o23x447, o23x237, o23x53, o23x366, o23x209, o23x152, o23x661, o23x373, o23x414, o23x62]
    q23x0f5_part_0144 q23x0f5_part_0149 q23x0f5_part_0154 q23x0f5_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0161 : Tree := (.split [o23x172, o23x173, o23x174, o23x217,
    o23x662, o23x233, o23x87, o23x280, o23x482, o23x41,
   o23x150, o23x585, o23x193, o23x711, o23x140, o23x176, o23x275, o23x178, o23x907, o23x179,
   o23x908, o23x206, o23x590, o23x110, o23x473, o23x252, o23x407, o23x909, o23x256, o23x51,
   o23x183, o23x153, o23x449, o23x57, o23x238, o23x189, o23x910, o23x649, o23x69, o23x272,
   o23x591, o23x229, o23x902] q23x0f5_part_0101 q23x0f5_part_0122 q23x0f5_part_0139
    q23x0f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0162 : Tree := (.leaf [o23x428, o23x19, o23x331, o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0163 : Tree := (.leaf [o23x264,o23x331,o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0164 : Tree := (.leaf [o23x428,o23x383,o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0165 : Tree := (.leaf [o23x383,o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0166 : Tree := (.split [o23x211, o23x546, o23x249, o23x895]
    q23x0f5_part_0162 q23x0f5_part_0163 q23x0f5_part_0164 q23x0f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0167 : Tree := (.leaf [o23x211,o23x173,o23x546,o23x264])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0168 : Tree := (.leaf [o23x211,o23x173,o23x895,o23x904])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0169 : Tree := (.leaf
    [o23x211,o23x383,o23x546,o23x249,o23x895,o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0170 : Tree := (.leaf [o23x383,o23x594])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0171 : Tree := (.split
    [o23x18,o23x251,o23x935,o23x255,o23x729] q23x0f5_part_0167 q23x0f5_part_0168 q23x0f5_part_0169
    q23x0f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0172 : Tree := (.leaf [o23x428])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0173 : Tree := (.leaf [o23x895])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0174 : Tree := (.leaf [o23x248])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0176 : Tree := (.split
    [o23x211,o23x383,o23x546,o23x249,o23x594] q23x0f5_part_0172 q23x0f5_part_0173 q23x0f5_part_0174
    q23x0f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0177 : Tree := (.leaf [o23x211,o23x546,o23x249])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0178 : Tree := (.leaf [o23x935,o23x729])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0179 : Tree := (.leaf [o23x211,o23x546])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0180 : Tree := (.leaf [o23x381,o23x546])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0181 : Tree := (.split
    [o23x383,o23x524,o23x251,o23x255,o23x538,o23x594] q23x0f5_part_0177 q23x0f5_part_0178
    q23x0f5_part_0179 q23x0f5_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0182 : Tree := (.split [o23x467, o23x169, o23x307, o23x427,
    o23x127, o23x157, o23x279, o23x541,
   o23x542, o23x465, o23x583, o23x281, o23x606, o23x585, o23x905, o23x140, o23x607, o23x577,
   o23x885, o23x298, o23x274, o23x223, o23x934, o23x539, o23x332, o23x228, o23x258, o23x272]
    q23x0f5_part_0166 q23x0f5_part_0171 q23x0f5_part_0176 q23x0f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0183 : Tree := (.leaf [o23x211, o23x173])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0184 : Tree := (.leaf [o23x211,o23x173])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0185 : Tree := (.leaf [o23x383,o23x548])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0186 : Tree := (.leaf [o23x211,o23x383,o23x548])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0187 : Tree := (.split [o23x307, o23x166,
   o23x541, o23x905, o23x266, o23x18, o23x251, o23x898, o23x935, o23x909, o23x934, o23x255,
   o23x729, o23x332, o23x272] q23x0f5_part_0183 q23x0f5_part_0184 q23x0f5_part_0185
    q23x0f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0188 : Tree := (.leaf [o23x166,o23x889])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0189 : Tree := (.leaf
    [o23x41,o23x344,o23x175,o23x906,o23x649,o23x902])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0190 : Tree := (.leaf
    [o23x383,o23x166,o23x541,o23x898,o23x332])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0191 : Tree := (.leaf [o23x541,o23x41,o23x937,o23x906])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0192 : Tree := (.split
    [o23x211,o23x173,o23x905,o23x266,o23x743,o23x272] q23x0f5_part_0188 q23x0f5_part_0189
    q23x0f5_part_0190 q23x0f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0193 : Tree := (.leaf [o23x251, o23x935, o23x255, o23x729])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0194 : Tree := (.leaf [o23x381,o23x743,o23x729])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0195 : Tree := (.leaf [o23x381,o23x525])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0196 : Tree := (.leaf
    [o23x381,o23x525,o23x743,o23x937,o23x729])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0197 : Tree := (.split [o23x307, o23x383, o23x166, o23x541,
    o23x524, o23x514, o23x905, o23x607, o23x548,
   o23x223, o23x538, o23x539, o23x332, o23x272] q23x0f5_part_0193 q23x0f5_part_0194
    q23x0f5_part_0195 q23x0f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0198 : Tree := (.leaf [o23x524, o23x909, o23x332, o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0199 : Tree := (.leaf
    [o23x384,o23x41,o23x938,o23x906,o23x909,o23x669,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0200 : Tree := (.leaf
    [o23x381,o23x525,o23x176,o23x538,o23x332,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0201 : Tree := (.leaf
    [o23x335,o23x384,o23x524,o23x525,o23x176,o23x361])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0202 : Tree := (.split [o23x307, o23x383, o23x541, o23x514,
    o23x905, o23x395, o23x607, o23x548, o23x743,
   o23x937, o23x729, o23x424] q23x0f5_part_0198 q23x0f5_part_0199 q23x0f5_part_0200
    q23x0f5_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0203 : Tree := (.split [o23x467, o23x427, o23x127, o23x128,
    o23x129, o23x157, o23x279, o23x936, o23x135,
   o23x438, o23x281, o23x885, o23x353, o23x723, o23x228, o23x258] q23x0f5_part_0187
    q23x0f5_part_0192 q23x0f5_part_0197 q23x0f5_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0204 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0205 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0206 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0207 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0208 : Tree := (.split [o23x211, o23x127, o23x279, o23x546,
    o23x249] q23x0f5_part_0204 q23x0f5_part_0205 q23x0f5_part_0206 q23x0f5_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0209 : Tree := (.leaf [o23x467,o23x223])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0210 : Tree := (.leaf [o23x467,o23x428,o23x223])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0211 : Tree := (.leaf [o23x523,o23x428,o23x385])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0212 : Tree := (.leaf [o23x467,o23x523,o23x428,o23x424])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0213 : Tree := (.split
    [o23x381,o23x127,o23x279,o23x546,o23x281,o23x525] q23x0f5_part_0209 q23x0f5_part_0210
    q23x0f5_part_0211 q23x0f5_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0214 : Tree := (.leaf [o23x334])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0217 : Tree := (.leaf [o23x565])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0219 : Tree := (.split
    [o23x304,o23x523,o23x428,o23x385,o23x546,o23x525,o23x404,o23x424] q23x0f5_part_0215
    q23x0f5_part_0216 q23x0f5_part_0217 q23x0f5_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0220 : Tree := (.split [o23x169, o23x307, o23x427, o23x174,
    o23x383, o23x157, o23x541, o23x542, o23x524,
   o23x387, o23x465, o23x280, o23x939, o23x438, o23x320, o23x526, o23x905, o23x607, o23x550,
   o23x940, o23x885, o23x547, o23x420, o23x538, o23x539, o23x332, o23x258, o23x272, o23x333]
    q23x0f5_part_0208 q23x0f5_part_0213 q23x0f5_part_0214 q23x0f5_part_0219)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0223 : Tree := (.leaf [o23x388])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0224 : Tree := (.leaf [o23x335,o23x388])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0225 : Tree := (.split [o23x467, o23x427, o23x127, o23x157,
   o23x279, o23x539, o23x332, o23x258, o23x272] q23x0f5_part_0221 q23x0f5_part_0222
    q23x0f5_part_0223 q23x0f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0226 : Tree := (.leaf [o23x279,o23x729,o23x332])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0227 : Tree := (.leaf [o23x279,o23x361,o23x729])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0228 : Tree := (.leaf [o23x279,o23x388,o23x332])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0229 : Tree := (.leaf [o23x388,o23x361,o23x332,o23x443])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0230 : Tree := (.split
    [o23x467,o23x335,o23x427,o23x127,o23x157,o23x258] q23x0f5_part_0226 q23x0f5_part_0227
    q23x0f5_part_0228 q23x0f5_part_0229)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0231 : Tree := (.leaf [o23x467, o23x279])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0232 : Tree := (.leaf [o23x467,o23x335])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0233 : Tree := (.leaf [o23x169,o23x335])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0234 : Tree := (.leaf [o23x335,o23x482])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0235 : Tree := (.split [o23x523, o23x427, o23x388, o23x404,
    o23x361, o23x420, o23x539, o23x272] q23x0f5_part_0231 q23x0f5_part_0232 q23x0f5_part_0233
    q23x0f5_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0236 : Tree := (.leaf [o23x157, o23x258])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0237 : Tree := (.leaf [o23x157,o23x258])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0238 : Tree := (.leaf [o23x523])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0239 : Tree := (.leaf [o23x379])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0240 : Tree := (.split [o23x467, o23x335, o23x388, o23x311,
    o23x892, o23x361, o23x539, o23x332, o23x443] q23x0f5_part_0236 q23x0f5_part_0237
    q23x0f5_part_0238 q23x0f5_part_0239)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0241 : Tree := (.split [o23x381, o23x307, o23x128, o23x129,
    o23x428, o23x174, o23x383, o23x385, o23x541,
   o23x542, o23x514, o23x341, o23x687, o23x438, o23x894, o23x525, o23x320, o23x607, o23x548,
   o23x937, o23x512, o23x549, o23x538, o23x424] q23x0f5_part_0225 q23x0f5_part_0230
    q23x0f5_part_0235 q23x0f5_part_0240)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0242 : Tree := (.split [o23x495, o23x464, o23x551, o23x296,
    o23x172, o23x269, o23x429, o23x217, o23x453,
   o23x436, o23x618, o23x928, o23x556, o23x929, o23x543, o23x544, o23x290, o23x102, o23x349,
   o23x511, o23x930, o23x563, o23x350, o23x528, o23x500, o23x931, o23x586, o23x151, o23x219,
   o23x932, o23x558, o23x276, o23x408, o23x619, o23x505, o23x933, o23x545, o23x486, o23x479,
   o23x425] q23x0f5_part_0182 q23x0f5_part_0203 q23x0f5_part_0220 q23x0f5_part_0241)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0243 : Tree := (.leaf [o23x269, o23x176])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0244 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0245 : Tree := (.leaf [o23x269,o23x445])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0246 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0247 : Tree := (.split [o23x211,
   o23x173, o23x429, o23x279, o23x135, o23x41, o23x528, o23x926, o23x110, o23x927, o23x649,
   o23x258, o23x272, o23x902] q23x0f5_part_0243 q23x0f5_part_0244 q23x0f5_part_0245
    q23x0f5_part_0246)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0248 : Tree := (.leaf [o23x215,o23x211])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0249 : Tree := (.leaf [o23x296, o23x279, o23x936, o23x582])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0250 : Tree := (.leaf
    [o23x426,o23x279,o23x386,o23x281,o23x357,o23x407,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0251 : Tree := (.leaf [o23x296,o23x383,o23x279,o23x582])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0252 : Tree := (.leaf
    [o23x426,o23x428,o23x386,o23x582,o23x41,o23x357])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0253 : Tree := (.split [o23x551, o23x269, o23x335, o23x445,
    o23x429, o23x385, o23x541, o23x948, o23x135,
   o23x553, o23x949, o23x928, o23x556, o23x397, o23x176, o23x469, o23x528, o23x938, o23x113,
   o23x368, o23x669, o23x228, o23x258, o23x443] q23x0f5_part_0249 q23x0f5_part_0250
    q23x0f5_part_0251 q23x0f5_part_0252)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0254 : Tree := (.leaf [o23x215, o23x32])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0255 : Tree := (.leaf [o23x215,o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0256 : Tree := (.leaf
    [o23x582,o23x553,o23x949,o23x556,o23x469,o23x378])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0257 : Tree := (.leaf [o23x215,o23x32,o23x378])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0258 : Tree := (.split [o23x426, o23x269, o23x335, o23x173,
    o23x445, o23x385, o23x386, o23x41, o23x397,
   o23x234, o23x626, o23x472, o23x207, o23x357, o23x692, o23x407, o23x53, o23x366, o23x950,
   o23x376, o23x443, o23x951] q23x0f5_part_0254 q23x0f5_part_0255 q23x0f5_part_0256
    q23x0f5_part_0257)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0259 : Tree := (.split [o23x495, o23x464, o23x172, o23x427,
    o23x127,
   o23x174, o23x157, o23x453, o23x438, o23x345, o23x929, o23x917, o23x395, o23x544, o23x266,
   o23x468, o23x102, o23x920, o23x151, o23x353, o23x944, o23x408, o23x503, o23x729, o23x723,
   o23x945, o23x946, o23x504, o23x209, o23x922, o23x947, o23x74, o23x509] q23x0f5_part_0247
    q23x0f5_part_0248 q23x0f5_part_0253 q23x0f5_part_0258)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0260 : Tree := (.leaf [o23x495])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0262 : Tree := (.leaf [o23x495])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0263 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0264 : Tree := (.split [o23x174, o23x132, o23x686, o23x140,
    o23x703, o23x102, o23x256, o23x51, o23x183] q23x0f5_part_0260 q23x0f5_part_0261
    q23x0f5_part_0262 q23x0f5_part_0263)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0265 : Tree := (.leaf [o23x174,o23x178,o23x51,o23x237])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0266 : Tree := (.leaf
    [o23x178,o23x45,o23x51,o23x237,o23x728])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0267 : Tree := (.leaf [o23x102,o23x45])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0268 : Tree := (.leaf [o23x237])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0269 : Tree := (.split
    [o23x84,o23x686,o23x140,o23x703,o23x256,o23x183] q23x0f5_part_0265 q23x0f5_part_0266
    q23x0f5_part_0267 q23x0f5_part_0268)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0270 : Tree := (.leaf [o23x495])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0271 : Tree := (.leaf [o23x686,o23x703,o23x725])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0272 : Tree := (.leaf [o23x495])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0273 : Tree := (.leaf [o23x703,o23x256,o23x725])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0274 : Tree := (.split
    [o23x174,o23x395,o23x397,o23x102,o23x473,o23x946] q23x0f5_part_0270 q23x0f5_part_0271
    q23x0f5_part_0272 q23x0f5_part_0273)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0275 : Tree := (.leaf [o23x84])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0276 : Tree := (.leaf [o23x84])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0277 : Tree := (.leaf [o23x174,o23x397])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0278 : Tree := (.leaf [o23x487,o23x115])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0279 : Tree := (.split
    [o23x686,o23x395,o23x703,o23x102,o23x473,o23x256,o23x725] q23x0f5_part_0275 q23x0f5_part_0276
    q23x0f5_part_0277 q23x0f5_part_0278)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0280 : Tree := (.split [o23x215, o23x199, o23x32, o23x200,
    o23x127, o23x386, o23x233, o23x481, o23x919,
   o23x192, o23x707, o23x917, o23x234, o23x544, o23x266, o23x468, o23x177, o23x712, o23x626,
   o23x447, o23x628, o23x53, o23x116, o23x366, o23x518, o23x152, o23x373, o23x62, o23x493]
    q23x0f5_part_0264 q23x0f5_part_0269 q23x0f5_part_0274 q23x0f5_part_0279)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0281 : Tree := (.leaf [o23x296, o23x383, o23x113, o23x258])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0282 : Tree := (.leaf [o23x386,o23x258,o23x378])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0283 : Tree := (.leaf [o23x381,o23x296,o23x258])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0284 : Tree := (.leaf [o23x382,o23x386,o23x378])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0285 : Tree := (.split [o23x551, o23x172, o23x426, o23x427,
    o23x127, o23x428, o23x157,
   o23x445, o23x541, o23x338, o23x928, o23x556, o23x528, o23x944, o23x408, o23x484, o23x729]
    q23x0f5_part_0281 q23x0f5_part_0282 q23x0f5_part_0283 q23x0f5_part_0284)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0286 : Tree := (.leaf [o23x172, o23x157,
   o23x556])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0287 : Tree := (.leaf [o23x215,o23x149])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0288 : Tree := (.leaf [o23x172,o23x157,o23x556])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0289 : Tree := (.leaf [o23x215,o23x338,o23x394,o23x484])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0290 : Tree := (.split [o23x382, o23x426, o23x127, o23x173,
    o23x445, o23x336, o23x386, o23x234, o23x626,
   o23x472, o23x953, o23x207, o23x692, o23x729, o23x947, o23x378] q23x0f5_part_0286
    q23x0f5_part_0287 q23x0f5_part_0288 q23x0f5_part_0289)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0291 : Tree := (.leaf [o23x296, o23x157, o23x928])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0292 : Tree := (.leaf [o23x386,o23x234,o23x207])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0293 : Tree := (.leaf [o23x551,o23x296,o23x928])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0294 : Tree := (.leaf [o23x386,o23x234,o23x207])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0295 : Tree := (.split [o23x381, o23x382, o23x172, o23x426,
    o23x524, o23x388, o23x320, o23x556, o23x528,
   o23x367, o23x378] q23x0f5_part_0291 q23x0f5_part_0292 q23x0f5_part_0293 q23x0f5_part_0294)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0296 : Tree := (.leaf [o23x556, o23x729])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0297 : Tree := (.leaf [o23x407,o23x729,o23x229])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0298 : Tree := (.leaf [o23x381,o23x556,o23x528,o23x407])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0299 : Tree := (.leaf [o23x407,o23x729,o23x229])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0300 : Tree := (.split [o23x382, o23x426, o23x173, o23x445,
    o23x336, o23x338, o23x386, o23x388, o23x320,
   o23x346, o23x394, o23x234, o23x402, o23x472, o23x207, o23x367, o23x506, o23x378]
    q23x0f5_part_0296 q23x0f5_part_0297 q23x0f5_part_0298 q23x0f5_part_0299)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0301 : Tree := (.split [o23x495, o23x464, o23x269, o23x335,
    o23x174, o23x429, o23x385, o23x337, o23x948,
   o23x582, o23x453, o23x438, o23x345, o23x894, o23x319, o23x929, o23x395, o23x397, o23x543,
   o23x544, o23x468, o23x102, o23x469, o23x563, o23x938, o23x501, o23x357, o23x952, o23x503,
   o23x723, o23x946, o23x365, o23x504, o23x366, o23x368, o23x695, o23x545, o23x376, o23x669,
   o23x509, o23x443] q23x0f5_part_0285 q23x0f5_part_0290 q23x0f5_part_0295 q23x0f5_part_0300)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0302 : Tree := (.leaf [o23x464, o23x948, o23x453, o23x318])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0303 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0304 : Tree := (.leaf
    [o23x464,o23x338,o23x948,o23x341,o23x453,o23x318,o23x394])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0305 : Tree := (.leaf [o23x948,o23x318,o23x447,o23x367])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0306 : Tree := (.split [o23x215, o23x495, o23x149,
   o23x243, o23x929, o23x723] q23x0f5_part_0302 q23x0f5_part_0303 q23x0f5_part_0304
    q23x0f5_part_0305)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0307 : Tree := (.leaf [o23x199, o23x127, o23x233,
   o23x487, o23x102, o23x946])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0308 : Tree := (.leaf
    [o23x199,o23x127,o23x233,o23x487,o23x102,o23x115,o23x724])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0309 : Tree := (.leaf
    [o23x430,o23x929,o23x177,o23x487,o23x102,o23x946,o23x478])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0310 : Tree := (.leaf [o23x199,o23x430,o23x233,o23x487])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0311 : Tree := (.split [o23x215, o23x32, o23x488, o23x149,
    o23x243, o23x489, o23x544, o23x703, o23x447,
   o23x723, o23x725, o23x116, o23x123, o23x493, o23x76] q23x0f5_part_0307 q23x0f5_part_0308
    q23x0f5_part_0309 q23x0f5_part_0310)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0312 : Tree := (.leaf [o23x464, o23x453])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0313 : Tree := (.leaf [o23x149,o23x389])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0314 : Tree := (.leaf [o23x464,o23x453,o23x484])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0315 : Tree := (.leaf [o23x149,o23x453,o23x389])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0316 : Tree := (.split [o23x215, o23x495, o23x338, o23x948,
    o23x341, o23x243, o23x318, o23x929, o23x394,
   o23x723] q23x0f5_part_0312 q23x0f5_part_0313 q23x0f5_part_0314 q23x0f5_part_0315)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0317 : Tree := (.leaf [o23x338, o23x489,
   o23x929, o23x723, o23x954, o23x76])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0318 : Tree := (.leaf [o23x381,o23x703,o23x447,o23x723])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0319 : Tree := (.leaf
    [o23x338,o23x341,o23x929,o23x346,o23x723])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0320 : Tree := (.leaf [o23x381,o23x338,o23x447])
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0321 : Tree := (.split [o23x215, o23x32, o23x430, o23x488,
    o23x149, o23x389, o23x243, o23x342, o23x318,
   o23x544, o23x487, o23x725, o23x123, o23x493, o23x478, o23x719] q23x0f5_part_0317
    q23x0f5_part_0318 q23x0f5_part_0319 q23x0f5_part_0320)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0322 : Tree := (.split [o23x200, o23x382, o23x426, o23x335,
    o23x427, o23x173, o23x174, o23x445, o23x385,
   o23x337, o23x386, o23x431, o23x432, o23x38, o23x481, o23x919, o23x434, o23x437, o23x438,
   o23x345, o23x319, o23x395, o23x397, o23x234, o23x398, o23x468, o23x626, o23x469, o23x714,
   o23x472, o23x354, o23x207, o23x357, o23x692, o23x473, o23x407, o23x503, o23x729, o23x475,
   o23x366, o23x327, o23x664, o23x56, o23x152, o23x374, o23x415, o23x416, o23x635, o23x376,
   o23x146, o23x492, o23x378, o23x229, o23x443, o23x480] q23x0f5_part_0306 q23x0f5_part_0311
    q23x0f5_part_0316 q23x0f5_part_0321)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0323 : Tree := (.split [o23x467, o23x128, o23x129, o23x384,
    o23x273, o23x514, o23x499, o23x710, o23x482,
   o23x687, o23x436, o23x446, o23x618, o23x344, o23x193, o23x175, o23x548, o23x290, o23x941,
   o23x351, o23x743, o23x470, o23x276, o23x181, o23x604, o23x906, o23x361, o23x153, o23x517,
   o23x370, o23x533, o23x449, o23x476, o23x120, o23x534, o23x900, o23x186, o23x491, o23x942,
   o23x479, o23x943, o23x424, o23x616] q23x0f5_part_0259 q23x0f5_part_0280 q23x0f5_part_0301
    q23x0f5_part_0322)
/-- Generated certificate helper. -/
noncomputable def q23x0f5_part_0324 : Tree := (.split [] q23x0f5_part_0080 q23x0f5_part_0161
    q23x0f5_part_0242 q23x0f5_part_0323)

/-- Generated certificate tree. -/
noncomputable def q23x0f5 : Tree := q23x0f5_part_0324
theorem okq23x0f5 : (covered 23 dirs23 (0, 1, 3) (0, 0, -1) (1, 1, 0) q23x0f5 |||
  (sunMask% [
      "2z159/4z47/84022008z10/2z10/804z15/200004z17/4z43/1z27/2z126/88000020702z41/20",
      "2z25/200008000000001z48/4z134/4z26/2z88/8z45/2000500020002z105/2000bz18/2cz35/",
      "184z75/20109z17/424z12/101z12/12000000080800a080008z47/8000400008z13/100048z13",
      "/4z36/8z85/480000000003000400008002z178/9z56/8z75/100009200048000000009z41/8z1",
      "00/1040024z207/2z66/2z33/860200181z21/1040008z19/583400000712z70/86003818006z1",
      "9/1001c001cz18/80400000012002001z30/2008z30/808400001z60/8600701801cz19/100300",
      "038z17/402000000600002802z32/1z36/8z65/8z66/3208b08z10/400418004z10/21az27/2z1",
      "40/c400013800008z13/60001z43/13084008z13/6210010805200000090000002z29/100a18z1",
      "1/504z28/200040002z484/414801340008a0004000000000400008001000040020001z33/1011",
      "04z11/8c2z25/800000000cz19/4z11/1z11/80000000008z98/1001z14/9z34/4z16/801az17/",
      "68z28/142z88/1001200000400900048z29/4z34/108000a2z15/100002000002z175/48z29/40",
      "000c00080000200001z123/402080000000041z14/9z120/8112z16/448z11/110000000090000",
      "0004z85/cz17/1072z23/1002z40/1z22/2z25/8z140/2z19/4z34/4024z11/100080000000800",
      "012z22/40002z93/10010000000008z76/4z116/1z203/1z99/2z24/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
