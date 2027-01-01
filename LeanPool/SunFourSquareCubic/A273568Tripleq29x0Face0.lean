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


/-- Subdivision tree `q29x0f0` for the tripleq29x0face0 case. -/
noncomputable def q29x0f0_part_0000 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0001 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0002 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0003 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0004 : Tree := (.split [o29x0, o29x1, o29x2, o29x3, o29x4,
    o29x5, o29x6, o29x7, o29x8, o29x9,
    o29x10, o29x11, o29x12, o29x13, o29x14, o29x15, o29x16, o29x17, o29x18, o29x19, o29x20,
    o29x21, o29x22, o29x23, o29x24, o29x25, o29x26, o29x27, o29x28, o29x29, o29x30, o29x31,
    o29x32, o29x33, o29x34, o29x35, o29x36, o29x37, o29x38] q29x0f0_part_0000 q29x0f0_part_0001
    q29x0f0_part_0002 q29x0f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0005 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0006 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0007 : Tree := (.leaf
    [o29x171,o29x172,o29x173,o29x174,o29x175,o29x176,o29x177,o29x178])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0008 : Tree := (.leaf [o29x179, o29x180, o29x173, o29x181,
    o29x182, o29x12, o29x174, o29x19, o29x183, o29x175,
   o29x176, o29x184, o29x185])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0009 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0010 : Tree := (.split [o29x148, o29x149, o29x150, o29x151,
    o29x152, o29x153, o29x154, o29x155, o29x156,
   o29x157, o29x158, o29x159, o29x160, o29x161, o29x162, o29x163, o29x164, o29x165, o29x166,
   o29x167, o29x168, o29x169, o29x170] q29x0f0_part_0006 q29x0f0_part_0007 q29x0f0_part_0008
    q29x0f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0011 : Tree := (.leaf [o29x171, o29x3, o29x6, o29x194,
    o29x195])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0012 : Tree := (.leaf
    [o29x180,o29x196,o29x156,o29x194,o29x161,o29x169,o29x175,o29x197,o29x176])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0013 : Tree := (.leaf
    [o29x198,o29x3,o29x199,o29x180,o29x194,o29x161,o29x195,o29x197,o29x176])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0014 : Tree := (.leaf
    [o29x171,o29x3,o29x156,o29x194,o29x168,o29x169])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0015 : Tree := (.split [o29x1, o29x179, o29x149, o29x150,
    o29x186, o29x152, o29x187, o29x188, o29x9, o29x189,
   o29x190, o29x181, o29x12, o29x157, o29x16, o29x191, o29x160, o29x192, o29x19, o29x166,
   o29x167, o29x193, o29x183, o29x184, o29x185] q29x0f0_part_0011 q29x0f0_part_0012
    q29x0f0_part_0013 q29x0f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0016 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0017 : Tree := (.split [o29x103, o29x104,
   o29x105, o29x106, o29x107, o29x108, o29x109, o29x4, o29x110, o29x111, o29x112, o29x113,
   o29x114, o29x115, o29x116, o29x117, o29x118, o29x119, o29x120, o29x121, o29x122, o29x123,
   o29x124, o29x125, o29x126, o29x127, o29x128, o29x129, o29x130, o29x131, o29x132, o29x133,
   o29x134, o29x135, o29x136, o29x137, o29x138, o29x139, o29x140, o29x141, o29x142, o29x143,
   o29x144, o29x145, o29x146, o29x147] q29x0f0_part_0005 q29x0f0_part_0010 q29x0f0_part_0015
    q29x0f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0018 : Tree := (.leaf [o29x103, o29x106, o29x172, o29x117,
    o29x233, o29x168, o29x234,
   o29x146, o29x147])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0019 : Tree := (.leaf [o29x235,o29x236])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0020 : Tree := (.leaf
    [o29x196,o29x182,o29x237,o29x238,o29x239,o29x240])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0021 : Tree := (.leaf
    [o29x236,o29x241,o29x242,o29x168,o29x243,o29x147])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0022 : Tree := (.split [o29x105,
   o29x153, o29x223, o29x115, o29x180, o29x224, o29x225, o29x226, o29x124, o29x160, o29x174,
   o29x162, o29x227, o29x228, o29x229, o29x130, o29x230, o29x231, o29x166, o29x170, o29x38,
   o29x232, o29x140] q29x0f0_part_0018 q29x0f0_part_0019 q29x0f0_part_0020 q29x0f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0023 : Tree := (.leaf [o29x166])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0024 : Tree := (.leaf [o29x245])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0025 : Tree := (.leaf [o29x166,o29x245])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0026 : Tree := (.leaf [o29x245])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0027 : Tree := (.split [o29x235, o29x105, o29x236, o29x244,
    o29x153, o29x223, o29x229, o29x231, o29x38,
   o29x232] q29x0f0_part_0023 q29x0f0_part_0024 q29x0f0_part_0025 q29x0f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0028 : Tree := (.leaf [o29x254, o29x235, o29x105, o29x153,
    o29x130, o29x38])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0029 : Tree := (.leaf [o29x254,o29x235,o29x153,o29x38])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0030 : Tree := (.leaf [o29x254,o29x235,o29x198])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0031 : Tree := (.leaf
    [o29x235,o29x105,o29x236,o29x153,o29x229,o29x38,o29x232])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0032 : Tree := (.split [o29x223, o29x115, o29x180, o29x196,
    o29x246, o29x182, o29x247, o29x124, o29x160,
   o29x174, o29x237, o29x248, o29x238, o29x249, o29x250, o29x251, o29x239, o29x252, o29x166,
   o29x170, o29x253] q29x0f0_part_0028 q29x0f0_part_0029 q29x0f0_part_0030 q29x0f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0033 : Tree := (.leaf [o29x255])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0034 : Tree := (.leaf [o29x256,o29x231])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0035 : Tree := (.leaf [o29x231])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0036 : Tree := (.leaf [o29x255])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0037 : Tree := (.split [o29x235, o29x105, o29x236, o29x153,
    o29x223, o29x124, o29x162, o29x229, o29x168,
   o29x38, o29x232] q29x0f0_part_0033 q29x0f0_part_0034 q29x0f0_part_0035 q29x0f0_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0038 : Tree := (.split [o29x104, o29x148, o29x200, o29x201,
    o29x149, o29x150, o29x108, o29x202, o29x4, o29x203,
   o29x110, o29x151, o29x152, o29x113, o29x204, o29x154, o29x9, o29x189, o29x173, o29x205,
   o29x118, o29x206, o29x155, o29x207, o29x120, o29x208, o29x123, o29x156, o29x209, o29x194,
   o29x159, o29x210, o29x126, o29x211, o29x212, o29x213, o29x214, o29x163, o29x164, o29x165,
   o29x131, o29x133, o29x167, o29x169, o29x175, o29x215, o29x136, o29x138, o29x176, o29x216,
   o29x217, o29x218, o29x219, o29x220, o29x221, o29x139, o29x178, o29x222] q29x0f0_part_0022
    q29x0f0_part_0027 q29x0f0_part_0032 q29x0f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0039 : Tree := (.leaf [o29x179, o29x115, o29x138])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0040 : Tree := (.leaf [o29x148,o29x268,o29x115,o29x138])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0041 : Tree := (.leaf [o29x269])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0042 : Tree := (.leaf [o29x148,o29x115,o29x138])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0043 : Tree := (.split [o29x254, o29x103, o29x198, o29x106,
    o29x116, o29x181, o29x117, o29x19,
   o29x195, o29x130, o29x266, o29x184, o29x267, o29x185] q29x0f0_part_0039 q29x0f0_part_0040
    q29x0f0_part_0041 q29x0f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0044 : Tree := (.leaf [o29x103, o29x115, o29x116, o29x117])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0045 : Tree := (.leaf [o29x268,o29x248,o29x138])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0046 : Tree := (.leaf [o29x268,o29x248,o29x271])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0047 : Tree := (.leaf [o29x115,o29x272,o29x38,o29x253])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0048 : Tree := (.split [o29x254, o29x148, o29x198, o29x200,
    o29x151, o29x205, o29x118, o29x247, o29x208,
   o29x237, o29x238, o29x227, o29x249, o29x211, o29x215, o29x270, o29x219, o29x178]
    q29x0f0_part_0044 q29x0f0_part_0045 q29x0f0_part_0046 q29x0f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0049 : Tree := (.leaf [o29x117, o29x130])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0050 : Tree := (.leaf [o29x200,o29x208,o29x271])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0051 : Tree := (.leaf [o29x200])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0052 : Tree := (.leaf [o29x200,o29x117])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0053 : Tree := (.split [o29x254, o29x103, o29x148, o29x198,
    o29x106, o29x268, o29x116, o29x238, o29x19,
   o29x184, o29x267, o29x185] q29x0f0_part_0049 q29x0f0_part_0050 q29x0f0_part_0051
    q29x0f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0054 : Tree := (.leaf [o29x198, o29x274, o29x181, o29x205,
    o29x192, o29x19, o29x195,
   o29x165, o29x184])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0055 : Tree := (.leaf [o29x254,o29x200,o29x208])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0056 : Tree := (.leaf [o29x254,o29x198,o29x184,o29x267])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0057 : Tree := (.leaf
    [o29x205,o29x226,o29x162,o29x214,o29x177])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0058 : Tree := (.split [o29x103, o29x148, o29x106, o29x151,
    o29x115, o29x117, o29x182, o29x125, o29x130,
   o29x132, o29x167, o29x240, o29x175, o29x272, o29x138, o29x38, o29x273, o29x140, o29x178,
   o29x146, o29x147] q29x0f0_part_0054 q29x0f0_part_0055 q29x0f0_part_0056 q29x0f0_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0059 : Tree := (.split [o29x104, o29x105, o29x107, o29x149,
    o29x150, o29x108, o29x202, o29x186, o29x110,
   o29x152, o29x113, o29x188, o29x180, o29x9, o29x189, o29x257, o29x196, o29x258, o29x155,
   o29x12, o29x120, o29x123, o29x156, o29x157, o29x259, o29x124, o29x191, o29x194, o29x160,
   o29x174, o29x126, o29x127, o29x161, o29x26, o29x213, o29x260, o29x261, o29x129, o29x163,
   o29x262, o29x230, o29x251, o29x131, o29x166, o29x133, o29x135, o29x169, o29x263, o29x197,
   o29x136, o29x170, o29x176, o29x218, o29x264, o29x265, o29x220, o29x221, o29x139, o29x222,
   o29x144] q29x0f0_part_0043 q29x0f0_part_0048 q29x0f0_part_0053 q29x0f0_part_0058)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0060 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0061 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0062 : Tree := (.leaf [o29x235,o29x123])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0063 : Tree := (.leaf [o29x236,o29x200,o29x123])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0064 : Tree := (.leaf
    [o29x236,o29x256,o29x299,o29x300,o29x301])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0065 : Tree := (.split [o29x291, o29x108, o29x223, o29x189,
    o29x173, o29x205, o29x155, o29x120, o29x292,
   o29x210, o29x293, o29x294, o29x175, o29x217, o29x295, o29x296, o29x297, o29x298]
    q29x0f0_part_0061 q29x0f0_part_0062 q29x0f0_part_0063 q29x0f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0066 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0067 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0068 : Tree := (.split [o29x255, o29x105, o29x107, o29x149,
    o29x4, o29x151, o29x115, o29x275, o29x172, o29x257,
   o29x118, o29x225, o29x276, o29x277, o29x119, o29x226, o29x278, o29x233, o29x279, o29x156,
   o29x158, o29x124, o29x209, o29x280, o29x194, o29x281, o29x161, o29x133, o29x167, o29x282,
   o29x168, o29x169, o29x283, o29x284, o29x136, o29x285, o29x286, o29x138, o29x287, o29x176,
   o29x38, o29x232, o29x234, o29x243, o29x219, o29x288, o29x253, o29x220, o29x289, o29x140,
   o29x222, o29x146, o29x290, o29x147] q29x0f0_part_0060 q29x0f0_part_0065 q29x0f0_part_0066
    q29x0f0_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0069 : Tree := (.split [o29x40, o29x41, o29x42, o29x43,
    o29x44, o29x45, o29x46, o29x47, o29x48, o29x49, o29x50,
   o29x51, o29x52, o29x53, o29x54, o29x55, o29x56, o29x57, o29x58, o29x59, o29x60, o29x61,
   o29x62, o29x63, o29x64, o29x65, o29x66, o29x67, o29x68, o29x69, o29x70, o29x71, o29x72,
   o29x73, o29x74, o29x75, o29x76, o29x77, o29x78, o29x79, o29x80, o29x81, o29x82, o29x83,
   o29x84, o29x85, o29x86, o29x87, o29x88, o29x89, o29x90, o29x91, o29x92, o29x93, o29x94,
   o29x95, o29x96, o29x97, o29x98, o29x99, o29x100, o29x101, o29x102] q29x0f0_part_0017
    q29x0f0_part_0038 q29x0f0_part_0059 q29x0f0_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0070 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0071 : Tree := (.leaf [o29x331, o29x179, o29x332])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0072 : Tree := (.leaf [o29x331,o29x127,o29x333])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0073 : Tree := (.leaf [o29x331,o29x332])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0074 : Tree := (.leaf [o29x179,o29x34])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0075 : Tree := (.split [o29x2, o29x269, o29x6, o29x327,
    o29x328, o29x329, o29x16, o29x330] q29x0f0_part_0071 q29x0f0_part_0072 q29x0f0_part_0073
    q29x0f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0076 : Tree := (.leaf [o29x331, o29x6, o29x328, o29x127,
    o29x337, o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0077 : Tree := (.leaf
    [o29x339,o29x331,o29x200,o29x149,o29x127])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0078 : Tree := (.leaf
    [o29x339,o29x331,o29x6,o29x340,o29x328,o29x337,o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0079 : Tree := (.leaf [o29x149,o29x4,o29x6,o29x127,o29x260])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0080 : Tree := (.split [o29x201, o29x269, o29x191, o29x333,
    o29x334, o29x335, o29x336, o29x222] q29x0f0_part_0076 q29x0f0_part_0077 q29x0f0_part_0078
    q29x0f0_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0081 : Tree := (.leaf [o29x34])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0082 : Tree := (.leaf [o29x339,o29x340])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0083 : Tree := (.leaf [o29x339,o29x340])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0084 : Tree := (.leaf [o29x2])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0085 : Tree := (.split [o29x331, o29x269, o29x6, o29x328,
    o29x16, o29x333, o29x341, o29x342, o29x337, o29x338] q29x0f0_part_0081 q29x0f0_part_0082
    q29x0f0_part_0083 q29x0f0_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0086 : Tree := (.leaf [o29x2, o29x328, o29x330])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0087 : Tree := (.leaf [o29x149,o29x117])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0088 : Tree := (.leaf [o29x2,o29x328,o29x330])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0089 : Tree := (.leaf [o29x115,o29x117,o29x338])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0090 : Tree := (.split [o29x107, o29x269, o29x4, o29x6,
    o29x16, o29x127, o29x260, o29x336, o29x96] q29x0f0_part_0086 q29x0f0_part_0087 q29x0f0_part_0088
    q29x0f0_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0091 : Tree := (.split [o29x254, o29x103, o29x198, o29x41,
    o29x319, o29x320, o29x150, o29x42, o29x108, o29x199,
   o29x188, o29x50, o29x258, o29x120, o29x321, o29x53, o29x322, o29x323, o29x124, o29x56,
   o29x160, o29x324, o29x325, o29x326, o29x129, o29x195, o29x197, o29x136, o29x91, o29x139,
   o29x98, o29x267] q29x0f0_part_0075 q29x0f0_part_0080 q29x0f0_part_0085 q29x0f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0092 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0093 : Tree := (.leaf [o29x103,o29x352,o29x353])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0094 : Tree := (.leaf [o29x340])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0095 : Tree := (.leaf [o29x354,o29x340,o29x355])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0096 : Tree := (.leaf [o29x103])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0097 : Tree := (.split [o29x339,o29x150,o29x322,o29x351]
    q29x0f0_part_0093 q29x0f0_part_0094 q29x0f0_part_0095 q29x0f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0098 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0099 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0100 : Tree := (.leaf [o29x179])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0101 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0102 : Tree := (.leaf [o29x179])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0103 : Tree := (.split [o29x103,o29x2,o29x53,o29x122]
    q29x0f0_part_0099 q29x0f0_part_0100 q29x0f0_part_0101 q29x0f0_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0104 : Tree := (.split [o29x254, o29x198, o29x331, o29x319,
    o29x320, o29x42, o29x269, o29x108, o29x199,
   o29x343, o29x6, o29x188, o29x328, o29x344, o29x345, o29x120, o29x321, o29x323, o29x16,
   o29x160, o29x237, o29x325, o29x326, o29x333, o29x341, o29x346, o29x347, o29x348, o29x129,
   o29x349, o29x34, o29x139, o29x337, o29x338, o29x267, o29x350] q29x0f0_part_0092 q29x0f0_part_0097
    q29x0f0_part_0098 q29x0f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0105 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0107 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0108 : Tree := (.leaf [o29x366])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0109 : Tree := (.split [o29x0, o29x171, o29x360,
   o29x361, o29x13, o29x362, o29x363, o29x364, o29x37, o29x365] q29x0f0_part_0105 q29x0f0_part_0106
    q29x0f0_part_0107 q29x0f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0110 : Tree := (.leaf [o29x0, o29x171, o29x360])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0111 : Tree := (.leaf [o29x254,o29x107])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0112 : Tree := (.leaf [o29x254,o29x107,o29x328,o29x330])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0113 : Tree := (.leaf [o29x171,o29x107,o29x360,o29x368])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0114 : Tree := (.split [o29x42, o29x108, o29x111, o29x274,
    o29x48, o29x190, o29x367, o29x127, o29x69, o29x136,
   o29x88] q29x0f0_part_0110 q29x0f0_part_0111 q29x0f0_part_0112 q29x0f0_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0115 : Tree := (.leaf [o29x0,o29x332])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0116 : Tree := (.leaf [o29x136])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0117 : Tree := (.leaf [o29x0,o29x332])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0118 : Tree := (.leaf [o29x0])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0119 : Tree := (.split
    [o29x254,o29x198,o29x319,o29x42,o29x360,o29x327,o29x34] q29x0f0_part_0115 q29x0f0_part_0116
    q29x0f0_part_0117 q29x0f0_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0120 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0121 : Tree := (.leaf [o29x369])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0122 : Tree := (.leaf [o29x69])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0123 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0124 : Tree := (.split [o29x0, o29x171, o29x360, o29x111,
    o29x114, o29x48, o29x13, o29x362, o29x364, o29x368] q29x0f0_part_0120 q29x0f0_part_0121
    q29x0f0_part_0122 q29x0f0_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0125 : Tree := (.split [o29x103, o29x2, o29x356, o29x179,
    o29x41, o29x3, o29x4, o29x6, o29x187, o29x188, o29x7,
   o29x357, o29x49, o29x189, o29x358, o29x120, o29x53, o29x122, o29x16, o29x124, o29x359,
   o29x326, o29x67, o29x36, o29x91, o29x139, o29x146, o29x147] q29x0f0_part_0109 q29x0f0_part_0114
    q29x0f0_part_0119 q29x0f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0126 : Tree := (.split [o29x1, o29x302, o29x109, o29x203,
    o29x110, o29x303, o29x5, o29x112, o29x113, o29x9,
   o29x116, o29x181, o29x304, o29x119, o29x12, o29x54, o29x157, o29x305, o29x125, o29x59,
   o29x192, o29x19, o29x21, o29x25, o29x26, o29x306, o29x28, o29x30, o29x266, o29x307, o29x131,
   o29x308, o29x309, o29x310, o29x183, o29x311, o29x312, o29x84, o29x263, o29x313, o29x314,
   o29x90, o29x315, o29x316, o29x142, o29x317, o29x184, o29x144, o29x145, o29x318, o29x185,
   o29x102] q29x0f0_part_0070 q29x0f0_part_0091 q29x0f0_part_0104 q29x0f0_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0127 : Tree := (.leaf [o29x39])
/-- Generated certificate helper. -/
noncomputable def q29x0f0_part_0128 : Tree := (.split [] q29x0f0_part_0004 q29x0f0_part_0069
    q29x0f0_part_0126 q29x0f0_part_0127)

/-- Generated certificate tree. -/
noncomputable def q29x0f0 : Tree := q29x0f0_part_0128
theorem okq29x0f0 : (covered 29 dirs29 (0, 1, 3) (1, 0, 0) (0, 1, 1) q29x0f0 |||
  (sunMask% [
      "4104z36/8z29/1z185/40000000004z943/408z273/2z214/4z230/1z66/408z51/8z14/cz66/1",
      "z163/2001z57/2z181/4z97/81z63/2z82/1z120/1z225/4z387/1z406/1z136/8z104/42z24/2",
      "z71/24z54/1z42/2z20/1z81/1020004z20/8z84/8008z61/8000004z1196/4400002z30/512z6",
      "9/810000480000002z77/4z83/4z131/1z17/4z163/181z50/204008z48/4z761/8z134/224000",
      "00004z14/2z83/6680000000c000900000000014z83/801z44/2228z11/45z23/5428000000020",
      "5000000010az25/1z80/224000000048z13/2z606/10008z28/40004z107/4z72/801z29/9z30/",
      "80000800004z10/2008z56/1z182/68z42/5z52/28z46/8z10/20200001z82/101040000000008",
      "2z18/2z87/11z10/440000001z87/22z11/8z12/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
