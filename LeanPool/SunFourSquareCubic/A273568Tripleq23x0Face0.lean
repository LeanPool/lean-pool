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


/-- Subdivision tree `q23x0f0` for the tripleq23x0face0 case. -/
noncomputable def q23x0f0_part_0000 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0001 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0002 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0003 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0004 : Tree := (.split [o23x0, o23x1, o23x2, o23x3, o23x4,
    o23x5, o23x6, o23x7, o23x8, o23x9,
    o23x10, o23x11, o23x12, o23x13, o23x14, o23x15, o23x16, o23x17, o23x18, o23x19, o23x20,
    o23x21, o23x22, o23x23, o23x24, o23x25, o23x26, o23x27, o23x28, o23x29, o23x30]
    q23x0f0_part_0000 q23x0f0_part_0001 q23x0f0_part_0002 q23x0f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0005 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0006 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0007 : Tree := (.leaf
    [o23x148,o23x149,o23x150,o23x151,o23x152])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0008 : Tree := (.leaf
    [o23x4,o23x149,o23x150,o23x151,o23x153,o23x154])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0009 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0010 : Tree := (.split [o23x126, o23x127, o23x128, o23x129,
    o23x130, o23x131, o23x132, o23x133, o23x134,
   o23x135, o23x136, o23x137, o23x138, o23x139, o23x140, o23x141, o23x142, o23x143, o23x144,
   o23x145, o23x146, o23x147] q23x0f0_part_0006 q23x0f0_part_0007 q23x0f0_part_0008
    q23x0f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0011 : Tree := (.leaf [o23x148, o23x166, o23x139])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0012 : Tree := (.leaf
    [o23x140,o23x141,o23x142,o23x153,o23x167,o23x145])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0013 : Tree := (.leaf [o23x168,o23x169,o23x170,o23x171])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0014 : Tree := (.leaf
    [o23x148,o23x139,o23x140,o23x141,o23x142,o23x145])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0015 : Tree := (.split [o23x1, o23x155, o23x4, o23x156,
    o23x128, o23x129, o23x130, o23x157, o23x131, o23x132,
   o23x133, o23x135, o23x136, o23x158, o23x138, o23x159, o23x151, o23x160, o23x161, o23x144,
   o23x162, o23x163, o23x154, o23x164, o23x165] q23x0f0_part_0011 q23x0f0_part_0012
    q23x0f0_part_0013 q23x0f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0016 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0017 : Tree := (.split [o23x78, o23x79, o23x80, o23x81,
    o23x82,
   o23x83, o23x84, o23x85, o23x86, o23x87, o23x88, o23x89, o23x90, o23x91, o23x92, o23x93,
   o23x94, o23x95, o23x96, o23x97, o23x98, o23x99, o23x100, o23x101, o23x102, o23x103, o23x104,
   o23x105, o23x106, o23x107, o23x108, o23x109, o23x110, o23x111, o23x112, o23x113, o23x114,
   o23x115, o23x116, o23x117, o23x118, o23x119, o23x120, o23x121, o23x122, o23x123, o23x124,
   o23x125] q23x0f0_part_0005 q23x0f0_part_0010 q23x0f0_part_0015 q23x0f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0018 : Tree := (.leaf [o23x78, o23x81, o23x135, o23x198,
    o23x151, o23x121, o23x152])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0019 : Tree := (.leaf
    [o23x199,o23x200,o23x201,o23x202,o23x198,o23x151,o23x152])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0020 : Tree := (.leaf [o23x135,o23x11,o23x151,o23x203])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0021 : Tree := (.leaf
    [o23x200,o23x201,o23x89,o23x202,o23x198,o23x113,o23x152])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0022 : Tree := (.split [o23x80, o23x133, o23x85, o23x92,
    o23x191, o23x192,
   o23x193, o23x103, o23x194, o23x195, o23x111, o23x21, o23x196, o23x119, o23x197, o23x147]
    q23x0f0_part_0018 q23x0f0_part_0019 q23x0f0_part_0020 q23x0f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0023 : Tree := (.leaf [o23x85, o23x92, o23x119, o23x152])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0024 : Tree := (.leaf [o23x207,o23x208,o23x209])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0025 : Tree := (.leaf [o23x85,o23x92])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0026 : Tree := (.leaf [o23x207,o23x208,o23x119])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0027 : Tree := (.split [o23x199, o23x80, o23x200, o23x204,
    o23x201, o23x192, o23x193, o23x198, o23x205,
   o23x206, o23x195] q23x0f0_part_0023 q23x0f0_part_0024 q23x0f0_part_0025 q23x0f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0028 : Tree := (.leaf [o23x211, o23x199, o23x80])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0029 : Tree := (.leaf [o23x211,o23x199,o23x205,o23x212])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0030 : Tree := (.leaf
    [o23x211,o23x199,o23x168,o23x130,o23x157,o23x212])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0031 : Tree := (.leaf
    [o23x199,o23x80,o23x200,o23x201,o23x198])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0032 : Tree := (.split [o23x133, o23x85, o23x135, o23x92,
    o23x11, o23x192, o23x193, o23x210, o23x151, o23x111,
   o23x21, o23x196, o23x197] q23x0f0_part_0028 q23x0f0_part_0029 q23x0f0_part_0030
    q23x0f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0033 : Tree := (.leaf [o23x215])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0036 : Tree := (.leaf [o23x215,o23x216])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0037 : Tree := (.split [o23x199, o23x80, o23x200, o23x213,
    o23x7, o23x85, o23x202, o23x192, o23x193, o23x214,
   o23x198, o23x152] q23x0f0_part_0033 q23x0f0_part_0034 q23x0f0_part_0035 q23x0f0_part_0036)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0038 : Tree := (.split [o23x79, o23x126, o23x172, o23x127,
    o23x173, o23x128, o23x129, o23x174, o23x82, o23x131,
   o23x132, o23x134, o23x84, o23x149, o23x87, o23x88, o23x90, o23x91, o23x136, o23x137, o23x150,
   o23x93, o23x138, o23x140, o23x141, o23x96, o23x98, o23x175, o23x176, o23x177, o23x100,
   o23x142, o23x178, o23x179, o23x180, o23x181, o23x143, o23x110, o23x182, o23x114, o23x183,
   o23x153, o23x117, o23x118, o23x145, o23x184, o23x185, o23x122, o23x186, o23x123, o23x187,
   o23x188, o23x189, o23x190] q23x0f0_part_0022 q23x0f0_part_0027 q23x0f0_part_0032
    q23x0f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0039 : Tree := (.leaf [o23x176])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0040 : Tree := (.leaf [o23x126])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0041 : Tree := (.leaf [o23x176])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0042 : Tree := (.leaf [o23x126])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0043 : Tree := (.split [o23x211, o23x78, o23x168,
   o23x81, o23x169, o23x4, o23x98, o23x99, o23x120, o23x230, o23x231] q23x0f0_part_0039
    q23x0f0_part_0040 q23x0f0_part_0041 q23x0f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0044 : Tree := (.leaf [o23x78, o23x81, o23x169])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0045 : Tree := (.leaf [o23x169])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0046 : Tree := (.leaf [o23x169])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0047 : Tree := (.leaf [o23x134,o23x103,o23x181,o23x187])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0048 : Tree := (.split [o23x211, o23x126, o23x168, o23x172,
    o23x157, o23x84, o23x149, o23x141, o23x120] q23x0f0_part_0044 q23x0f0_part_0045
    q23x0f0_part_0046 q23x0f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0049 : Tree := (.leaf [o23x164])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0050 : Tree := (.leaf [o23x164])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0051 : Tree := (.leaf [o23x164])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0052 : Tree := (.leaf [o23x120])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0053 : Tree := (.split
    [o23x211,o23x78,o23x126,o23x168,o23x81,o23x169] q23x0f0_part_0049 q23x0f0_part_0050
    q23x0f0_part_0051 q23x0f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0054 : Tree := (.leaf [o23x168, o23x4, o23x157,
   o23x119, o23x147])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0055 : Tree := (.leaf [o23x211,o23x157])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0056 : Tree := (.leaf [o23x211,o23x168,o23x169])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0057 : Tree := (.leaf [o23x119,o23x147])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0058 : Tree := (.split [o23x78, o23x126, o23x81, o23x134,
    o23x84, o23x149, o23x232, o23x193, o23x141, o23x98,
   o23x176, o23x99, o23x180, o23x113, o23x153, o23x145, o23x146] q23x0f0_part_0054 q23x0f0_part_0055
    q23x0f0_part_0056 q23x0f0_part_0057)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0059 : Tree := (.split [o23x79, o23x80, o23x173, o23x128,
    o23x129, o23x130, o23x174, o23x131, o23x217, o23x132,
   o23x133, o23x85, o23x135, o23x87, o23x88, o23x91, o23x11, o23x191, o23x12, o23x136, o23x138,
   o23x140, o23x96, o23x177, o23x100, o23x178, o23x210, o23x104, o23x218, o23x179, o23x151,
   o23x219, o23x220, o23x221, o23x222, o23x223, o23x143, o23x110, o23x182, o23x111, o23x21,
   o23x114, o23x203, o23x117, o23x196, o23x118, o23x224, o23x225, o23x186, o23x123, o23x226,
   o23x227, o23x165, o23x190, o23x228, o23x125, o23x229] q23x0f0_part_0043 q23x0f0_part_0048
    q23x0f0_part_0053 q23x0f0_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0060 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0061 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0062 : Tree := (.leaf [o23x199])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0063 : Tree := (.leaf [o23x200,o23x96,o23x189])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0064 : Tree := (.leaf [o23x200,o23x96,o23x244])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0065 : Tree := (.split [o23x241, o23x242, o23x129, o23x213,
    o23x149, o23x87, o23x243, o23x150, o23x138,
   o23x178, o23x118] q23x0f0_part_0061 q23x0f0_part_0062 q23x0f0_part_0063 q23x0f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0066 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0067 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0068 : Tree := (.split [o23x215, o23x80, o23x127, o23x128,
    o23x7, o23x131, o23x132, o23x134, o23x84, o23x85,
   o23x233, o23x86, o23x89, o23x90, o23x191, o23x136, o23x137, o23x93, o23x192, o23x139, o23x94,
   o23x140, o23x141, o23x234, o23x97, o23x98, o23x177, o23x100, o23x214, o23x198, o23x235,
   o23x236, o23x114, o23x144, o23x237, o23x167, o23x117, o23x185, o23x197, o23x122, o23x152,
   o23x238, o23x188, o23x124, o23x239, o23x147, o23x240] q23x0f0_part_0060 q23x0f0_part_0065
    q23x0f0_part_0066 q23x0f0_part_0067)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0069 : Tree := (.split [o23x32, o23x33, o23x34, o23x5,
    o23x35, o23x9, o23x36, o23x37, o23x38, o23x39, o23x40,
   o23x41, o23x10, o23x42, o23x43, o23x44, o23x45, o23x46, o23x47, o23x48, o23x49, o23x50,
   o23x51, o23x52, o23x53, o23x54, o23x55, o23x56, o23x57, o23x58, o23x59, o23x60, o23x61,
   o23x62, o23x63, o23x64, o23x65, o23x66, o23x67, o23x68, o23x69, o23x70, o23x71, o23x72,
   o23x73, o23x74, o23x75, o23x76, o23x77] q23x0f0_part_0017 q23x0f0_part_0038 q23x0f0_part_0059
    q23x0f0_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0070 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0071 : Tree := (.leaf [o23x271, o23x155])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0072 : Tree := (.leaf [o23x271,o23x70,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0073 : Tree := (.leaf [o23x271,o23x273,o23x274,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0074 : Tree := (.leaf [o23x155,o23x13])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0075 : Tree := (.split [o23x2, o23x269,
   o23x270, o23x158, o23x101] q23x0f0_part_0071 q23x0f0_part_0072 q23x0f0_part_0073
    q23x0f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0076 : Tree := (.leaf [o23x271, o23x99])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0077 : Tree := (.leaf [o23x271,o23x172])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0078 : Tree := (.leaf [o23x271,o23x276])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0079 : Tree := (.leaf [o23x99])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0080 : Tree := (.split [o23x174, o23x193, o23x140, o23x176,
    o23x275, o23x221, o23x143, o23x58, o23x62, o23x272] q23x0f0_part_0076 q23x0f0_part_0077
    q23x0f0_part_0078 q23x0f0_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0081 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0082 : Tree := (.leaf [o23x278])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0083 : Tree := (.leaf [o23x278])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0084 : Tree := (.leaf [o23x2])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0085 : Tree := (.split
    [o23x271,o23x269,o23x273,o23x140,o23x277,o23x274,o23x276,o23x272] q23x0f0_part_0081
    q23x0f0_part_0082 q23x0f0_part_0083 q23x0f0_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0086 : Tree := (.leaf [o23x2])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0087 : Tree := (.leaf [o23x176,o23x177,o23x143])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0088 : Tree := (.leaf [o23x2,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0089 : Tree := (.leaf [o23x155,o23x143])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0090 : Tree := (.split
    [o23x273,o23x13,o23x99,o23x100,o23x101,o23x62,o23x70] q23x0f0_part_0086 q23x0f0_part_0087
    q23x0f0_part_0088 q23x0f0_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0091 : Tree := (.split [o23x211, o23x78, o23x168, o23x33,
    o23x169, o23x129, o23x34, o23x5, o23x170, o23x263,
   o23x37, o23x264, o23x136, o23x43, o23x265, o23x266, o23x267, o23x222, o23x110, o23x182,
   o23x224, o23x225, o23x61, o23x226, o23x268, o23x230, o23x125, o23x75] q23x0f0_part_0075
    q23x0f0_part_0080 q23x0f0_part_0085 q23x0f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0092 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0093 : Tree := (.leaf [o23x78,o23x127,o23x292,o23x268])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0094 : Tree := (.leaf [o23x33])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0095 : Tree := (.leaf [o23x127,o23x293,o23x294])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0096 : Tree := (.leaf [o23x33])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0097 : Tree := (.split
    [o23x278,o23x290,o23x110,o23x291,o23x272] q23x0f0_part_0093 q23x0f0_part_0094 q23x0f0_part_0095
    q23x0f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0098 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0099 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0100 : Tree := (.leaf [o23x33,o23x272])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0101 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0102 : Tree := (.leaf [o23x155,o23x295])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0103 : Tree := (.split [o23x78,o23x2,o23x5,o23x268]
    q23x0f0_part_0099 q23x0f0_part_0100 q23x0f0_part_0101 q23x0f0_part_0102)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0104 : Tree := (.split [o23x211, o23x168, o23x271, o23x269,
    o23x169, o23x270, o23x34, o23x170, o23x279,
   o23x263, o23x280, o23x264, o23x11, o23x281, o23x282, o23x158, o23x43, o23x283, o23x140,
   o23x277, o23x265, o23x101, o23x274, o23x284, o23x285, o23x225, o23x286, o23x171, o23x287,
   o23x125, o23x288, o23x289] q23x0f0_part_0092 q23x0f0_part_0097 q23x0f0_part_0098
    q23x0f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0105 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0106 : Tree := (.leaf [o23x301,o23x108,o23x110,o23x225])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0107 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0108 : Tree := (.leaf [o23x6])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0109 : Tree := (.split [o23x0, o23x148, o23x166, o23x14,
   o23x300] q23x0f0_part_0105 q23x0f0_part_0106 q23x0f0_part_0107 q23x0f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0110 : Tree := (.leaf [o23x0, o23x148, o23x302])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0111 : Tree := (.leaf [o23x211,o23x168])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0112 : Tree := (.leaf [o23x211,o23x168])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0113 : Tree := (.leaf [o23x148,o23x302])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0114 : Tree := (.split [o23x33, o23x169, o23x156, o23x138,
    o23x301, o23x110, o23x50, o23x224, o23x225] q23x0f0_part_0110 q23x0f0_part_0111
    q23x0f0_part_0112 q23x0f0_part_0113)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0115 : Tree := (.leaf [o23x0])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0117 : Tree := (.leaf [o23x0])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0118 : Tree := (.leaf [o23x0])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0119 : Tree := (.split
    [o23x211,o23x168,o23x169,o23x295,o23x110,o23x224] q23x0f0_part_0115 q23x0f0_part_0116
    q23x0f0_part_0117 q23x0f0_part_0118)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0120 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0121 : Tree := (.leaf [o23x166,o23x93])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0122 : Tree := (.leaf [o23x166,o23x110,o23x225])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0123 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0124 : Tree := (.split
    [o23x0,o23x148,o23x17,o23x100,o23x301,o23x108] q23x0f0_part_0120 q23x0f0_part_0121
    q23x0f0_part_0122 q23x0f0_part_0123)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0125 : Tree := (.split [o23x78, o23x2, o23x296, o23x155,
    o23x34, o23x5, o23x279, o23x7, o23x297, o23x84,
   o23x36, o23x37, o23x13, o23x158, o23x43, o23x95, o23x99, o23x101, o23x151, o23x298, o23x48,
   o23x51, o23x299, o23x123, o23x124, o23x268, o23x75] q23x0f0_part_0109 q23x0f0_part_0114
    q23x0f0_part_0119 q23x0f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0126 : Tree := (.split [o23x1, o23x245, o23x4, o23x130,
    o23x157, o23x246, o23x83, o23x85, o23x86, o23x135,
   o23x87, o23x88, o23x41, o23x247, o23x248, o23x12, o23x96, o23x102, o23x18, o23x249, o23x250,
   o23x251, o23x107, o23x20, o23x109, o23x252, o23x253, o23x254, o23x255, o23x113, o23x256,
   o23x144, o23x183, o23x203, o23x117, o23x118, o23x257, o23x57, o23x121, o23x59, o23x63, o23x65,
   o23x164, o23x228, o23x258, o23x259, o23x231, o23x260, o23x261, o23x262] q23x0f0_part_0070
    q23x0f0_part_0091 q23x0f0_part_0104 q23x0f0_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0127 : Tree := (.leaf [o23x31])
/-- Generated certificate helper. -/
noncomputable def q23x0f0_part_0128 : Tree := (.split [] q23x0f0_part_0004 q23x0f0_part_0069
    q23x0f0_part_0126 q23x0f0_part_0127)

/-- Generated certificate tree. -/
noncomputable def q23x0f0 : Tree := q23x0f0_part_0128
theorem okq23x0f0 : (covered 23 dirs23 (0, 1, 3) (1, 0, 0) (0, 1, 1) q23x0f0 |||
  (sunMask% [
      "80088z25/1z114/84z582/8z145/4z349/2z93/48z50/8z85/4z72/1z116/2z45/2z40/2001z60",
      "/200048000000009z41/8z23/2001z19/5z21/1z14/1z16/1040004z586/8z70/4z66/8z28/4z4",
      "6/2z61/8z72/42z14/2z684/4z86/12z13/8z53/1002z136/32z26/4z15/4002z19/1248z11/9z",
      "251/18z14/2z1284/130100000000080000000008z66/4z398/202z19/2z24/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
