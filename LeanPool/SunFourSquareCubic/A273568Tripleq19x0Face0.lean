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


/-- Subdivision tree `q19x0f0` for the tripleq19x0face0 case. -/
noncomputable def q19x0f0_part_0000 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0001 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0002 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0003 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0004 : Tree := (.split [o19x0, o19x1, o19x2, o19x3, o19x4,
    o19x5, o19x6, o19x7, o19x8, o19x9,
    o19x10, o19x11, o19x12, o19x13, o19x14, o19x15, o19x16, o19x17, o19x18, o19x19, o19x20,
    o19x21, o19x22, o19x23, o19x24] q19x0f0_part_0000 q19x0f0_part_0001 q19x0f0_part_0002
    q19x0f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0005 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0006 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0007 : Tree := (.leaf
    [o19x106,o19x107,o19x108,o19x109,o19x110])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0008 : Tree := (.leaf
    [o19x111,o19x107,o19x112,o19x113,o19x17,o19x109])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0009 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0010 : Tree := (.split [o19x90, o19x91, o19x92, o19x93,
    o19x94, o19x95, o19x9, o19x96, o19x97, o19x98, o19x99,
   o19x100, o19x101, o19x102, o19x103, o19x104, o19x105] q19x0f0_part_0006 q19x0f0_part_0007
    q19x0f0_part_0008 q19x0f0_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0011 : Tree := (.leaf [o19x106, o19x116, o19x117,
   o19x118, o19x14, o19x119, o19x120])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0012 : Tree := (.leaf
    [o19x121,o19x122,o19x95,o19x123,o19x103,o19x124])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0013 : Tree := (.leaf [o19x125,o19x122,o19x118,o19x123])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0014 : Tree := (.leaf
    [o19x106,o19x92,o19x95,o19x116,o19x126])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0015 : Tree := (.split [o19x1, o19x111, o19x91, o19x107,
    o19x93, o19x94, o19x112, o19x9, o19x99, o19x114,
   o19x17, o19x101, o19x102, o19x109, o19x115, o19x105] q19x0f0_part_0011 q19x0f0_part_0012
    q19x0f0_part_0013 q19x0f0_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0016 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0017 : Tree := (.split [o19x67, o19x68, o19x69, o19x70,
    o19x71, o19x72, o19x73, o19x74, o19x75, o19x76,
   o19x77, o19x78, o19x79, o19x80, o19x81, o19x82, o19x83, o19x84, o19x85, o19x86, o19x87,
   o19x22, o19x88, o19x89] q19x0f0_part_0005 q19x0f0_part_0010 q19x0f0_part_0015 q19x0f0_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0018 : Tree := (.leaf [o19x67, o19x70, o19x87])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0019 : Tree := (.leaf [o19x150,o19x151])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0021 : Tree := (.leaf [o19x151])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0022 : Tree := (.split [o19x69, o19x107,
   o19x108, o19x146, o19x147, o19x81, o19x99, o19x148, o19x149] q19x0f0_part_0018 q19x0f0_part_0019
    q19x0f0_part_0020 q19x0f0_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0024 : Tree := (.leaf [o19x153])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0025 : Tree := (.leaf [o19x153])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0026 : Tree := (.leaf [o19x153])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0027 : Tree := (.split
    [o19x150,o19x69,o19x151,o19x108,o19x81,o19x152] q19x0f0_part_0023 q19x0f0_part_0024
    q19x0f0_part_0025 q19x0f0_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0028 : Tree := (.leaf [o19x156,o19x150,o19x147])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0029 : Tree := (.leaf [o19x156,o19x150,o19x157])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0030 : Tree := (.leaf [o19x156,o19x150,o19x125,o19x112])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0031 : Tree := (.leaf [o19x150,o19x69,o19x151,o19x108])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0032 : Tree := (.split
    [o19x107,o19x154,o19x81,o19x155,o19x152] q19x0f0_part_0028 q19x0f0_part_0029 q19x0f0_part_0030
    q19x0f0_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0033 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0034 : Tree := (.leaf [o19x14])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0035 : Tree := (.leaf [o19x81])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0036 : Tree := (.leaf [o19x158])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0037 : Tree := (.split
    [o19x150,o19x69,o19x151,o19x108,o19x146] q19x0f0_part_0033 q19x0f0_part_0034 q19x0f0_part_0035
    q19x0f0_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0038 : Tree := (.split [o19x68, o19x90, o19x127, o19x128,
    o19x121, o19x71, o19x92, o19x93, o19x129, o19x74,
   o19x95, o19x75, o19x78, o19x130, o19x131, o19x132, o19x133, o19x9, o19x96, o19x97, o19x134,
   o19x135, o19x136, o19x137, o19x138, o19x102, o19x109, o19x139, o19x140, o19x103, o19x88,
   o19x104, o19x141, o19x142, o19x143, o19x144, o19x105, o19x145] q19x0f0_part_0022
    q19x0f0_part_0027 q19x0f0_part_0032 q19x0f0_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0039 : Tree := (.leaf [o19x111, o19x118, o19x115, o19x145])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0040 : Tree := (.leaf
    [o19x90,o19x97,o19x135,o19x103,o19x157])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0041 : Tree := (.leaf [o19x118,o19x103,o19x145])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0042 : Tree := (.leaf [o19x90,o19x135,o19x103])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0043 : Tree := (.split [o19x156, o19x67,
   o19x125, o19x70, o19x73, o19x112, o19x78, o19x114, o19x161, o19x123, o19x87, o19x89]
    q19x0f0_part_0039 q19x0f0_part_0040 q19x0f0_part_0041 q19x0f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0044 : Tree := (.leaf [o19x67])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0045 : Tree := (.leaf [o19x132])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0047 : Tree := (.leaf [o19x92,o19x132])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0048 : Tree := (.split [o19x156, o19x90, o19x125, o19x127,
    o19x73, o19x112, o19x78, o19x130, o19x131, o19x133,
   o19x97, o19x152, o19x103, o19x157, o19x145] q19x0f0_part_0044 q19x0f0_part_0045 q19x0f0_part_0046
    q19x0f0_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0049 : Tree := (.leaf [o19x78, o19x118])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0050 : Tree := (.leaf [o19x78,o19x97])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0051 : Tree := (.leaf [o19x118,o19x162])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0052 : Tree := (.leaf [o19x78,o19x97])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0053 : Tree := (.split [o19x156, o19x67, o19x90, o19x125,
    o19x70, o19x73, o19x112, o19x135, o19x114, o19x123,
   o19x103, o19x157] q19x0f0_part_0049 q19x0f0_part_0050 q19x0f0_part_0051 q19x0f0_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0054 : Tree := (.leaf [o19x125, o19x92, o19x112, o19x17,
    o19x87, o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0055 : Tree := (.leaf [o19x156,o19x127,o19x92,o19x112])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0056 : Tree := (.leaf
    [o19x156,o19x125,o19x112,o19x123,o19x87])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0057 : Tree := (.leaf [o19x92,o19x76,o19x87,o19x145])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0058 : Tree := (.split [o19x67, o19x90, o19x70, o19x73,
    o19x95, o19x78, o19x97, o19x134, o19x135, o19x103,
   o19x22, o19x110] q19x0f0_part_0054 q19x0f0_part_0055 q19x0f0_part_0056 q19x0f0_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0059 : Tree := (.split [o19x68, o19x69, o19x91, o19x121,
    o19x107, o19x71, o19x93, o19x74, o19x75, o19x77,
   o19x147, o19x9, o19x81, o19x113, o19x136, o19x159, o19x138, o19x86, o19x102, o19x109, o19x139,
   o19x140, o19x88, o19x124, o19x141, o19x142, o19x160, o19x105] q19x0f0_part_0043 q19x0f0_part_0048
    q19x0f0_part_0053 q19x0f0_part_0058)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0060 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0061 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0062 : Tree := (.leaf [o19x150])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0063 : Tree := (.leaf [o19x151,o19x127,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0064 : Tree := (.leaf
    [o19x151,o19x178,o19x179,o19x180,o19x177])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0065 : Tree := (.split
    [o19x171,o19x172,o19x128,o19x173,o19x75,o19x174,o19x175,o19x176,o19x145] q19x0f0_part_0061
    q19x0f0_part_0062 q19x0f0_part_0063 q19x0f0_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0066 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0067 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0068 : Tree := (.split [o19x158, o19x69, o19x163, o19x92,
    o19x93, o19x74, o19x95, o19x108, o19x6, o19x76,
   o19x78, o19x130, o19x164, o19x165, o19x133, o19x166, o19x167, o19x96, o19x98, o19x135,
   o19x168, o19x103, o19x88, o19x104, o19x169, o19x149, o19x170, o19x105] q19x0f0_part_0060
    q19x0f0_part_0065 q19x0f0_part_0066 q19x0f0_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0069 : Tree := (.split [o19x26, o19x27, o19x28, o19x29,
    o19x4, o19x30, o19x31, o19x32, o19x33, o19x34, o19x35,
   o19x36, o19x37, o19x38, o19x39, o19x40, o19x41, o19x42, o19x43, o19x44, o19x45, o19x46,
   o19x47, o19x16, o19x48, o19x49, o19x50, o19x51, o19x52, o19x53, o19x54, o19x55, o19x20,
   o19x56, o19x57, o19x58, o19x59, o19x60, o19x61, o19x62, o19x63, o19x64, o19x65, o19x66]
    q19x0f0_part_0017 q19x0f0_part_0038 q19x0f0_part_0059 q19x0f0_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0070 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0071 : Tree := (.leaf [o19x206, o19x111])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0072 : Tree := (.leaf [o19x206])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0073 : Tree := (.leaf [o19x206,o19x207])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0074 : Tree := (.leaf [o19x111,o19x22,o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0075 : Tree := (.split [o19x2, o19x204, o19x205, o19x87,
    o19x59] q19x0f0_part_0071 q19x0f0_part_0072 q19x0f0_part_0073 q19x0f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0076 : Tree := (.leaf [o19x206])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0077 : Tree := (.leaf [o19x210,o19x206,o19x127])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0078 : Tree := (.leaf [o19x210,o19x206,o19x211])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0079 : Tree := (.leaf [o19x78,o19x58])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0080 : Tree := (.split
    [o19x121,o19x4,o19x208,o19x209,o19x157,o19x64] q19x0f0_part_0076 q19x0f0_part_0077
    q19x0f0_part_0078 q19x0f0_part_0079)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0081 : Tree := (.leaf [o19x115,o19x213])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0082 : Tree := (.leaf [o19x210])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0083 : Tree := (.leaf [o19x210,o19x214])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0084 : Tree := (.leaf [o19x2])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0085 : Tree := (.split
    [o19x206,o19x212,o19x4,o19x208,o19x205,o19x211] q19x0f0_part_0081 q19x0f0_part_0082
    q19x0f0_part_0083 q19x0f0_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0086 : Tree := (.leaf [o19x2, o19x111,
   o19x205, o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0087 : Tree := (.leaf [o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0088 : Tree := (.leaf [o19x2,o19x205])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0089 : Tree := (.leaf [o19x111,o19x89])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0090 : Tree := (.split [o19x94, o19x78, o19x208, o19x209,
    o19x87, o19x64, o19x115] q19x0f0_part_0086 q19x0f0_part_0087 q19x0f0_part_0088
    q19x0f0_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0091 : Tree := (.split [o19x156, o19x67, o19x125, o19x28,
    o19x107, o19x29, o19x71, o19x197, o19x31, o19x198,
   o19x112, o19x199, o19x200, o19x201, o19x202, o19x203, o19x118, o19x161, o19x123, o19x162,
   o19x65, o19x66, o19x160, o19x145] q19x0f0_part_0075 q19x0f0_part_0080 q19x0f0_part_0085
    q19x0f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0092 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0093 : Tree := (.leaf [o19x67,o19x227])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0096 : Tree := (.leaf [o19x67])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0097 : Tree := (.split
    [o19x210,o19x28,o19x71,o19x197,o19x226] q19x0f0_part_0093 q19x0f0_part_0094 q19x0f0_part_0095
    q19x0f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0098 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0099 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0100 : Tree := (.leaf [o19x111])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0101 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0102 : Tree := (.leaf [o19x111])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0103 : Tree := (.split
    [o19x67,o19x2,o19x28,o19x71,o19x197,o19x227,o19x228] q19x0f0_part_0099 q19x0f0_part_0100
    q19x0f0_part_0101 q19x0f0_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0104 : Tree := (.split [o19x156, o19x125, o19x206, o19x215,
    o19x107, o19x93, o19x207, o19x216, o19x31, o19x217,
   o19x218, o19x219, o19x214, o19x220, o19x221, o19x222, o19x223, o19x161, o19x123, o19x224,
   o19x225, o19x115, o19x213] q19x0f0_part_0092 q19x0f0_part_0097 q19x0f0_part_0098
    q19x0f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0105 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0106 : Tree := (.leaf [o19x76])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0107 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0108 : Tree := (.leaf [o19x76,o19x233])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0109 : Tree := (.split [o19x0,
   o19x106, o19x107, o19x207, o19x13] q19x0f0_part_0105 q19x0f0_part_0106 q19x0f0_part_0107
    q19x0f0_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0110 : Tree := (.leaf [o19x106])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0111 : Tree := (.leaf [o19x156,o19x125])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0112 : Tree := (.leaf [o19x156,o19x125])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0113 : Tree := (.leaf [o19x106,o19x94,o19x76])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0114 : Tree := (.split
    [o19x107,o19x197,o19x198,o19x74,o19x201,o19x123,o19x234,o19x65,o19x235] q19x0f0_part_0110
    q19x0f0_part_0111 q19x0f0_part_0112 q19x0f0_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0115 : Tree := (.leaf
    [o19x156,o19x125,o19x197,o19x198,o19x228,o19x123,o19x236])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0116 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0117 : Tree := (.leaf [o19x107,o19x198])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0118 : Tree := (.leaf [o19x107,o19x198])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0119 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0120 : Tree := (.split [o19x0,o19x106,o19x76,o19x43]
    q19x0f0_part_0116 q19x0f0_part_0117 q19x0f0_part_0118 q19x0f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0121 : Tree := (.split [o19x67, o19x2, o19x229, o19x111,
    o19x230, o19x3, o19x71, o19x78, o19x10, o19x231,
   o19x205, o19x14, o19x16, o19x209, o19x87, o19x22, o19x59, o19x89, o19x232] q19x0f0_part_0109
    q19x0f0_part_0114 q19x0f0_part_0115 q19x0f0_part_0120)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0122 : Tree := (.split [o19x1, o19x181, o19x91, o19x73,
    o19x182, o19x122, o19x183, o19x75, o19x184, o19x77,
   o19x185, o19x9, o19x33, o19x117, o19x34, o19x81, o19x186, o19x187, o19x188, o19x99, o19x114,
   o19x12, o19x189, o19x190, o19x191, o19x17, o19x192, o19x49, o19x102, o19x139, o19x20, o19x88,
   o19x193, o19x194, o19x195, o19x196] q19x0f0_part_0070 q19x0f0_part_0091 q19x0f0_part_0104
    q19x0f0_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0123 : Tree := (.leaf [o19x25])
/-- Generated certificate helper. -/
noncomputable def q19x0f0_part_0124 : Tree := (.split [] q19x0f0_part_0004 q19x0f0_part_0069
    q19x0f0_part_0122 q19x0f0_part_0123)

/-- Generated certificate tree. -/
noncomputable def q19x0f0 : Tree := q19x0f0_part_0124
theorem okq19x0f0 : (covered 19 dirs19 (0, 1, 3) (1, 0, 0) (0, 1, 1) q19x0f0 |||
  (sunMask% [
      "13z321/8z69/8z79/8z39/804z10/1z137/2z48/48z41/2z427/8z25/804z26/4z19/1z66/1z25",
      "/401z24/4z22/4z21/2z22/8z21/8z472/8z38/400000012z86/410000002z52/10800000002z3",
      "9/10000001z132/1z94/1z319/8z47/4z46/104z20/4z24/4z20/14008z270/8z82/8140000000",
      "028z130/8140040000020001140000100001z19/200000040040000004z29/210000000022004z",
      "43/8801z43/22a25410000005000000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
