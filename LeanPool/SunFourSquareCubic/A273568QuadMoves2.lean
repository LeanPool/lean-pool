/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568Field17
public import LeanPool.SunFourSquareCubic.A273568Field23

/-! # Quad Moves2 -/

@[expose] public section

namespace Sun273568.Quad.Prune2
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Field



/-- The moves data for the quad moves2 construction. -/
noncomputable def moves2Part0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x270d, 0x1a8586237a550114c061dc4, 0x8cc27b2eed022099098ea0c8532aaf⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0002 : MoveTable := (.node moves2Part0000 moves2Part0001)
/-- Generated certificate helper. -/
noncomputable def moves2Part0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1,
    -2, -2), (2, 1, -2), (2, -2, 1)), 0, 0x1b1a, 0x1897416a8890338404315af,
    0x5c27595b1359ee51114848624d593⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0005 : MoveTable := (.node moves2Part0003 moves2Part0004)
/-- Generated certificate helper. -/
noncomputable def moves2Part0006 : MoveTable := (.node moves2Part0002 moves2Part0005)
/-- Generated certificate helper. -/
noncomputable def moves2Part0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0009 : MoveTable := (.node moves2Part0007 moves2Part0008)
/-- Generated certificate helper. -/
noncomputable def moves2Part0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0012 : MoveTable := (.node moves2Part0010 moves2Part0011)
/-- Generated certificate helper. -/
noncomputable def moves2Part0013 : MoveTable := (.node moves2Part0009 moves2Part0012)
/-- Generated certificate helper. -/
noncomputable def moves2Part0014 : MoveTable := (.node moves2Part0006 moves2Part0013)
/-- Generated certificate helper. -/
noncomputable def moves2Part0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0017 : MoveTable := (.node moves2Part0015 moves2Part0016)
/-- Generated certificate helper. -/
noncomputable def moves2Part0018 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0020 : MoveTable := (.node moves2Part0018 moves2Part0019)
/-- Generated certificate helper. -/
noncomputable def moves2Part0021 : MoveTable := (.node moves2Part0017 moves2Part0020)
/-- Generated certificate helper. -/
noncomputable def moves2Part0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0024 : MoveTable := (.node moves2Part0022 moves2Part0023)
/-- Generated certificate helper. -/
noncomputable def moves2Part0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0027 : MoveTable := (.node moves2Part0025 moves2Part0026)
/-- Generated certificate helper. -/
noncomputable def moves2Part0028 : MoveTable := (.node moves2Part0024 moves2Part0027)
/-- Generated certificate helper. -/
noncomputable def moves2Part0029 : MoveTable := (.node moves2Part0021 moves2Part0028)
/-- Generated certificate helper. -/
noncomputable def moves2Part0030 : MoveTable := (.node moves2Part0014 moves2Part0029)
/-- Generated certificate helper. -/
noncomputable def moves2Part0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0033 : MoveTable := (.node moves2Part0031 moves2Part0032)
/-- Generated certificate helper. -/
noncomputable def moves2Part0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0035 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0036 : MoveTable := (.node moves2Part0034 moves2Part0035)
/-- Generated certificate helper. -/
noncomputable def moves2Part0037 : MoveTable := (.node moves2Part0033 moves2Part0036)
/-- Generated certificate helper. -/
noncomputable def moves2Part0038 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0040 : MoveTable := (.node moves2Part0038 moves2Part0039)
/-- Generated certificate helper. -/
noncomputable def moves2Part0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0043 : MoveTable := (.node moves2Part0041 moves2Part0042)
/-- Generated certificate helper. -/
noncomputable def moves2Part0044 : MoveTable := (.node moves2Part0040 moves2Part0043)
/-- Generated certificate helper. -/
noncomputable def moves2Part0045 : MoveTable := (.node moves2Part0037 moves2Part0044)
/-- Generated certificate helper. -/
noncomputable def moves2Part0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0048 : MoveTable := (.node moves2Part0046 moves2Part0047)
/-- Generated certificate helper. -/
noncomputable def moves2Part0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0050 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0051 : MoveTable := (.node moves2Part0049 moves2Part0050)
/-- Generated certificate helper. -/
noncomputable def moves2Part0052 : MoveTable := (.node moves2Part0048 moves2Part0051)
/-- Generated certificate helper. -/
noncomputable def moves2Part0053 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0055 : MoveTable := (.node moves2Part0053 moves2Part0054)
/-- Generated certificate helper. -/
noncomputable def moves2Part0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0058 : MoveTable := (.node moves2Part0056 moves2Part0057)
/-- Generated certificate helper. -/
noncomputable def moves2Part0059 : MoveTable := (.node moves2Part0055 moves2Part0058)
/-- Generated certificate helper. -/
noncomputable def moves2Part0060 : MoveTable := (.node moves2Part0052 moves2Part0059)
/-- Generated certificate helper. -/
noncomputable def moves2Part0061 : MoveTable := (.node moves2Part0045 moves2Part0060)
/-- Generated certificate helper. -/
noncomputable def moves2Part0062 : MoveTable := (.node moves2Part0030 moves2Part0061)
/-- Generated certificate helper. -/
noncomputable def moves2Part0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981, 0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b,
    0x53a0d18a3535a893dd855bd019c880⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0065 : MoveTable := (.node moves2Part0063 moves2Part0064)
/-- Generated certificate helper. -/
noncomputable def moves2Part0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4, 0, 3)), 0x39, 0, 0xc43b1e048caa83a285882d, 0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0067 : MoveTable := (.leaf (⟨7,
    2, (3, 0, 0), ((-3, 4, 0), (0, 0, 5), (4, 3, 0)), 0xd2, 0, 0xe5438865b4608452f0b142,
    0x5d10361cd503e020ce2ab91366c9c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0068 : MoveTable := (.node moves2Part0066 moves2Part0067)
/-- Generated certificate helper. -/
noncomputable def moves2Part0069 : MoveTable := (.node moves2Part0065 moves2Part0068)
/-- Generated certificate helper. -/
noncomputable def moves2Part0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0, 0), (0,
    -4, 3), (0, 3, 4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0,
    0x21138045304647ad884b54e, 0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0072 : MoveTable := (.node moves2Part0070 moves2Part0071)
/-- Generated certificate helper. -/
noncomputable def moves2Part0073 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0075 : MoveTable := (.node moves2Part0073 moves2Part0074)
/-- Generated certificate helper. -/
noncomputable def moves2Part0076 : MoveTable := (.node moves2Part0072 moves2Part0075)
/-- Generated certificate helper. -/
noncomputable def moves2Part0077 : MoveTable := (.node moves2Part0069 moves2Part0076)
/-- Generated certificate helper. -/
noncomputable def moves2Part0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0080 : MoveTable := (.node moves2Part0078 moves2Part0079)
/-- Generated certificate helper. -/
noncomputable def moves2Part0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0083 : MoveTable := (.node moves2Part0081 moves2Part0082)
/-- Generated certificate helper. -/
noncomputable def moves2Part0084 : MoveTable := (.node moves2Part0080 moves2Part0083)
/-- Generated certificate helper. -/
noncomputable def moves2Part0085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0087 : MoveTable := (.node moves2Part0085 moves2Part0086)
/-- Generated certificate helper. -/
noncomputable def moves2Part0088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0090 : MoveTable := (.node moves2Part0088 moves2Part0089)
/-- Generated certificate helper. -/
noncomputable def moves2Part0091 : MoveTable := (.node moves2Part0087 moves2Part0090)
/-- Generated certificate helper. -/
noncomputable def moves2Part0092 : MoveTable := (.node moves2Part0084 moves2Part0091)
/-- Generated certificate helper. -/
noncomputable def moves2Part0093 : MoveTable := (.node moves2Part0077 moves2Part0092)
/-- Generated certificate helper. -/
noncomputable def moves2Part0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0096 : MoveTable := (.node moves2Part0094 moves2Part0095)
/-- Generated certificate helper. -/
noncomputable def moves2Part0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0099 : MoveTable := (.node moves2Part0097 moves2Part0098)
/-- Generated certificate helper. -/
noncomputable def moves2Part0100 : MoveTable := (.node moves2Part0096 moves2Part0099)
/-- Generated certificate helper. -/
noncomputable def moves2Part0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0103 : MoveTable := (.node moves2Part0101 moves2Part0102)
/-- Generated certificate helper. -/
noncomputable def moves2Part0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0106 : MoveTable := (.node moves2Part0104 moves2Part0105)
/-- Generated certificate helper. -/
noncomputable def moves2Part0107 : MoveTable := (.node moves2Part0103 moves2Part0106)
/-- Generated certificate helper. -/
noncomputable def moves2Part0108 : MoveTable := (.node moves2Part0100 moves2Part0107)
/-- Generated certificate helper. -/
noncomputable def moves2Part0109 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0111 : MoveTable := (.node moves2Part0109 moves2Part0110)
/-- Generated certificate helper. -/
noncomputable def moves2Part0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0114 : MoveTable := (.node moves2Part0112 moves2Part0113)
/-- Generated certificate helper. -/
noncomputable def moves2Part0115 : MoveTable := (.node moves2Part0111 moves2Part0114)
/-- Generated certificate helper. -/
noncomputable def moves2Part0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0118 : MoveTable := (.node moves2Part0116 moves2Part0117)
/-- Generated certificate helper. -/
noncomputable def moves2Part0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0121 : MoveTable := (.node moves2Part0119 moves2Part0120)
/-- Generated certificate helper. -/
noncomputable def moves2Part0122 : MoveTable := (.node moves2Part0118 moves2Part0121)
/-- Generated certificate helper. -/
noncomputable def moves2Part0123 : MoveTable := (.node moves2Part0115 moves2Part0122)
/-- Generated certificate helper. -/
noncomputable def moves2Part0124 : MoveTable := (.node moves2Part0108 moves2Part0123)
/-- Generated certificate helper. -/
noncomputable def moves2Part0125 : MoveTable := (.node moves2Part0093 moves2Part0124)
/-- Generated certificate helper. -/
noncomputable def moves2Part0126 : MoveTable := (.node moves2Part0062 moves2Part0125)
/-- Generated certificate helper. -/
noncomputable def moves2Part0127 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((15, 8, 0), (0, 0,
    17), (8, -15, 0)), 0x78, 0x3362, 0,
    0xb008b0cdec6ca862dd0352602ab8f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0128 : MoveTable := (.leaf (⟨9, 2, (8, 0, 0), ((15, 0, 8), (0, 17, 0),
    (-8, 0,
    15)), 0x39, 0x1888d, 0, 0x450ef8b066a85d38104b2b556482f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0129 : MoveTable := (.node moves2Part0127 moves2Part0128)
/-- Generated certificate helper. -/
noncomputable def moves2Part0130 : MoveTable := (.leaf (⟨9, 2, (9, 0, 0),
    ((-15, 0, 8), (0, 17, 0), (8, 0, 15)), 0x6c, 0x18a54, 0, 0x30d9179e889b8355889095c09b29a5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0131 : MoveTable := (.leaf (⟨11, 1, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (-8, -15, 0)), 0x2d, 0x3529, 0,
    0x63e61590163524d1a2e589dd51412a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0132 : MoveTable := (.node moves2Part0130 moves2Part0131)
/-- Generated certificate helper. -/
noncomputable def moves2Part0133 : MoveTable := (.node moves2Part0129 moves2Part0132)
/-- Generated certificate helper. -/
noncomputable def moves2Part0134 : MoveTable := (.leaf (⟨7, 4, (16, 0, 0), ((-1, -12,
    -12), (-12, 9, -8), (-12, -8, 9)), 0x27, 0x1ab01, 0, 0x759680b4a335e40a88f44be2482a6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0135 : MoveTable := (.leaf (⟨8, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (12, 8, 9)), 0x72, 0x8ae2, 0,
    0xa3ee9b0d4c04e45a9c30110ce42db1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0136 : MoveTable := (.node moves2Part0134 moves2Part0135)
/-- Generated certificate helper. -/
noncomputable def moves2Part0137 : MoveTable := (.leaf (⟨8, 7, (1, 0, 0), ((1, -12, 12), (-12, -9,
    -8), (-12, 8, 9)), 0x8d, 0x851d, 0, 0x628764ddf42ca60804f58b56871882⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0138 : MoveTable := (.leaf (⟨7, 4, (1, 0,
    0), ((1, -12, -12), (12, 9, -8), (12, -8, 9)), 0xd8, 0x1a225, 0,
    0x195a142ece04ae6a1c5564d50245e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0139 : MoveTable := (.node moves2Part0137 moves2Part0138)
/-- Generated certificate helper. -/
noncomputable def moves2Part0140 : MoveTable := (.node moves2Part0136 moves2Part0139)
/-- Generated certificate helper. -/
noncomputable def moves2Part0141 : MoveTable := (.node moves2Part0133 moves2Part0140)
/-- Generated certificate helper. -/
noncomputable def moves2Part0142 : MoveTable := (.leaf (⟨11, 12, (2, 0, 0), ((9,
    -12, -8), (8, 12, -9), (-12, -1, -12)), 0x63, 0x1a868, 0, 0x839059b1eb0cad54d22735daa20c40⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0143 : MoveTable := (.leaf (⟨4, 12, (2, 0, 0), ((9, -12, 8), (8, 12,
    9), (-12, -1, 12)), 0x9c, 0x13948, 0,
    0x100836a8d789d34b54327ae6c4160e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0144 : MoveTable := (.node moves2Part0142 moves2Part0143)
/-- Generated certificate helper. -/
noncomputable def moves2Part0145 : MoveTable := (.leaf (⟨0, 13, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12), (-12, -12, -1)), 0x1e, 0xb544, 0, 0xab2c1a424b888ef1901754da8498ae⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0146 : MoveTable := (.leaf (⟨3, 10,
    (2, 0, 0), ((9, -8, 12), (-8, 9, 12), (-12, -12, 1)), 0xb4, 0x22ec, 0,
    0x1354172d343c083032c5aa27789a4f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0147 : MoveTable := (.node moves2Part0145 moves2Part0146)
/-- Generated certificate helper. -/
noncomputable def moves2Part0148 : MoveTable := (.node moves2Part0144 moves2Part0147)
/-- Generated certificate helper. -/
noncomputable def moves2Part0149 : MoveTable := (.leaf (⟨3, 10, (15, 0, 0), ((-9, -8, 12),
    (8, 9, 12), (12, -12, 1)), 0x1e, 0x2959, 0, 0xa256e0a9a2192072d9807c8d1bcd15⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0150 : MoveTable := (.leaf (⟨0,
    10, (15, 0, 0), ((-9, -8, -12), (8, 9, -12), (12, -12, -1)), 0x4b, 0x108e9, 0,
    0x456f3345f2600b681c646882a5ba89⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0151 : MoveTable := (.node moves2Part0149 moves2Part0150)
/-- Generated certificate helper. -/
noncomputable def moves2Part0152 : MoveTable := (.leaf (⟨4, 12, (15, 0, 0), ((-9, -12, 8), (-8,
    12, 9), (12, -1, 12)), 0x36, 0x1306c, 0, 0xb994d19002a24f1906b6740a864d6f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0153 : MoveTable := (.leaf (⟨11, 12,
    (15, 0, 0), ((-9, -12, -8), (-8, 12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0,
    0x5bd932a1d0ada413c68900864536e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0154 : MoveTable := (.node moves2Part0152 moves2Part0153)
/-- Generated certificate helper. -/
noncomputable def moves2Part0155 : MoveTable := (.node moves2Part0151 moves2Part0154)
/-- Generated certificate helper. -/
noncomputable def moves2Part0156 : MoveTable := (.node moves2Part0148 moves2Part0155)
/-- Generated certificate helper. -/
noncomputable def moves2Part0157 : MoveTable := (.node moves2Part0141 moves2Part0156)
/-- Generated certificate helper. -/
noncomputable def moves2Part0158 : MoveTable := (.leaf (⟨0, 16, (0, 8, 0),
    ((-17, 0, 0), (0, 15, 8), (0, 8, -15)), 0x27, 0x254c1, 0, 0x446aa4cacb31441852771bdc03b584⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0159 : MoveTable := (.leaf (⟨1, 16, (0, 2, 0), ((-17, 0, 0), (0, -8,
    -15), (0, 15, -8)), 0xe4, 0x2c053, 0,
    0x71c6c7900d84e97308a1aa5168ad52⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0160 : MoveTable := (.node moves2Part0158 moves2Part0159)
/-- Generated certificate helper. -/
noncomputable def moves2Part0161 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0162 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0163 : MoveTable := (.node moves2Part0161 moves2Part0162)
/-- Generated certificate helper. -/
noncomputable def moves2Part0164 : MoveTable := (.node moves2Part0160 moves2Part0163)
/-- Generated certificate helper. -/
noncomputable def moves2Part0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0167 : MoveTable := (.node moves2Part0165 moves2Part0166)
/-- Generated certificate helper. -/
noncomputable def moves2Part0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0169 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0170 : MoveTable := (.node moves2Part0168 moves2Part0169)
/-- Generated certificate helper. -/
noncomputable def moves2Part0171 : MoveTable := (.node moves2Part0167 moves2Part0170)
/-- Generated certificate helper. -/
noncomputable def moves2Part0172 : MoveTable := (.node moves2Part0164 moves2Part0171)
/-- Generated certificate helper. -/
noncomputable def moves2Part0173 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0175 : MoveTable := (.node moves2Part0173 moves2Part0174)
/-- Generated certificate helper. -/
noncomputable def moves2Part0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0178 : MoveTable := (.node moves2Part0176 moves2Part0177)
/-- Generated certificate helper. -/
noncomputable def moves2Part0179 : MoveTable := (.node moves2Part0175 moves2Part0178)
/-- Generated certificate helper. -/
noncomputable def moves2Part0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0182 : MoveTable := (.node moves2Part0180 moves2Part0181)
/-- Generated certificate helper. -/
noncomputable def moves2Part0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0185 : MoveTable := (.node moves2Part0183 moves2Part0184)
/-- Generated certificate helper. -/
noncomputable def moves2Part0186 : MoveTable := (.node moves2Part0182 moves2Part0185)
/-- Generated certificate helper. -/
noncomputable def moves2Part0187 : MoveTable := (.node moves2Part0179 moves2Part0186)
/-- Generated certificate helper. -/
noncomputable def moves2Part0188 : MoveTable := (.node moves2Part0172 moves2Part0187)
/-- Generated certificate helper. -/
noncomputable def moves2Part0189 : MoveTable := (.node moves2Part0157 moves2Part0188)
/-- Generated certificate helper. -/
noncomputable def moves2Part0190 : MoveTable := (.leaf (⟨8, 19, (8, 0, 0), ((3, -22, -6), (18, 6,
    -13), (-14, 3, -18)), 0x2d, 0x152e0,
    0x14472e0c31c6811409885ed, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0191 : MoveTable := (.leaf (⟨9, 0, (15, 0, 0), ((-3, 14, -18), (22,
    -3, -6), (6,
    18, 13)), 0x4b, 0xca83, 0x1a3038247a191519703a4a2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0192 : MoveTable := (.node moves2Part0190 moves2Part0191)
/-- Generated certificate helper. -/
noncomputable def moves2Part0193 : MoveTable := (.leaf (⟨11, 7, (15, 0, 0),
    ((-3, 18, 14), (-22, -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0x1403bd311ac482c1ac3102e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0194 : MoveTable := (.leaf (⟨10, 5, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (14, 18, 3)), 0x93, 0xc615,
    0x1653c46f4a8cd005041320e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0195 : MoveTable := (.node moves2Part0193 moves2Part0194)
/-- Generated certificate helper. -/
noncomputable def moves2Part0196 : MoveTable := (.node moves2Part0192 moves2Part0195)
/-- Generated certificate helper. -/
noncomputable def moves2Part0197 : MoveTable := (.leaf (⟨10, 5, (15, 0, 0), ((-3, -6, 22),
    (-18, -13, -6), (-14, 18, 3)), 0xc6, 0xca83, 0x1656994978e272202074182, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0198 : MoveTable := (.leaf (⟨11, 7,
    (8, 0, 0), ((3, 18, 14), (22, -6, 3), (6, 13, -18)), 0x63, 0x1422b, 0x140409638a5e76360570486,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0199 : MoveTable := (.node moves2Part0197 moves2Part0198)
/-- Generated certificate helper. -/
noncomputable def moves2Part0200 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((3, 14, -18), (-22, -3,
    -6), (-6, 18, 13)), 0xe1,
    0xc615, 0x1a38b10f205c082cca11527, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0201 : MoveTable := (.leaf (⟨8, 19, (15, 0, 0), ((-3, -22, -6), (-18,
    6,
    -13), (14, 3, -18)), 0x78, 0x15119, 0x14440ce66416e480a26bc31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0202 : MoveTable := (.node moves2Part0200 moves2Part0201)
/-- Generated certificate helper. -/
noncomputable def moves2Part0203 : MoveTable := (.node moves2Part0199 moves2Part0202)
/-- Generated certificate helper. -/
noncomputable def moves2Part0204 : MoveTable := (.node moves2Part0196 moves2Part0203)
/-- Generated certificate helper. -/
noncomputable def moves2Part0205 : MoveTable := (.leaf (⟨7, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x2d1c006515047098f3a571, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0206 : MoveTable := (.leaf (⟨9, 8, (16, 0, 0), ((13, -6, 18), (-18, 3,
    14), (-6,
    -22, -3)), 0x27, 0x2909c, 0xe489612c0e4429836c4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0207 : MoveTable := (.node moves2Part0205 moves2Part0206)
/-- Generated certificate helper. -/
noncomputable def moves2Part0208 : MoveTable := (.leaf (⟨9, 8, (7, 0, 0),
    ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0xe21e050ac491b14879a2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0209 : MoveTable := (.leaf (⟨7, 10, (16, 0, 0), ((13, 18, 6), (6, 3,
    -22), (-18, 14, -3)), 0x27, 0x2b10a,
    0x2d220aa302037b04e8ad27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0210 : MoveTable := (.node moves2Part0208 moves2Part0209)
/-- Generated certificate helper. -/
noncomputable def moves2Part0211 : MoveTable := (.node moves2Part0207 moves2Part0210)
/-- Generated certificate helper. -/
noncomputable def moves2Part0212 : MoveTable := (.leaf (⟨10, 9, (16, 0, 0), ((13, 6, 18), (-6,
    22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0x142314f0781a3405696448e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0213 : MoveTable := (.leaf (⟨0, 13, (7, 0,
    0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0x10369de5118317298082d24, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0214 : MoveTable := (.node moves2Part0212 moves2Part0213)
/-- Generated certificate helper. -/
noncomputable def moves2Part0215 : MoveTable := (.leaf (⟨0, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14, 3), (-6, 3, 22)), 0xb1, 0x14741,
    0x1e0888a13208a1ada93b990, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0216 : MoveTable := (.leaf (⟨10, 9, (7, 0, 0), ((-13, 6, 18), (6, 22,
    -3), (-18,
    3, -14)), 0x1b, 0x545c, 0x1421b40f81ca64ac287122c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0217 : MoveTable := (.node moves2Part0215 moves2Part0216)
/-- Generated certificate helper. -/
noncomputable def moves2Part0218 : MoveTable := (.node moves2Part0214 moves2Part0217)
/-- Generated certificate helper. -/
noncomputable def moves2Part0219 : MoveTable := (.node moves2Part0211 moves2Part0218)
/-- Generated certificate helper. -/
noncomputable def moves2Part0220 : MoveTable := (.node moves2Part0204 moves2Part0219)
/-- Generated certificate helper. -/
noncomputable def moves2Part0221 : MoveTable := (.leaf (⟨4, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (-22, -3, 6)), 0x78, 0x284cc,
    0x4f4c1aa0102b745051b0c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0222 : MoveTable := (.leaf (⟨9, 20, (8, 0, 0), ((3, 22, -6), (-18, 6,
    13), (14, 3,
    18)), 0x2d, 0x29622, 0xed03ca482d2c1b82650911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0223 : MoveTable := (.node moves2Part0221 moves2Part0222)
/-- Generated certificate helper. -/
noncomputable def moves2Part0224 : MoveTable := (.leaf (⟨10, 1, (15, 0, 0), ((-3,
    -6, -22), (14, -18, 3), (-18, -13, 6)), 0x9c, 0x23a42, 0x883a54e12cb1618236be00, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0225 : MoveTable := (.leaf (⟨4, 3, (15, 0, 0), ((-3, -18, 14), (6, 13,
    18), (-22, 6, 3)), 0xc6, 0x2074a,
    0x2e03048544ab4bc9069867, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0226 : MoveTable := (.node moves2Part0224 moves2Part0225)
/-- Generated certificate helper. -/
noncomputable def moves2Part0227 : MoveTable := (.node moves2Part0223 moves2Part0226)
/-- Generated certificate helper. -/
noncomputable def moves2Part0228 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((3, -18, 14), (-6,
    13, 18), (22, 6, 3)), 0x93, 0x2046b, 0x2e5962a40980811e938ccd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0229 : MoveTable := (.leaf (⟨10, 1, (8, 0, 0),
    ((3, -6, -22), (-14, -18, 3), (18, -13, 6)), 0x36, 0x2340d, 0x888956272927184cc041ed, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0230 : MoveTable := (.node moves2Part0228 moves2Part0229)
/-- Generated certificate helper. -/
noncomputable def moves2Part0231 : MoveTable := (.leaf (⟨9, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503,
    0xed62570215e0305c38a04a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0232 : MoveTable := (.leaf (⟨4, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22,
    -3, 6)), 0x2d, 0x2885a, 0x4f58480536092a22e39983, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0233 : MoveTable := (.node moves2Part0231 moves2Part0232)
/-- Generated certificate helper. -/
noncomputable def moves2Part0234 : MoveTable := (.node moves2Part0230 moves2Part0233)
/-- Generated certificate helper. -/
noncomputable def moves2Part0235 : MoveTable := (.node moves2Part0227 moves2Part0234)
/-- Generated certificate helper. -/
noncomputable def moves2Part0236 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0237 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0238 : MoveTable := (.node moves2Part0236 moves2Part0237)
/-- Generated certificate helper. -/
noncomputable def moves2Part0239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0240 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0241 : MoveTable := (.node moves2Part0239 moves2Part0240)
/-- Generated certificate helper. -/
noncomputable def moves2Part0242 : MoveTable := (.node moves2Part0238 moves2Part0241)
/-- Generated certificate helper. -/
noncomputable def moves2Part0243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0245 : MoveTable := (.node moves2Part0243 moves2Part0244)
/-- Generated certificate helper. -/
noncomputable def moves2Part0246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0247 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0248 : MoveTable := (.node moves2Part0246 moves2Part0247)
/-- Generated certificate helper. -/
noncomputable def moves2Part0249 : MoveTable := (.node moves2Part0245 moves2Part0248)
/-- Generated certificate helper. -/
noncomputable def moves2Part0250 : MoveTable := (.node moves2Part0242 moves2Part0249)
/-- Generated certificate helper. -/
noncomputable def moves2Part0251 : MoveTable := (.node moves2Part0235 moves2Part0250)
/-- Generated certificate helper. -/
noncomputable def moves2Part0252 : MoveTable := (.node moves2Part0220 moves2Part0251)
/-- Generated certificate helper. -/
noncomputable def moves2Part0253 : MoveTable := (.node moves2Part0189 moves2Part0252)
/-- Generated certificate helper. -/
noncomputable def moves2Part0254 : MoveTable := (.node moves2Part0126 moves2Part0253)
/-- Generated certificate helper. -/
noncomputable def moves2Part0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0,
    0x1306c, 0x1cb0b4107a62c38864520a6, 0x22aefad0b24ac730b22d320ee85802⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0256 : MoveTable := (.leaf (⟨1, 1, (2, 0,
    0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x8cc27b2eed022099098ea0c8532aaf⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0257 : MoveTable := (.node moves2Part0255 moves2Part0256)
/-- Generated certificate helper. -/
noncomputable def moves2Part0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b, 0x7411101a9655d676bcb56492110c93⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x1cb6452f801a120c473150a, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0260 : MoveTable := (.node moves2Part0258 moves2Part0259)
/-- Generated certificate helper. -/
noncomputable def moves2Part0261 : MoveTable := (.node moves2Part0257 moves2Part0260)
/-- Generated certificate helper. -/
noncomputable def moves2Part0262 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0264 : MoveTable := (.node moves2Part0262 moves2Part0263)
/-- Generated certificate helper. -/
noncomputable def moves2Part0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0267 : MoveTable := (.node moves2Part0265 moves2Part0266)
/-- Generated certificate helper. -/
noncomputable def moves2Part0268 : MoveTable := (.node moves2Part0264 moves2Part0267)
/-- Generated certificate helper. -/
noncomputable def moves2Part0269 : MoveTable := (.node moves2Part0261 moves2Part0268)
/-- Generated certificate helper. -/
noncomputable def moves2Part0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0272 : MoveTable := (.node moves2Part0270 moves2Part0271)
/-- Generated certificate helper. -/
noncomputable def moves2Part0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0274 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0275 : MoveTable := (.node moves2Part0273 moves2Part0274)
/-- Generated certificate helper. -/
noncomputable def moves2Part0276 : MoveTable := (.node moves2Part0272 moves2Part0275)
/-- Generated certificate helper. -/
noncomputable def moves2Part0277 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0279 : MoveTable := (.node moves2Part0277 moves2Part0278)
/-- Generated certificate helper. -/
noncomputable def moves2Part0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0282 : MoveTable := (.node moves2Part0280 moves2Part0281)
/-- Generated certificate helper. -/
noncomputable def moves2Part0283 : MoveTable := (.node moves2Part0279 moves2Part0282)
/-- Generated certificate helper. -/
noncomputable def moves2Part0284 : MoveTable := (.node moves2Part0276 moves2Part0283)
/-- Generated certificate helper. -/
noncomputable def moves2Part0285 : MoveTable := (.node moves2Part0269 moves2Part0284)
/-- Generated certificate helper. -/
noncomputable def moves2Part0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0288 : MoveTable := (.node moves2Part0286 moves2Part0287)
/-- Generated certificate helper. -/
noncomputable def moves2Part0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0291 : MoveTable := (.node moves2Part0289 moves2Part0290)
/-- Generated certificate helper. -/
noncomputable def moves2Part0292 : MoveTable := (.node moves2Part0288 moves2Part0291)
/-- Generated certificate helper. -/
noncomputable def moves2Part0293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0294 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0295 : MoveTable := (.node moves2Part0293 moves2Part0294)
/-- Generated certificate helper. -/
noncomputable def moves2Part0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0298 : MoveTable := (.node moves2Part0296 moves2Part0297)
/-- Generated certificate helper. -/
noncomputable def moves2Part0299 : MoveTable := (.node moves2Part0295 moves2Part0298)
/-- Generated certificate helper. -/
noncomputable def moves2Part0300 : MoveTable := (.node moves2Part0292 moves2Part0299)
/-- Generated certificate helper. -/
noncomputable def moves2Part0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0303 : MoveTable := (.node moves2Part0301 moves2Part0302)
/-- Generated certificate helper. -/
noncomputable def moves2Part0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0305 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0306 : MoveTable := (.node moves2Part0304 moves2Part0305)
/-- Generated certificate helper. -/
noncomputable def moves2Part0307 : MoveTable := (.node moves2Part0303 moves2Part0306)
/-- Generated certificate helper. -/
noncomputable def moves2Part0308 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0309 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0310 : MoveTable := (.node moves2Part0308 moves2Part0309)
/-- Generated certificate helper. -/
noncomputable def moves2Part0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0313 : MoveTable := (.node moves2Part0311 moves2Part0312)
/-- Generated certificate helper. -/
noncomputable def moves2Part0314 : MoveTable := (.node moves2Part0310 moves2Part0313)
/-- Generated certificate helper. -/
noncomputable def moves2Part0315 : MoveTable := (.node moves2Part0307 moves2Part0314)
/-- Generated certificate helper. -/
noncomputable def moves2Part0316 : MoveTable := (.node moves2Part0300 moves2Part0315)
/-- Generated certificate helper. -/
noncomputable def moves2Part0317 : MoveTable := (.node moves2Part0285 moves2Part0316)
/-- Generated certificate helper. -/
noncomputable def moves2Part0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0),
    ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5,
    0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0320 : MoveTable := (.node moves2Part0318 moves2Part0319)
/-- Generated certificate helper. -/
noncomputable def moves2Part0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0, 0x8532182684e982a2b78c0e,
    0xb54277cd885c24233684182372a5ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0322 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0,
    5)), 0x4b, 0, 0xa4634c7424418454b1bdc0, 0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0323 : MoveTable := (.node moves2Part0321 moves2Part0322)
/-- Generated certificate helper. -/
noncomputable def moves2Part0324 : MoveTable := (.node moves2Part0320 moves2Part0323)
/-- Generated certificate helper. -/
noncomputable def moves2Part0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0, 0), (0, -3,
    -4), (0, 4, -3)), 0x72, 0,
    0x230118e3010a17b1686a5ca, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5,
    0, 0), (0, -4, -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0327 : MoveTable := (.node moves2Part0325 moves2Part0326)
/-- Generated certificate helper. -/
noncomputable def moves2Part0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0330 : MoveTable := (.node moves2Part0328 moves2Part0329)
/-- Generated certificate helper. -/
noncomputable def moves2Part0331 : MoveTable := (.node moves2Part0327 moves2Part0330)
/-- Generated certificate helper. -/
noncomputable def moves2Part0332 : MoveTable := (.node moves2Part0324 moves2Part0331)
/-- Generated certificate helper. -/
noncomputable def moves2Part0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0335 : MoveTable := (.node moves2Part0333 moves2Part0334)
/-- Generated certificate helper. -/
noncomputable def moves2Part0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0338 : MoveTable := (.node moves2Part0336 moves2Part0337)
/-- Generated certificate helper. -/
noncomputable def moves2Part0339 : MoveTable := (.node moves2Part0335 moves2Part0338)
/-- Generated certificate helper. -/
noncomputable def moves2Part0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0342 : MoveTable := (.node moves2Part0340 moves2Part0341)
/-- Generated certificate helper. -/
noncomputable def moves2Part0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0345 : MoveTable := (.node moves2Part0343 moves2Part0344)
/-- Generated certificate helper. -/
noncomputable def moves2Part0346 : MoveTable := (.node moves2Part0342 moves2Part0345)
/-- Generated certificate helper. -/
noncomputable def moves2Part0347 : MoveTable := (.node moves2Part0339 moves2Part0346)
/-- Generated certificate helper. -/
noncomputable def moves2Part0348 : MoveTable := (.node moves2Part0332 moves2Part0347)
/-- Generated certificate helper. -/
noncomputable def moves2Part0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0351 : MoveTable := (.node moves2Part0349 moves2Part0350)
/-- Generated certificate helper. -/
noncomputable def moves2Part0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0354 : MoveTable := (.node moves2Part0352 moves2Part0353)
/-- Generated certificate helper. -/
noncomputable def moves2Part0355 : MoveTable := (.node moves2Part0351 moves2Part0354)
/-- Generated certificate helper. -/
noncomputable def moves2Part0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0358 : MoveTable := (.node moves2Part0356 moves2Part0357)
/-- Generated certificate helper. -/
noncomputable def moves2Part0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0361 : MoveTable := (.node moves2Part0359 moves2Part0360)
/-- Generated certificate helper. -/
noncomputable def moves2Part0362 : MoveTable := (.node moves2Part0358 moves2Part0361)
/-- Generated certificate helper. -/
noncomputable def moves2Part0363 : MoveTable := (.node moves2Part0355 moves2Part0362)
/-- Generated certificate helper. -/
noncomputable def moves2Part0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0366 : MoveTable := (.node moves2Part0364 moves2Part0365)
/-- Generated certificate helper. -/
noncomputable def moves2Part0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0369 : MoveTable := (.node moves2Part0367 moves2Part0368)
/-- Generated certificate helper. -/
noncomputable def moves2Part0370 : MoveTable := (.node moves2Part0366 moves2Part0369)
/-- Generated certificate helper. -/
noncomputable def moves2Part0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0373 : MoveTable := (.node moves2Part0371 moves2Part0372)
/-- Generated certificate helper. -/
noncomputable def moves2Part0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0376 : MoveTable := (.node moves2Part0374 moves2Part0375)
/-- Generated certificate helper. -/
noncomputable def moves2Part0377 : MoveTable := (.node moves2Part0373 moves2Part0376)
/-- Generated certificate helper. -/
noncomputable def moves2Part0378 : MoveTable := (.node moves2Part0370 moves2Part0377)
/-- Generated certificate helper. -/
noncomputable def moves2Part0379 : MoveTable := (.node moves2Part0363 moves2Part0378)
/-- Generated certificate helper. -/
noncomputable def moves2Part0380 : MoveTable := (.node moves2Part0348 moves2Part0379)
/-- Generated certificate helper. -/
noncomputable def moves2Part0381 : MoveTable := (.node moves2Part0317 moves2Part0380)
/-- Generated certificate helper. -/
noncomputable def moves2Part0382 : MoveTable := (.leaf (⟨4, 3, (9,
    0, 0), ((-15, -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1ca2fa196850033b95966b8503a6a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0383 : MoveTable := (.leaf (⟨4, 3, (9, 0, 0), ((-15, 0, -8), (8, 0,
    -15), (0,
    17, 0)), 0x63, 0xa8c5, 0, 0x4c08eab4e2b15979802a33d1258e91⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0384 : MoveTable := (.node moves2Part0382 moves2Part0383)
/-- Generated certificate helper. -/
noncomputable def moves2Part0385 : MoveTable := (.leaf (⟨4, 3, (8, 0,
    0), ((15, 0, -8), (-8, 0, -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x11db571209bb0b6504138d06b921e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0386 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, -8, 0), (-8, -15,
    0), (0,
    0, 17)), 0xe1, 0x11163, 0, 0x42cd47c6439840ab30b725527809cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0387 : MoveTable := (.node moves2Part0385 moves2Part0386)
/-- Generated certificate helper. -/
noncomputable def moves2Part0388 : MoveTable := (.node moves2Part0384 moves2Part0387)
/-- Generated certificate helper. -/
noncomputable def moves2Part0389 : MoveTable := (.leaf (⟨11, 4,
    (1, 0, 0), ((1, 12, 12), (12, 8, -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x5118f9a611a08f505e466a0762b82b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0390 : MoveTable := (.leaf (⟨1, 5, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (-12,
    9, 8)), 0x1b, 0x19aa0, 0, 0xbb668a816e242c188c5431caf52592⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0391 : MoveTable := (.node moves2Part0389 moves2Part0390)
/-- Generated certificate helper. -/
noncomputable def moves2Part0392 : MoveTable := (.leaf (⟨1, 6, (1, 0,
    0), ((1, -12, 12), (-12, 8, 9), (12, 9, 8)), 0x1b, 0x270d, 0,
    0x6a0f25d1d0346e399496abd4960801⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0393 : MoveTable := (.leaf (⟨11, 4, (16, 0, 0), ((-1, 12, 12), (-12,
    8, -9),
    (-12, -9, 8)), 0xe4, 0x1306c, 0, 0x8c1337b08aa9c5434ae0585c5b0d0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0394 : MoveTable := (.node moves2Part0392 moves2Part0393)
/-- Generated certificate helper. -/
noncomputable def moves2Part0395 : MoveTable := (.node moves2Part0391 moves2Part0394)
/-- Generated certificate helper. -/
noncomputable def moves2Part0396 : MoveTable := (.node moves2Part0388 moves2Part0395)
/-- Generated certificate helper. -/
noncomputable def moves2Part0397 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (12, 1, 12)), 0x36, 0x19aa0, 0,
    0x321d32a92db9003788f18056c95696⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0398 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, -12, 8), (12, 1,
    -12), (8,
    12, 9)), 0xc6, 0x2959, 0, 0x310e062cb390d17ac4566a60e5068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0399 : MoveTable := (.node moves2Part0397 moves2Part0398)
/-- Generated certificate helper. -/
noncomputable def moves2Part0400 : MoveTable := (.leaf (⟨10, 13, (2, 0,
    0), ((9, -8, -12), (8, -9, 12), (12, 12, 1)), 0x1e, 0xb544, 0,
    0xab2c1a424b888ef1901754da8498ae⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0401 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1),
    (-8, 9, 12)), 0x87, 0x10665, 0, 0x829b44bdc1a8a36920773b0c524c0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0402 : MoveTable := (.node moves2Part0400 moves2Part0401)
/-- Generated certificate helper. -/
noncomputable def moves2Part0403 : MoveTable := (.node moves2Part0399 moves2Part0402)
/-- Generated certificate helper. -/
noncomputable def moves2Part0404 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2, 0x10b0b, 0,
    0xb9e9a3550b4455b8d125826429987⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0405 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -8, -12), (-8,
    -9, 12),
    (-12, 12, 1)), 0xb4, 0xb82a, 0, 0x5ca140d99579c51b8083714c94366a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0406 : MoveTable := (.node moves2Part0404 moves2Part0405)
/-- Generated certificate helper. -/
noncomputable def moves2Part0407 : MoveTable := (.leaf (⟨2, 15,
    (15, 0, 0), ((-9, -12, 8), (-12, 1, -12), (-8, 12, 9)), 0x93, 0x22ec, 0,
    0x9956c01c86ba072b0a357d02a7412d⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0408 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9),
    (-12, 1, 12)), 0x9c, 0x19115, 0, 0x6a5459b9061809789c4fb52b262c30⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0409 : MoveTable := (.node moves2Part0407 moves2Part0408)
/-- Generated certificate helper. -/
noncomputable def moves2Part0410 : MoveTable := (.node moves2Part0406 moves2Part0409)
/-- Generated certificate helper. -/
noncomputable def moves2Part0411 : MoveTable := (.node moves2Part0403 moves2Part0410)
/-- Generated certificate helper. -/
noncomputable def moves2Part0412 : MoveTable := (.node moves2Part0396 moves2Part0411)
/-- Generated certificate helper. -/
noncomputable def moves2Part0413 : MoveTable := (.leaf (⟨0, 17, (0, 2, 0), ((-17, 0, 0), (0, -8,
    15), (0, -15, -8)), 0xe4, 0x2c053, 0,
    0x610ed7006f9de14104c5b2d32aa911⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0414 : MoveTable := (.leaf (⟨0, 17, (0, 8, 0), ((-17, 0, 0), (0, 15,
    -8), (0,
    -8, -15)), 0xd8, 0x2521a, 0, 0x54a2b45aa9284c2a5e13035e41b1c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0415 : MoveTable := (.node moves2Part0413 moves2Part0414)
/-- Generated certificate helper. -/
noncomputable def moves2Part0416 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0417 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0418 : MoveTable := (.node moves2Part0416 moves2Part0417)
/-- Generated certificate helper. -/
noncomputable def moves2Part0419 : MoveTable := (.node moves2Part0415 moves2Part0418)
/-- Generated certificate helper. -/
noncomputable def moves2Part0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0422 : MoveTable := (.node moves2Part0420 moves2Part0421)
/-- Generated certificate helper. -/
noncomputable def moves2Part0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0424 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0425 : MoveTable := (.node moves2Part0423 moves2Part0424)
/-- Generated certificate helper. -/
noncomputable def moves2Part0426 : MoveTable := (.node moves2Part0422 moves2Part0425)
/-- Generated certificate helper. -/
noncomputable def moves2Part0427 : MoveTable := (.node moves2Part0419 moves2Part0426)
/-- Generated certificate helper. -/
noncomputable def moves2Part0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0429 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0430 : MoveTable := (.node moves2Part0428 moves2Part0429)
/-- Generated certificate helper. -/
noncomputable def moves2Part0431 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0433 : MoveTable := (.node moves2Part0431 moves2Part0432)
/-- Generated certificate helper. -/
noncomputable def moves2Part0434 : MoveTable := (.node moves2Part0430 moves2Part0433)
/-- Generated certificate helper. -/
noncomputable def moves2Part0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0437 : MoveTable := (.node moves2Part0435 moves2Part0436)
/-- Generated certificate helper. -/
noncomputable def moves2Part0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0440 : MoveTable := (.node moves2Part0438 moves2Part0439)
/-- Generated certificate helper. -/
noncomputable def moves2Part0441 : MoveTable := (.node moves2Part0437 moves2Part0440)
/-- Generated certificate helper. -/
noncomputable def moves2Part0442 : MoveTable := (.node moves2Part0434 moves2Part0441)
/-- Generated certificate helper. -/
noncomputable def moves2Part0443 : MoveTable := (.node moves2Part0427 moves2Part0442)
/-- Generated certificate helper. -/
noncomputable def moves2Part0444 : MoveTable := (.node moves2Part0412 moves2Part0443)
/-- Generated certificate helper. -/
noncomputable def moves2Part0445 : MoveTable := (.leaf (⟨5, 2, (15, 0, 0), ((-3, 22, 6), (18, 6,
    -13), (14, -3, 18)),
    0x87, 0x1422b, 0x1864362a2140e11c6f8052b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0446 : MoveTable := (.leaf (⟨11, 4, (8, 0, 0), ((3, -14, 18), (6,
    18, 13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0x1220b4665b1f171d102a880, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0447 : MoveTable := (.node moves2Part0445 moves2Part0446)
/-- Generated certificate helper. -/
noncomputable def moves2Part0448 : MoveTable := (.leaf (⟨9, 17,
    (8, 0, 0), ((3, -18, -14), (22, 6, -3), (-6, 13, -18)), 0x9c, 0xd702,
    0x160339101a8292458d3944f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0449 : MoveTable := (.leaf (⟨4, 20, (15, 0, 0), ((-3, 6, -22), (18,
    -13, -6),
    (-14, -18, -3)), 0x39, 0xd0d4, 0x1a72c0097b08b185c612a28, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0450 : MoveTable := (.node moves2Part0448 moves2Part0449)
/-- Generated certificate helper. -/
noncomputable def moves2Part0451 : MoveTable := (.node moves2Part0447 moves2Part0450)
/-- Generated certificate helper. -/
noncomputable def moves2Part0452 : MoveTable := (.leaf (⟨4, 20,
    (8, 0, 0), ((3, 6, -22), (-18, -13, -6), (14, -18, -3)), 0x6c, 0xd898,
    0x1a75918f482053382344542, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0453 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -18, -14), (-22,
    6, -3), (6,
    13, -18)), 0x36, 0xd423, 0x16048543821c66b224788a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0454 : MoveTable := (.node moves2Part0452 moves2Part0453)
/-- Generated certificate helper. -/
noncomputable def moves2Part0455 : MoveTable := (.leaf (⟨11, 4, (15, 0, 0),
    ((-3, -14, 18), (-6, 18, 13), (22, 3, 6)), 0x78, 0x1c445, 0x1228bd8b30da1820ee01145, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0456 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14, -3, 18)), 0xd2, 0x14741,
    0x186700a4545a878ce25a430, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0457 : MoveTable := (.node moves2Part0455 moves2Part0456)
/-- Generated certificate helper. -/
noncomputable def moves2Part0458 : MoveTable := (.node moves2Part0454 moves2Part0457)
/-- Generated certificate helper. -/
noncomputable def moves2Part0459 : MoveTable := (.node moves2Part0451 moves2Part0458)
/-- Generated certificate helper. -/
noncomputable def moves2Part0460 : MoveTable := (.leaf (⟨6, 13, (16, 0, 0), ((13, -18,
    -6), (18, 14, -3), (-6, 3, -22)), 0x1b, 0x210ea, 0x680c446795a7601ca22d30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0461 : MoveTable := (.leaf (⟨9,
    10, (16, 0, 0), ((13, -6, 18), (6, 22, 3), (-18, 3, 14)), 0xb1, 0x2b214,
    0x2d50103240a6639e24c4eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0462 : MoveTable := (.node moves2Part0460 moves2Part0461)
/-- Generated certificate helper. -/
noncomputable def moves2Part0463 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, -6, 18), (-6,
    22, 3),
    (18, 3, 14)), 0x4e, 0x2b881, 0x2d316041a00a13dcc59e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0464 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13,
    -18, -6), (-18, 14, -3), (6, 3, -22)), 0xe4, 0x21558, 0x683b4af30a215380c82564, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0465 : MoveTable := (.node moves2Part0463 moves2Part0464)
/-- Generated certificate helper. -/
noncomputable def moves2Part0466 : MoveTable := (.node moves2Part0462 moves2Part0465)
/-- Generated certificate helper. -/
noncomputable def moves2Part0467 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -6, -18), (-18,
    -3, 14), (6, -22, 3)), 0xd8, 0xca83,
    0x103298f1685e2501cc4c08b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0468 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, 18, -6), (6, 3,
    22), (-18,
    14, 3)), 0x8d, 0x1d062, 0x1a1411450187063dc28a567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0469 : MoveTable := (.node moves2Part0467 moves2Part0468)
/-- Generated certificate helper. -/
noncomputable def moves2Part0470 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0),
    ((-13, 18, -6), (-6, 3, 22), (18, 14, 3)), 0x72, 0x1d508, 0x1a180cc02a888139ec3ad31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0471 : MoveTable := (.leaf (⟨6, 13, (16, 0, 0), ((13, -6, -18), (18,
    -3, 14), (-6, -22, 3)), 0x27, 0xc615,
    0x10313c2d89cc56380a59209, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0472 : MoveTable := (.node moves2Part0470 moves2Part0471)
/-- Generated certificate helper. -/
noncomputable def moves2Part0473 : MoveTable := (.node moves2Part0469 moves2Part0472)
/-- Generated certificate helper. -/
noncomputable def moves2Part0474 : MoveTable := (.node moves2Part0466 moves2Part0473)
/-- Generated certificate helper. -/
noncomputable def moves2Part0475 : MoveTable := (.node moves2Part0459 moves2Part0474)
/-- Generated certificate helper. -/
noncomputable def moves2Part0476 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0),
    ((-3, -14, -18), (-22, -3, 6), (6, -18, 13)), 0x1e, 0x2909c, 0xb5412e098686c58413ce5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0477 : MoveTable := (.leaf (⟨4, 20, (15, 0, 0), ((-3, -22, 6), (18,
    -6, -13), (-14, -3, -18)), 0x2d, 0x29622,
    0xed03ca482d2c1b82650911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0478 : MoveTable := (.node moves2Part0476 moves2Part0477)
/-- Generated certificate helper. -/
noncomputable def moves2Part0479 : MoveTable := (.leaf (⟨5, 23, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3),
    (-18, -13, 6)), 0xc9, 0x2b881, 0xa93216f0a89069c4363a20, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0480 : MoveTable := (.leaf (⟨11, 22, (8, 0, 0), ((3,
    18, -14), (-22, 6, 3), (6, 13, 18)), 0x36, 0x2a318, 0x6c1380d7c0a95a8f141824, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0481 : MoveTable := (.node moves2Part0479 moves2Part0480)
/-- Generated certificate helper. -/
noncomputable def moves2Part0482 : MoveTable := (.node moves2Part0478 moves2Part0481)
/-- Generated certificate helper. -/
noncomputable def moves2Part0483 : MoveTable := (.leaf (⟨11, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0x6c4960f681c289d4b204c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0484 : MoveTable := (.leaf (⟨5, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18,
    -13, 6)), 0x63, 0x2b214, 0xa9811417ad06188ed045cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0485 : MoveTable := (.node moves2Part0483 moves2Part0484)
/-- Generated certificate helper. -/
noncomputable def moves2Part0486 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0),
    ((3, -22, 6), (-18, -6, -13), (14, -3, -18)), 0x78, 0x29503, 0xed62570215e0305c38a04a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0487 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -14, -18), (22,
    -3, 6), (-6, -18, 13)), 0xb4, 0x298d0,
    0xb40cc17260a2322d29de2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0488 : MoveTable := (.node moves2Part0486 moves2Part0487)
/-- Generated certificate helper. -/
noncomputable def moves2Part0489 : MoveTable := (.node moves2Part0485 moves2Part0488)
/-- Generated certificate helper. -/
noncomputable def moves2Part0490 : MoveTable := (.node moves2Part0482 moves2Part0489)
/-- Generated certificate helper. -/
noncomputable def moves2Part0491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0492 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0493 : MoveTable := (.node moves2Part0491 moves2Part0492)
/-- Generated certificate helper. -/
noncomputable def moves2Part0494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0495 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0496 : MoveTable := (.node moves2Part0494 moves2Part0495)
/-- Generated certificate helper. -/
noncomputable def moves2Part0497 : MoveTable := (.node moves2Part0493 moves2Part0496)
/-- Generated certificate helper. -/
noncomputable def moves2Part0498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0499 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0500 : MoveTable := (.node moves2Part0498 moves2Part0499)
/-- Generated certificate helper. -/
noncomputable def moves2Part0501 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0503 : MoveTable := (.node moves2Part0501 moves2Part0502)
/-- Generated certificate helper. -/
noncomputable def moves2Part0504 : MoveTable := (.node moves2Part0500 moves2Part0503)
/-- Generated certificate helper. -/
noncomputable def moves2Part0505 : MoveTable := (.node moves2Part0497 moves2Part0504)
/-- Generated certificate helper. -/
noncomputable def moves2Part0506 : MoveTable := (.node moves2Part0490 moves2Part0505)
/-- Generated certificate helper. -/
noncomputable def moves2Part0507 : MoveTable := (.node moves2Part0475 moves2Part0506)
/-- Generated certificate helper. -/
noncomputable def moves2Part0508 : MoveTable := (.node moves2Part0444 moves2Part0507)
/-- Generated certificate helper. -/
noncomputable def moves2Part0509 : MoveTable := (.node moves2Part0381 moves2Part0508)
/-- Generated certificate helper. -/
noncomputable def moves2Part0510 : MoveTable := (.node moves2Part0254 moves2Part0509)
/-- Generated certificate helper. -/
noncomputable def moves2Part0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0512 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x16e686004bd9111c8351506,
    0xa163b8c88b42c1cd2b2cab4bbc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0513 : MoveTable := (.node moves2Part0511 moves2Part0512)
/-- Generated certificate helper. -/
noncomputable def moves2Part0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2),
    (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af, 0x64d3518a12451447b8d66c56509c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0515 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x1cb6452f801a120c473150a, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0516 : MoveTable := (.node moves2Part0514 moves2Part0515)
/-- Generated certificate helper. -/
noncomputable def moves2Part0517 : MoveTable := (.node moves2Part0513 moves2Part0516)
/-- Generated certificate helper. -/
noncomputable def moves2Part0518 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0520 : MoveTable := (.node moves2Part0518 moves2Part0519)
/-- Generated certificate helper. -/
noncomputable def moves2Part0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0523 : MoveTable := (.node moves2Part0521 moves2Part0522)
/-- Generated certificate helper. -/
noncomputable def moves2Part0524 : MoveTable := (.node moves2Part0520 moves2Part0523)
/-- Generated certificate helper. -/
noncomputable def moves2Part0525 : MoveTable := (.node moves2Part0517 moves2Part0524)
/-- Generated certificate helper. -/
noncomputable def moves2Part0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0528 : MoveTable := (.node moves2Part0526 moves2Part0527)
/-- Generated certificate helper. -/
noncomputable def moves2Part0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0530 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0531 : MoveTable := (.node moves2Part0529 moves2Part0530)
/-- Generated certificate helper. -/
noncomputable def moves2Part0532 : MoveTable := (.node moves2Part0528 moves2Part0531)
/-- Generated certificate helper. -/
noncomputable def moves2Part0533 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0535 : MoveTable := (.node moves2Part0533 moves2Part0534)
/-- Generated certificate helper. -/
noncomputable def moves2Part0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0538 : MoveTable := (.node moves2Part0536 moves2Part0537)
/-- Generated certificate helper. -/
noncomputable def moves2Part0539 : MoveTable := (.node moves2Part0535 moves2Part0538)
/-- Generated certificate helper. -/
noncomputable def moves2Part0540 : MoveTable := (.node moves2Part0532 moves2Part0539)
/-- Generated certificate helper. -/
noncomputable def moves2Part0541 : MoveTable := (.node moves2Part0525 moves2Part0540)
/-- Generated certificate helper. -/
noncomputable def moves2Part0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0544 : MoveTable := (.node moves2Part0542 moves2Part0543)
/-- Generated certificate helper. -/
noncomputable def moves2Part0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0547 : MoveTable := (.node moves2Part0545 moves2Part0546)
/-- Generated certificate helper. -/
noncomputable def moves2Part0548 : MoveTable := (.node moves2Part0544 moves2Part0547)
/-- Generated certificate helper. -/
noncomputable def moves2Part0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0550 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0551 : MoveTable := (.node moves2Part0549 moves2Part0550)
/-- Generated certificate helper. -/
noncomputable def moves2Part0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0554 : MoveTable := (.node moves2Part0552 moves2Part0553)
/-- Generated certificate helper. -/
noncomputable def moves2Part0555 : MoveTable := (.node moves2Part0551 moves2Part0554)
/-- Generated certificate helper. -/
noncomputable def moves2Part0556 : MoveTable := (.node moves2Part0548 moves2Part0555)
/-- Generated certificate helper. -/
noncomputable def moves2Part0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0559 : MoveTable := (.node moves2Part0557 moves2Part0558)
/-- Generated certificate helper. -/
noncomputable def moves2Part0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0562 : MoveTable := (.node moves2Part0560 moves2Part0561)
/-- Generated certificate helper. -/
noncomputable def moves2Part0563 : MoveTable := (.node moves2Part0559 moves2Part0562)
/-- Generated certificate helper. -/
noncomputable def moves2Part0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0565 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0566 : MoveTable := (.node moves2Part0564 moves2Part0565)
/-- Generated certificate helper. -/
noncomputable def moves2Part0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0569 : MoveTable := (.node moves2Part0567 moves2Part0568)
/-- Generated certificate helper. -/
noncomputable def moves2Part0570 : MoveTable := (.node moves2Part0566 moves2Part0569)
/-- Generated certificate helper. -/
noncomputable def moves2Part0571 : MoveTable := (.node moves2Part0563 moves2Part0570)
/-- Generated certificate helper. -/
noncomputable def moves2Part0572 : MoveTable := (.node moves2Part0556 moves2Part0571)
/-- Generated certificate helper. -/
noncomputable def moves2Part0573 : MoveTable := (.node moves2Part0541 moves2Part0572)
/-- Generated certificate helper. -/
noncomputable def moves2Part0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0,
    3)), 0x39, 0, 0xe559068039a64c1f16082a, 0x620cbad0e38004f885536a5d729256⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0576 : MoveTable := (.node moves2Part0574 moves2Part0575)
/-- Generated certificate helper. -/
noncomputable def moves2Part0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0, 0xc43b1e048caa83a285882d,
    0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0578 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (4, 3,
    0)), 0x2d, 0, 0x867a4e562803845c812da1, 0x44d64780323b2e5352c980d51755a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0579 : MoveTable := (.node moves2Part0577 moves2Part0578)
/-- Generated certificate helper. -/
noncomputable def moves2Part0580 : MoveTable := (.node moves2Part0576 moves2Part0579)
/-- Generated certificate helper. -/
noncomputable def moves2Part0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x211110a0198e14a9ae5bd0c, 0xbad53a25106b1eeb56511100609c65⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5,
    0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b,
    0x208c0384a3ada32635cf5de6a4d208⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0583 : MoveTable := (.node moves2Part0581 moves2Part0582)
/-- Generated certificate helper. -/
noncomputable def moves2Part0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0586 : MoveTable := (.node moves2Part0584 moves2Part0585)
/-- Generated certificate helper. -/
noncomputable def moves2Part0587 : MoveTable := (.node moves2Part0583 moves2Part0586)
/-- Generated certificate helper. -/
noncomputable def moves2Part0588 : MoveTable := (.node moves2Part0580 moves2Part0587)
/-- Generated certificate helper. -/
noncomputable def moves2Part0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0591 : MoveTable := (.node moves2Part0589 moves2Part0590)
/-- Generated certificate helper. -/
noncomputable def moves2Part0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0594 : MoveTable := (.node moves2Part0592 moves2Part0593)
/-- Generated certificate helper. -/
noncomputable def moves2Part0595 : MoveTable := (.node moves2Part0591 moves2Part0594)
/-- Generated certificate helper. -/
noncomputable def moves2Part0596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0598 : MoveTable := (.node moves2Part0596 moves2Part0597)
/-- Generated certificate helper. -/
noncomputable def moves2Part0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0601 : MoveTable := (.node moves2Part0599 moves2Part0600)
/-- Generated certificate helper. -/
noncomputable def moves2Part0602 : MoveTable := (.node moves2Part0598 moves2Part0601)
/-- Generated certificate helper. -/
noncomputable def moves2Part0603 : MoveTable := (.node moves2Part0595 moves2Part0602)
/-- Generated certificate helper. -/
noncomputable def moves2Part0604 : MoveTable := (.node moves2Part0588 moves2Part0603)
/-- Generated certificate helper. -/
noncomputable def moves2Part0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0607 : MoveTable := (.node moves2Part0605 moves2Part0606)
/-- Generated certificate helper. -/
noncomputable def moves2Part0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0610 : MoveTable := (.node moves2Part0608 moves2Part0609)
/-- Generated certificate helper. -/
noncomputable def moves2Part0611 : MoveTable := (.node moves2Part0607 moves2Part0610)
/-- Generated certificate helper. -/
noncomputable def moves2Part0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0613 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0614 : MoveTable := (.node moves2Part0612 moves2Part0613)
/-- Generated certificate helper. -/
noncomputable def moves2Part0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0617 : MoveTable := (.node moves2Part0615 moves2Part0616)
/-- Generated certificate helper. -/
noncomputable def moves2Part0618 : MoveTable := (.node moves2Part0614 moves2Part0617)
/-- Generated certificate helper. -/
noncomputable def moves2Part0619 : MoveTable := (.node moves2Part0611 moves2Part0618)
/-- Generated certificate helper. -/
noncomputable def moves2Part0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0622 : MoveTable := (.node moves2Part0620 moves2Part0621)
/-- Generated certificate helper. -/
noncomputable def moves2Part0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0625 : MoveTable := (.node moves2Part0623 moves2Part0624)
/-- Generated certificate helper. -/
noncomputable def moves2Part0626 : MoveTable := (.node moves2Part0622 moves2Part0625)
/-- Generated certificate helper. -/
noncomputable def moves2Part0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0628 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0629 : MoveTable := (.node moves2Part0627 moves2Part0628)
/-- Generated certificate helper. -/
noncomputable def moves2Part0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0632 : MoveTable := (.node moves2Part0630 moves2Part0631)
/-- Generated certificate helper. -/
noncomputable def moves2Part0633 : MoveTable := (.node moves2Part0629 moves2Part0632)
/-- Generated certificate helper. -/
noncomputable def moves2Part0634 : MoveTable := (.node moves2Part0626 moves2Part0633)
/-- Generated certificate helper. -/
noncomputable def moves2Part0635 : MoveTable := (.node moves2Part0619 moves2Part0634)
/-- Generated certificate helper. -/
noncomputable def moves2Part0636 : MoveTable := (.node moves2Part0604 moves2Part0635)
/-- Generated certificate helper. -/
noncomputable def moves2Part0637 : MoveTable := (.node moves2Part0573 moves2Part0636)
/-- Generated certificate helper. -/
noncomputable def moves2Part0638 : MoveTable := (.leaf (⟨7, 2, (9,
    0, 0), ((-15, -8, 0), (0, 0, 17), (8, -15, 0)), 0x87, 0x18561, 0,
    0x89c683518f75661141644aae593416⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0639 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((15, 0, 8), (0, -17,
    0), (8, 0,
    -15)), 0xc6, 0x3855, 0, 0x5cc0cb3c81919b4b8ca81393151e15⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0640 : MoveTable := (.node moves2Part0638 moves2Part0639)
/-- Generated certificate helper. -/
noncomputable def moves2Part0641 : MoveTable := (.leaf (⟨8, 2, (8, 0, 0),
    ((15, 0, -8), (0, -17, 0), (-8, 0, -15)), 0x6c, 0x18a54, 0,
    0x30d9179e889b8355889095c09b29a5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0642 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (8,
    15, 0)), 0x78, 0x3362, 0, 0x524b76cac08088bab8333c503a19ec⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0643 : MoveTable := (.node moves2Part0641 moves2Part0642)
/-- Generated certificate helper. -/
noncomputable def moves2Part0644 : MoveTable := (.node moves2Part0640 moves2Part0643)
/-- Generated certificate helper. -/
noncomputable def moves2Part0645 : MoveTable := (.leaf (⟨7, 6,
    (16, 0, 0), ((-1, -12, -12), (12, 8, -9), (-12, 9, -8)), 0xb1, 0x10b0b, 0,
    0x7d52a130202cec48987743647a2e0e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0646 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9),
    (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x83a8b91d0d1de26b10b30804c4a9f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0647 : MoveTable := (.node moves2Part0645 moves2Part0646)
/-- Generated certificate helper. -/
noncomputable def moves2Part0648 : MoveTable := (.leaf (⟨7, 6, (16,
    0, 0), ((-1, 12, -12), (12, -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x6a0f25d1d0346e399496abd4960801⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0649 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9),
    (-12, -9, 8)), 0x4e, 0x10665, 0, 0x582526af25a65b8cd1741743c9a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0650 : MoveTable := (.node moves2Part0648 moves2Part0649)
/-- Generated certificate helper. -/
noncomputable def moves2Part0651 : MoveTable := (.node moves2Part0647 moves2Part0650)
/-- Generated certificate helper. -/
noncomputable def moves2Part0652 : MoveTable := (.node moves2Part0644 moves2Part0651)
/-- Generated certificate helper. -/
noncomputable def moves2Part0653 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, -12, -8), (-12, -1,
    -12), (-8, -12, 9)), 0xc6, 0xb82a, 0,
    0x9b126bb5ca2c6565c2a4151e801c23⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0654 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, 12, -8), (8, 12,
    9),
    (-12, -1, 12)), 0x63, 0x8953, 0, 0x29c6472430b01538c8d56228f58aed⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0655 : MoveTable := (.node moves2Part0653 moves2Part0654)
/-- Generated certificate helper. -/
noncomputable def moves2Part0656 : MoveTable := (.leaf (⟨2, 12,
    (2, 0, 0), ((9, -8, -12), (8, -9, 12), (-12, -12, -1)), 0x4b, 0x13305, 0,
    0x1a8171188d3d229acac16156e7c268⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0657 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12),
    (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x1354172d343c083032c5aa27789a4f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0658 : MoveTable := (.node moves2Part0656 moves2Part0657)
/-- Generated certificate helper. -/
noncomputable def moves2Part0659 : MoveTable := (.node moves2Part0655 moves2Part0658)
/-- Generated certificate helper. -/
noncomputable def moves2Part0660 : MoveTable := (.leaf (⟨2, 10, (2, 0, 0), ((9, 8, -12), (-8, -9,
    -12), (-12, 12, -1)), 0x1e, 0x2959, 0,
    0xa256e0a9a2192072d9807c8d1bcd15⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0661 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12),
    (-12, 12, 1)), 0x4b, 0x108e9, 0, 0x456f3345f2600b681c646882a5ba89⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0662 : MoveTable := (.node moves2Part0660 moves2Part0661)
/-- Generated certificate helper. -/
noncomputable def moves2Part0663 : MoveTable := (.leaf (⟨7, 8,
    (2, 0, 0), ((9, 12, -8), (-12, 1, -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0xa090f3806182c95896d264cc96dd4e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0664 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12, 9),
    (-12, 1, 12)), 0x36, 0x1754, 0, 0x431f412db7946a605a6a394834ba01⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0665 : MoveTable := (.node moves2Part0663 moves2Part0664)
/-- Generated certificate helper. -/
noncomputable def moves2Part0666 : MoveTable := (.node moves2Part0662 moves2Part0665)
/-- Generated certificate helper. -/
noncomputable def moves2Part0667 : MoveTable := (.node moves2Part0659 moves2Part0666)
/-- Generated certificate helper. -/
noncomputable def moves2Part0668 : MoveTable := (.node moves2Part0652 moves2Part0667)
/-- Generated certificate helper. -/
noncomputable def moves2Part0669 : MoveTable := (.leaf (⟨3, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)), 0x4e, 0x25650, 0,
    0x4d6c85c64a118259c2f43b98323da0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0670 : MoveTable := (.leaf (⟨3, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    15), (0,
    -15, 8)), 0xe4, 0x2c053, 0, 0x71c6c7900d84e97308a1aa5168ad52⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0671 : MoveTable := (.node moves2Part0669 moves2Part0670)
/-- Generated certificate helper. -/
noncomputable def moves2Part0672 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0673 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0674 : MoveTable := (.node moves2Part0672 moves2Part0673)
/-- Generated certificate helper. -/
noncomputable def moves2Part0675 : MoveTable := (.node moves2Part0671 moves2Part0674)
/-- Generated certificate helper. -/
noncomputable def moves2Part0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0678 : MoveTable := (.node moves2Part0676 moves2Part0677)
/-- Generated certificate helper. -/
noncomputable def moves2Part0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0680 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0681 : MoveTable := (.node moves2Part0679 moves2Part0680)
/-- Generated certificate helper. -/
noncomputable def moves2Part0682 : MoveTable := (.node moves2Part0678 moves2Part0681)
/-- Generated certificate helper. -/
noncomputable def moves2Part0683 : MoveTable := (.node moves2Part0675 moves2Part0682)
/-- Generated certificate helper. -/
noncomputable def moves2Part0684 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0685 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0686 : MoveTable := (.node moves2Part0684 moves2Part0685)
/-- Generated certificate helper. -/
noncomputable def moves2Part0687 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0689 : MoveTable := (.node moves2Part0687 moves2Part0688)
/-- Generated certificate helper. -/
noncomputable def moves2Part0690 : MoveTable := (.node moves2Part0686 moves2Part0689)
/-- Generated certificate helper. -/
noncomputable def moves2Part0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0693 : MoveTable := (.node moves2Part0691 moves2Part0692)
/-- Generated certificate helper. -/
noncomputable def moves2Part0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0696 : MoveTable := (.node moves2Part0694 moves2Part0695)
/-- Generated certificate helper. -/
noncomputable def moves2Part0697 : MoveTable := (.node moves2Part0693 moves2Part0696)
/-- Generated certificate helper. -/
noncomputable def moves2Part0698 : MoveTable := (.node moves2Part0690 moves2Part0697)
/-- Generated certificate helper. -/
noncomputable def moves2Part0699 : MoveTable := (.node moves2Part0683 moves2Part0698)
/-- Generated certificate helper. -/
noncomputable def moves2Part0700 : MoveTable := (.node moves2Part0668 moves2Part0699)
/-- Generated certificate helper. -/
noncomputable def moves2Part0701 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0), ((-3, 22, 6), (18, 6,
    -13), (14, -3, 18)),
    0x87, 0x1422b, 0x1864362a2140e11c6f8052b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0702 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, -14, 18), (6,
    18, 13), (22, -3, -6)), 0x78, 0x1d811, 0x10113067535d07993122ca0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0703 : MoveTable := (.node moves2Part0701 moves2Part0702)
/-- Generated certificate helper. -/
noncomputable def moves2Part0704 : MoveTable := (.leaf (⟨10, 7,
    (8, 0, 0), ((3, -18, -14), (22, 6, -3), (6, -13, 18)), 0xc9, 0x14741,
    0x1403bd311ac482c1ac3102e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0705 : MoveTable := (.leaf (⟨6, 5, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (14,
    18, 3)), 0x93, 0xc615, 0x1653c46f4a8cd005041320e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0706 : MoveTable := (.node moves2Part0704 moves2Part0705)
/-- Generated certificate helper. -/
noncomputable def moves2Part0707 : MoveTable := (.node moves2Part0703 moves2Part0706)
/-- Generated certificate helper. -/
noncomputable def moves2Part0708 : MoveTable := (.leaf (⟨7, 5, (8, 0,
    0), ((3, 6, -22), (18, 13, 6), (14, -18, -3)), 0xc6, 0xca83, 0x1656994978e272202074182, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0709 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, 18, 14), (-22, 6,
    -3), (-6, -13, 18)), 0x9c, 0xc4e8,
    0x1a3785808b9045aa06488e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0710 : MoveTable := (.node moves2Part0708 moves2Part0709)
/-- Generated certificate helper. -/
noncomputable def moves2Part0711 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (-22, -3, -6)), 0x78, 0x1c445, 0x1228bd8b30da1820ee01145, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0712 : MoveTable := (.leaf (⟨3, 2, (15, 0,
    0), ((-3, -22, -6), (18, -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0x186700a4545a878ce25a430,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0713 : MoveTable := (.node moves2Part0711 moves2Part0712)
/-- Generated certificate helper. -/
noncomputable def moves2Part0714 : MoveTable := (.node moves2Part0710 moves2Part0713)
/-- Generated certificate helper. -/
noncomputable def moves2Part0715 : MoveTable := (.node moves2Part0707 moves2Part0714)
/-- Generated certificate helper. -/
noncomputable def moves2Part0716 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3,
    -22)), 0x4e, 0x2a0e1, 0x691402771186681eb2a911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0717 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13, -6,
    18), (-18, 3, 14), (6, 22, 3)), 0x72, 0x2205d, 0xf40542244c54ada3640ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0718 : MoveTable := (.node moves2Part0716 moves2Part0717)
/-- Generated certificate helper. -/
noncomputable def moves2Part0719 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0), ((13, 6, -18), (-6, 22,
    3), (18, 3, 14)), 0xb1, 0x2885a,
    0x4a29a0703c6d0a12b6122e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0720 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, -18, -6), (18,
    -14, 3), (-6,
    -3, 22)), 0x1b, 0x22343, 0xf228c8286226a46b83987, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0721 : MoveTable := (.node moves2Part0719 moves2Part0720)
/-- Generated certificate helper. -/
noncomputable def moves2Part0722 : MoveTable := (.node moves2Part0718 moves2Part0721)
/-- Generated certificate helper. -/
noncomputable def moves2Part0723 : MoveTable := (.leaf (⟨3, 14, (16, 0,
    0), ((13, 6, 18), (-18, -3, 14), (6, -22, 3)), 0x27, 0x14a58, 0x1e0314915090168d2b740ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0724 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (-6, -3, -22)), 0xe4, 0x152e0,
    0x123619c409c507ada08a905, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0725 : MoveTable := (.node moves2Part0723 moves2Part0724)
/-- Generated certificate helper. -/
noncomputable def moves2Part0726 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14,
    3), (-6, 3, 22)), 0xb1, 0x14741, 0x1e0888a13208a1ada93b990, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0727 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0),
    ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x1421b40f81ca64ac287122c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0728 : MoveTable := (.node moves2Part0726 moves2Part0727)
/-- Generated certificate helper. -/
noncomputable def moves2Part0729 : MoveTable := (.node moves2Part0725 moves2Part0728)
/-- Generated certificate helper. -/
noncomputable def moves2Part0730 : MoveTable := (.node moves2Part0722 moves2Part0729)
/-- Generated certificate helper. -/
noncomputable def moves2Part0731 : MoveTable := (.node moves2Part0715 moves2Part0730)
/-- Generated certificate helper. -/
noncomputable def moves2Part0732 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, 14, 18), (6, -18,
    13), (22, 3,
    -6)), 0x87, 0x2b214, 0x287414d19c4c4c5e602ca4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0733 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0), ((-3, -22, 6),
    (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0xcc038858a90d1bc4758530, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0734 : MoveTable := (.node moves2Part0732 moves2Part0733)
/-- Generated certificate helper. -/
noncomputable def moves2Part0735 : MoveTable := (.leaf (⟨6,
    20, (8, 0, 0), ((3, 6, 22), (-18, -13, 6), (14, -18, 3)), 0x93, 0x298d0,
    0xed22dec024b07186142a22, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0736 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6, 13,
    18)), 0x9c, 0x22343, 0xa1206b4c4ef6b0b071026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0737 : MoveTable := (.node moves2Part0735 moves2Part0736)
/-- Generated certificate helper. -/
noncomputable def moves2Part0738 : MoveTable := (.node moves2Part0734 moves2Part0737)
/-- Generated certificate helper. -/
noncomputable def moves2Part0739 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0),
    ((3, -18, 14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea, 0x6d4122e601e18196a288e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0740 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14, 18, -3)), 0x6c, 0x21685,
    0xab89de3525a6080881418e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0741 : MoveTable := (.node moves2Part0739 moves2Part0740)
/-- Generated certificate helper. -/
noncomputable def moves2Part0742 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13),
    (14, -3, -18)), 0x2d, 0x22343, 0xcc6a151291c0389e38242b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0743 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3,
    -14, -18), (6, 18, -13), (-22, 3, -6)), 0x87, 0x23a42, 0x49684c362e2f3ba0829140, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0744 : MoveTable := (.node moves2Part0742 moves2Part0743)
/-- Generated certificate helper. -/
noncomputable def moves2Part0745 : MoveTable := (.node moves2Part0741 moves2Part0744)
/-- Generated certificate helper. -/
noncomputable def moves2Part0746 : MoveTable := (.node moves2Part0738 moves2Part0745)
/-- Generated certificate helper. -/
noncomputable def moves2Part0747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0748 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0749 : MoveTable := (.node moves2Part0747 moves2Part0748)
/-- Generated certificate helper. -/
noncomputable def moves2Part0750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0751 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0752 : MoveTable := (.node moves2Part0750 moves2Part0751)
/-- Generated certificate helper. -/
noncomputable def moves2Part0753 : MoveTable := (.node moves2Part0749 moves2Part0752)
/-- Generated certificate helper. -/
noncomputable def moves2Part0754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0756 : MoveTable := (.node moves2Part0754 moves2Part0755)
/-- Generated certificate helper. -/
noncomputable def moves2Part0757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0759 : MoveTable := (.node moves2Part0757 moves2Part0758)
/-- Generated certificate helper. -/
noncomputable def moves2Part0760 : MoveTable := (.node moves2Part0756 moves2Part0759)
/-- Generated certificate helper. -/
noncomputable def moves2Part0761 : MoveTable := (.node moves2Part0753 moves2Part0760)
/-- Generated certificate helper. -/
noncomputable def moves2Part0762 : MoveTable := (.node moves2Part0746 moves2Part0761)
/-- Generated certificate helper. -/
noncomputable def moves2Part0763 : MoveTable := (.node moves2Part0731 moves2Part0762)
/-- Generated certificate helper. -/
noncomputable def moves2Part0764 : MoveTable := (.node moves2Part0700 moves2Part0763)
/-- Generated certificate helper. -/
noncomputable def moves2Part0765 : MoveTable := (.node moves2Part0637 moves2Part0764)
/-- Generated certificate helper. -/
noncomputable def moves2Part0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1,
    2, 2), (-2, 1, -2), (-2, -2, 1)), 0, 0x1a225, 0x16e03c316b20938c44428c5,
    0xb384801a076b2219ac69a3e4a292b7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2,
    -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0768 : MoveTable := (.node moves2Part0766 moves2Part0767)
/-- Generated certificate helper. -/
noncomputable def moves2Part0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0,
    0x14f835c80444c194c13a48b, 0x7411101a9655d676bcb56492110c93⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0770 : MoveTable := (.leaf (⟨7, 3, (2, 0, 0), ((-1,
    -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0771 : MoveTable := (.node moves2Part0769 moves2Part0770)
/-- Generated certificate helper. -/
noncomputable def moves2Part0772 : MoveTable := (.node moves2Part0768 moves2Part0771)
/-- Generated certificate helper. -/
noncomputable def moves2Part0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0775 : MoveTable := (.node moves2Part0773 moves2Part0774)
/-- Generated certificate helper. -/
noncomputable def moves2Part0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0778 : MoveTable := (.node moves2Part0776 moves2Part0777)
/-- Generated certificate helper. -/
noncomputable def moves2Part0779 : MoveTable := (.node moves2Part0775 moves2Part0778)
/-- Generated certificate helper. -/
noncomputable def moves2Part0780 : MoveTable := (.node moves2Part0772 moves2Part0779)
/-- Generated certificate helper. -/
noncomputable def moves2Part0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0783 : MoveTable := (.node moves2Part0781 moves2Part0782)
/-- Generated certificate helper. -/
noncomputable def moves2Part0784 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0786 : MoveTable := (.node moves2Part0784 moves2Part0785)
/-- Generated certificate helper. -/
noncomputable def moves2Part0787 : MoveTable := (.node moves2Part0783 moves2Part0786)
/-- Generated certificate helper. -/
noncomputable def moves2Part0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0790 : MoveTable := (.node moves2Part0788 moves2Part0789)
/-- Generated certificate helper. -/
noncomputable def moves2Part0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0793 : MoveTable := (.node moves2Part0791 moves2Part0792)
/-- Generated certificate helper. -/
noncomputable def moves2Part0794 : MoveTable := (.node moves2Part0790 moves2Part0793)
/-- Generated certificate helper. -/
noncomputable def moves2Part0795 : MoveTable := (.node moves2Part0787 moves2Part0794)
/-- Generated certificate helper. -/
noncomputable def moves2Part0796 : MoveTable := (.node moves2Part0780 moves2Part0795)
/-- Generated certificate helper. -/
noncomputable def moves2Part0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0799 : MoveTable := (.node moves2Part0797 moves2Part0798)
/-- Generated certificate helper. -/
noncomputable def moves2Part0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0801 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0802 : MoveTable := (.node moves2Part0800 moves2Part0801)
/-- Generated certificate helper. -/
noncomputable def moves2Part0803 : MoveTable := (.node moves2Part0799 moves2Part0802)
/-- Generated certificate helper. -/
noncomputable def moves2Part0804 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0806 : MoveTable := (.node moves2Part0804 moves2Part0805)
/-- Generated certificate helper. -/
noncomputable def moves2Part0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0809 : MoveTable := (.node moves2Part0807 moves2Part0808)
/-- Generated certificate helper. -/
noncomputable def moves2Part0810 : MoveTable := (.node moves2Part0806 moves2Part0809)
/-- Generated certificate helper. -/
noncomputable def moves2Part0811 : MoveTable := (.node moves2Part0803 moves2Part0810)
/-- Generated certificate helper. -/
noncomputable def moves2Part0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0814 : MoveTable := (.node moves2Part0812 moves2Part0813)
/-- Generated certificate helper. -/
noncomputable def moves2Part0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0816 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0817 : MoveTable := (.node moves2Part0815 moves2Part0816)
/-- Generated certificate helper. -/
noncomputable def moves2Part0818 : MoveTable := (.node moves2Part0814 moves2Part0817)
/-- Generated certificate helper. -/
noncomputable def moves2Part0819 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0821 : MoveTable := (.node moves2Part0819 moves2Part0820)
/-- Generated certificate helper. -/
noncomputable def moves2Part0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0824 : MoveTable := (.node moves2Part0822 moves2Part0823)
/-- Generated certificate helper. -/
noncomputable def moves2Part0825 : MoveTable := (.node moves2Part0821 moves2Part0824)
/-- Generated certificate helper. -/
noncomputable def moves2Part0826 : MoveTable := (.node moves2Part0818 moves2Part0825)
/-- Generated certificate helper. -/
noncomputable def moves2Part0827 : MoveTable := (.node moves2Part0811 moves2Part0826)
/-- Generated certificate helper. -/
noncomputable def moves2Part0828 : MoveTable := (.node moves2Part0796 moves2Part0827)
/-- Generated certificate helper. -/
noncomputable def moves2Part0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0, -3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x620cbad0e38004f885536a5d729256⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0831 : MoveTable := (.node moves2Part0829 moves2Part0830)
/-- Generated certificate helper. -/
noncomputable def moves2Part0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f, 0xef14954e6989482c52ad8e19bd0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0833 : MoveTable := (.leaf (⟨3,
    3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0834 : MoveTable := (.node moves2Part0832 moves2Part0833)
/-- Generated certificate helper. -/
noncomputable def moves2Part0835 : MoveTable := (.node moves2Part0831 moves2Part0834)
/-- Generated certificate helper. -/
noncomputable def moves2Part0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0,
    3, 4), (0, -4, 3)), 0x72, 0, 0x230118e3010a17b1686a5ca, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0837 : MoveTable := (.leaf (⟨3, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0,
    0x2112840438c465a1ec525cd, 0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0838 : MoveTable := (.node moves2Part0836 moves2Part0837)
/-- Generated certificate helper. -/
noncomputable def moves2Part0839 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0841 : MoveTable := (.node moves2Part0839 moves2Part0840)
/-- Generated certificate helper. -/
noncomputable def moves2Part0842 : MoveTable := (.node moves2Part0838 moves2Part0841)
/-- Generated certificate helper. -/
noncomputable def moves2Part0843 : MoveTable := (.node moves2Part0835 moves2Part0842)
/-- Generated certificate helper. -/
noncomputable def moves2Part0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0846 : MoveTable := (.node moves2Part0844 moves2Part0845)
/-- Generated certificate helper. -/
noncomputable def moves2Part0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0848 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0849 : MoveTable := (.node moves2Part0847 moves2Part0848)
/-- Generated certificate helper. -/
noncomputable def moves2Part0850 : MoveTable := (.node moves2Part0846 moves2Part0849)
/-- Generated certificate helper. -/
noncomputable def moves2Part0851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0852 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0853 : MoveTable := (.node moves2Part0851 moves2Part0852)
/-- Generated certificate helper. -/
noncomputable def moves2Part0854 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0856 : MoveTable := (.node moves2Part0854 moves2Part0855)
/-- Generated certificate helper. -/
noncomputable def moves2Part0857 : MoveTable := (.node moves2Part0853 moves2Part0856)
/-- Generated certificate helper. -/
noncomputable def moves2Part0858 : MoveTable := (.node moves2Part0850 moves2Part0857)
/-- Generated certificate helper. -/
noncomputable def moves2Part0859 : MoveTable := (.node moves2Part0843 moves2Part0858)
/-- Generated certificate helper. -/
noncomputable def moves2Part0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0862 : MoveTable := (.node moves2Part0860 moves2Part0861)
/-- Generated certificate helper. -/
noncomputable def moves2Part0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0865 : MoveTable := (.node moves2Part0863 moves2Part0864)
/-- Generated certificate helper. -/
noncomputable def moves2Part0866 : MoveTable := (.node moves2Part0862 moves2Part0865)
/-- Generated certificate helper. -/
noncomputable def moves2Part0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0869 : MoveTable := (.node moves2Part0867 moves2Part0868)
/-- Generated certificate helper. -/
noncomputable def moves2Part0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0872 : MoveTable := (.node moves2Part0870 moves2Part0871)
/-- Generated certificate helper. -/
noncomputable def moves2Part0873 : MoveTable := (.node moves2Part0869 moves2Part0872)
/-- Generated certificate helper. -/
noncomputable def moves2Part0874 : MoveTable := (.node moves2Part0866 moves2Part0873)
/-- Generated certificate helper. -/
noncomputable def moves2Part0875 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0877 : MoveTable := (.node moves2Part0875 moves2Part0876)
/-- Generated certificate helper. -/
noncomputable def moves2Part0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0880 : MoveTable := (.node moves2Part0878 moves2Part0879)
/-- Generated certificate helper. -/
noncomputable def moves2Part0881 : MoveTable := (.node moves2Part0877 moves2Part0880)
/-- Generated certificate helper. -/
noncomputable def moves2Part0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0884 : MoveTable := (.node moves2Part0882 moves2Part0883)
/-- Generated certificate helper. -/
noncomputable def moves2Part0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0887 : MoveTable := (.node moves2Part0885 moves2Part0886)
/-- Generated certificate helper. -/
noncomputable def moves2Part0888 : MoveTable := (.node moves2Part0884 moves2Part0887)
/-- Generated certificate helper. -/
noncomputable def moves2Part0889 : MoveTable := (.node moves2Part0881 moves2Part0888)
/-- Generated certificate helper. -/
noncomputable def moves2Part0890 : MoveTable := (.node moves2Part0874 moves2Part0889)
/-- Generated certificate helper. -/
noncomputable def moves2Part0891 : MoveTable := (.node moves2Part0859 moves2Part0890)
/-- Generated certificate helper. -/
noncomputable def moves2Part0892 : MoveTable := (.node moves2Part0828 moves2Part0891)
/-- Generated certificate helper. -/
noncomputable def moves2Part0893 : MoveTable := (.leaf (⟨8, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1ca2fa196850033b95966b8503a6a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0894 : MoveTable := (.leaf (⟨10, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8,
    0, 15)), 0xc6, 0x3855, 0, 0x5cc0cb3c81919b4b8ca81393151e15⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0895 : MoveTable := (.node moves2Part0893 moves2Part0894)
/-- Generated certificate helper. -/
noncomputable def moves2Part0896 : MoveTable := (.leaf (⟨3, 2, (9, 0,
    0), ((-15, 0, 8), (0, 17, 0), (8, 0, 15)), 0x6c, 0x18a54, 0,
    0x30d9179e889b8355889095c09b29a5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0897 : MoveTable := (.leaf (⟨4, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0,
    0, 17)), 0x1e, 0xa760, 0, 0x5a03365aa4a18e98bc501c940b95ae⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0898 : MoveTable := (.node moves2Part0896 moves2Part0897)
/-- Generated certificate helper. -/
noncomputable def moves2Part0899 : MoveTable := (.node moves2Part0895 moves2Part0898)
/-- Generated certificate helper. -/
noncomputable def moves2Part0900 : MoveTable := (.leaf (⟨7, 7,
    (1, 0, 0), ((1, 12, 12), (-12, 9, -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x6c50b338440c2a791413532c3ba68f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0901 : MoveTable := (.leaf (⟨4, 6, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8),
    (-12, -8, -9)), 0x27, 0x108e9, 0, 0x1242f0558ab14931c6e6a4a0873567⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0902 : MoveTable := (.node moves2Part0900 moves2Part0901)
/-- Generated certificate helper. -/
noncomputable def moves2Part0903 : MoveTable := (.leaf (⟨11, 5,
    (16, 0, 0), ((-1, 12, -12), (-12, 8, 9), (12, 9, 8)), 0xe4, 0x19115, 0,
    0x72c1544db70da04a08719312a794e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0904 : MoveTable := (.leaf (⟨3, 7, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9),
    (-12, -9, 8)), 0x1b, 0x86ac, 0, 0xb5d5463c69900b30d607419a28916e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0905 : MoveTable := (.node moves2Part0903 moves2Part0904)
/-- Generated certificate helper. -/
noncomputable def moves2Part0906 : MoveTable := (.node moves2Part0902 moves2Part0905)
/-- Generated certificate helper. -/
noncomputable def moves2Part0907 : MoveTable := (.node moves2Part0899 moves2Part0906)
/-- Generated certificate helper. -/
noncomputable def moves2Part0908 : MoveTable := (.leaf (⟨11, 13, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (12, 1, 12)), 0x36, 0x19aa0, 0,
    0x321d32a92db9003788f18056c95696⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0909 : MoveTable := (.leaf (⟨3, 9, (2, 0, 0), ((9, -12, 8), (-12, -1,
    12), (8,
    12, 9)), 0x6c, 0x1ab01, 0, 0xbd6d14ba821c9a6202674302b7c0aa⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0910 : MoveTable := (.node moves2Part0908 moves2Part0909)
/-- Generated certificate helper. -/
noncomputable def moves2Part0911 : MoveTable := (.leaf (⟨0, 12, (15, 0,
    0), ((-9, 8, 12), (-8, 9, -12), (12, 12, 1)), 0x4b, 0x13305, 0,
    0x1a8171188d3d229acac16156e7c268⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0912 : MoveTable := (.leaf (⟨10, 9, (2, 0, 0), ((9, -8, 12), (-12,
    -12, 1),
    (8, -9, -12)), 0x2d, 0x1306c, 0, 0xbd056297024c071b646b26f4a8a2e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0913 : MoveTable := (.node moves2Part0911 moves2Part0912)
/-- Generated certificate helper. -/
noncomputable def moves2Part0914 : MoveTable := (.node moves2Part0910 moves2Part0913)
/-- Generated certificate helper. -/
noncomputable def moves2Part0915 : MoveTable := (.leaf (⟨5, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87, 0x8953, 0,
    0xba12f12d8601e830d5c46d8b29c151⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0916 : MoveTable := (.leaf (⟨6, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12,
    -12, -1)), 0x1e, 0x8ae2, 0, 0x70c2581d2455a60346b25d2ec6a04f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0917 : MoveTable := (.node moves2Part0915 moves2Part0916)
/-- Generated certificate helper. -/
noncomputable def moves2Part0918 : MoveTable := (.leaf (⟨5, 10, (2, 0,
    0), ((9, 12, -8), (-8, 12, 9), (-12, 1, -12)), 0x9c, 0x10665, 0,
    0x35de8956332b2c01c0875868d489ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0919 : MoveTable := (.leaf (⟨4, 9, (15, 0, 0), ((-9, -12, -8), (12,
    -1, -12),
    (-8, 12, -9)), 0xc6, 0x13305, 0, 0x6216183d45010f390ccdade3672454⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0920 : MoveTable := (.node moves2Part0918 moves2Part0919)
/-- Generated certificate helper. -/
noncomputable def moves2Part0921 : MoveTable := (.node moves2Part0917 moves2Part0920)
/-- Generated certificate helper. -/
noncomputable def moves2Part0922 : MoveTable := (.node moves2Part0914 moves2Part0921)
/-- Generated certificate helper. -/
noncomputable def moves2Part0923 : MoveTable := (.node moves2Part0907 moves2Part0922)
/-- Generated certificate helper. -/
noncomputable def moves2Part0924 : MoveTable := (.leaf (⟨2, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4, 0x2c053, 0,
    0x610ed7006f9de14104c5b2d32aa911⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0925 : MoveTable := (.leaf (⟨3, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0,
    -15, 8)), 0x4e, 0x25650, 0, 0x5da4955628088a6bce90231a7039e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0926 : MoveTable := (.node moves2Part0924 moves2Part0925)
/-- Generated certificate helper. -/
noncomputable def moves2Part0927 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0928 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0929 : MoveTable := (.node moves2Part0927 moves2Part0928)
/-- Generated certificate helper. -/
noncomputable def moves2Part0930 : MoveTable := (.node moves2Part0926 moves2Part0929)
/-- Generated certificate helper. -/
noncomputable def moves2Part0931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0933 : MoveTable := (.node moves2Part0931 moves2Part0932)
/-- Generated certificate helper. -/
noncomputable def moves2Part0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0936 : MoveTable := (.node moves2Part0934 moves2Part0935)
/-- Generated certificate helper. -/
noncomputable def moves2Part0937 : MoveTable := (.node moves2Part0933 moves2Part0936)
/-- Generated certificate helper. -/
noncomputable def moves2Part0938 : MoveTable := (.node moves2Part0930 moves2Part0937)
/-- Generated certificate helper. -/
noncomputable def moves2Part0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0940 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0941 : MoveTable := (.node moves2Part0939 moves2Part0940)
/-- Generated certificate helper. -/
noncomputable def moves2Part0942 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0944 : MoveTable := (.node moves2Part0942 moves2Part0943)
/-- Generated certificate helper. -/
noncomputable def moves2Part0945 : MoveTable := (.node moves2Part0941 moves2Part0944)
/-- Generated certificate helper. -/
noncomputable def moves2Part0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0948 : MoveTable := (.node moves2Part0946 moves2Part0947)
/-- Generated certificate helper. -/
noncomputable def moves2Part0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0951 : MoveTable := (.node moves2Part0949 moves2Part0950)
/-- Generated certificate helper. -/
noncomputable def moves2Part0952 : MoveTable := (.node moves2Part0948 moves2Part0951)
/-- Generated certificate helper. -/
noncomputable def moves2Part0953 : MoveTable := (.node moves2Part0945 moves2Part0952)
/-- Generated certificate helper. -/
noncomputable def moves2Part0954 : MoveTable := (.node moves2Part0938 moves2Part0953)
/-- Generated certificate helper. -/
noncomputable def moves2Part0955 : MoveTable := (.node moves2Part0923 moves2Part0954)
/-- Generated certificate helper. -/
noncomputable def moves2Part0956 : MoveTable := (.leaf (⟨2, 5, (8, 0, 0), ((3, -22, -6), (18, 6,
    -13), (14, -3, 18)),
    0x78, 0xc4e8, 0x1657aa2d3986909008809cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0957 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0), ((3, -14, 18), (22,
    -3, -6), (-6, -18, -13)), 0xe1, 0xd898, 0x1601a0264b950611b12bce2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0958 : MoveTable := (.node moves2Part0956 moves2Part0957)
/-- Generated certificate helper. -/
noncomputable def moves2Part0959 : MoveTable := (.leaf (⟨2,
    22, (15, 0, 0), ((-3, 18, 14), (22, 6, -3), (-6, 13, -18)), 0x63, 0x15119,
    0x1832a5f00344e3c56a21828, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0960 : MoveTable := (.leaf (⟨4, 19, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (-14,
    -18, -3)), 0xc6, 0x1560c, 0x1443406e42cec009250b62f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0961 : MoveTable := (.node moves2Part0959 moves2Part0960)
/-- Generated certificate helper. -/
noncomputable def moves2Part0962 : MoveTable := (.node moves2Part0958 moves2Part0961)
/-- Generated certificate helper. -/
noncomputable def moves2Part0963 : MoveTable := (.leaf (⟨9, 1, (8,
    0, 0), ((3, 6, -22), (-14, 18, 3), (18, 13, 6)), 0x63, 0x1ca0a, 0x10449dca58a25330616c1e0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0964 : MoveTable := (.leaf (⟨8, 17, (15, 0, 0), ((-3, -18, -14), (-22,
    6, -3), (6, 13, -18)), 0x36, 0xd423,
    0x16048543821c66b224788a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0965 : MoveTable := (.node moves2Part0963 moves2Part0964)
/-- Generated certificate helper. -/
noncomputable def moves2Part0966 : MoveTable := (.leaf (⟨7, 0, (8, 0, 0), ((3, 14, -18), (-22, -3,
    -6), (-6, 18, 13)), 0xe1, 0xc615, 0x1a38b10f205c082cca11527, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0967 : MoveTable := (.leaf (⟨11, 5, (8, 0, 0),
    ((3, 22, 6), (18, -6, 13), (14, 3, -18)), 0x2d, 0xc15a, 0x16548cc76c54f4008163850, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0968 : MoveTable := (.node moves2Part0966 moves2Part0967)
/-- Generated certificate helper. -/
noncomputable def moves2Part0969 : MoveTable := (.node moves2Part0965 moves2Part0968)
/-- Generated certificate helper. -/
noncomputable def moves2Part0970 : MoveTable := (.node moves2Part0962 moves2Part0969)
/-- Generated certificate helper. -/
noncomputable def moves2Part0971 : MoveTable := (.leaf (⟨6, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)),
    0x72, 0x2046b, 0x2b0446461dc6409492bdb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0972 : MoveTable := (.leaf (⟨8, 14, (7, 0, 0), ((-13, 6, -18), (18,
    -3, -14), (-6, -22, -3)), 0x72, 0x2205d, 0xf40542244c54ada3640ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0973 : MoveTable := (.node moves2Part0971 moves2Part0972)
/-- Generated certificate helper. -/
noncomputable def moves2Part0974 : MoveTable := (.leaf (⟨7, 8,
    (7, 0, 0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0xe21e050ac491b14879a2d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0975 : MoveTable := (.leaf (⟨9, 15, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (18, -14, 3)), 0x8d, 0x2074a,
    0x2b338ec20e204a848835e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0976 : MoveTable := (.node moves2Part0974 moves2Part0975)
/-- Generated certificate helper. -/
noncomputable def moves2Part0977 : MoveTable := (.node moves2Part0973 moves2Part0976)
/-- Generated certificate helper. -/
noncomputable def moves2Part0978 : MoveTable := (.leaf (⟨4, 14, (7, 0, 0), ((-13, -6, -18),
    (18, 3, -14), (-6, 22, -3)), 0x27, 0x14a58, 0x1e0314915090168d2b740ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0979 : MoveTable := (.leaf (⟨6, 11,
    (16, 0, 0), ((13, 18, -6), (18, -14, -3), (6, 3, 22)), 0xe4, 0x152e0,
    0x123619c409c507ada08a905, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0980 : MoveTable := (.node moves2Part0978 moves2Part0979)
/-- Generated certificate helper. -/
noncomputable def moves2Part0981 : MoveTable := (.leaf (⟨2, 12, (16, 0, 0), ((13, -18, 6), (6, -3,
    -22), (18, 14, 3)), 0x27, 0x1c350, 0x18288ce022ca90bdcd32910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0982 : MoveTable := (.leaf (⟨10, 8, (7, 0, 0),
    ((-13, 6, 18), (18, -3, 14), (6, 22, -3)), 0x8d, 0xd0d4, 0x1c01242b814875206c69a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0983 : MoveTable := (.node moves2Part0981 moves2Part0982)
/-- Generated certificate helper. -/
noncomputable def moves2Part0984 : MoveTable := (.node moves2Part0980 moves2Part0983)
/-- Generated certificate helper. -/
noncomputable def moves2Part0985 : MoveTable := (.node moves2Part0977 moves2Part0984)
/-- Generated certificate helper. -/
noncomputable def moves2Part0986 : MoveTable := (.node moves2Part0970 moves2Part0985)
/-- Generated certificate helper. -/
noncomputable def moves2Part0987 : MoveTable := (.leaf (⟨8, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3,
    -6)), 0x2d, 0x202d5, 0x2e4458b0144a7c1241b4e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0988 : MoveTable := (.leaf (⟨3, 20, (8, 0, 0), ((3, 22, -6),
    (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0xed03ca482d2c1b82650911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0989 : MoveTable := (.node moves2Part0987 moves2Part0988)
/-- Generated certificate helper. -/
noncomputable def moves2Part0990 : MoveTable := (.leaf (⟨9,
    6, (8, 0, 0), ((3, 6, 22), (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99,
    0xef239a90b0d15944052203, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0991 : MoveTable := (.leaf (⟨10, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13,
    18)), 0x36, 0x2a318, 0x6c1380d7c0a95a8f141824, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0992 : MoveTable := (.node moves2Part0990 moves2Part0991)
/-- Generated certificate helper. -/
noncomputable def moves2Part0993 : MoveTable := (.node moves2Part0989 moves2Part0992)
/-- Generated certificate helper. -/
noncomputable def moves2Part0994 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0),
    ((3, -18, 14), (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0xb71a0850d21891ac388af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0995 : MoveTable := (.leaf (⟨5, 16, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (18, -13, 6)), 0x9c, 0x284cc,
    0xce81da2431e50048a1c52b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0996 : MoveTable := (.node moves2Part0994 moves2Part0995)
/-- Generated certificate helper. -/
noncomputable def moves2Part0997 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (18, 6, 13)), 0xe1, 0x28711, 0xce435f029d82201418ac69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0998 : MoveTable := (.leaf (⟨4, 4, (8, 0, 0),
    ((3, -14, -18), (6, 18, -13), (-22, 3, -6)), 0x87, 0x23a42, 0x49684c362e2f3ba0829140, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part0999 : MoveTable := (.node moves2Part0997 moves2Part0998)
/-- Generated certificate helper. -/
noncomputable def moves2Part1000 : MoveTable := (.node moves2Part0996 moves2Part0999)
/-- Generated certificate helper. -/
noncomputable def moves2Part1001 : MoveTable := (.node moves2Part0993 moves2Part1000)
/-- Generated certificate helper. -/
noncomputable def moves2Part1002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1003 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1004 : MoveTable := (.node moves2Part1002 moves2Part1003)
/-- Generated certificate helper. -/
noncomputable def moves2Part1005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1006 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1007 : MoveTable := (.node moves2Part1005 moves2Part1006)
/-- Generated certificate helper. -/
noncomputable def moves2Part1008 : MoveTable := (.node moves2Part1004 moves2Part1007)
/-- Generated certificate helper. -/
noncomputable def moves2Part1009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1011 : MoveTable := (.node moves2Part1009 moves2Part1010)
/-- Generated certificate helper. -/
noncomputable def moves2Part1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1014 : MoveTable := (.node moves2Part1012 moves2Part1013)
/-- Generated certificate helper. -/
noncomputable def moves2Part1015 : MoveTable := (.node moves2Part1011 moves2Part1014)
/-- Generated certificate helper. -/
noncomputable def moves2Part1016 : MoveTable := (.node moves2Part1008 moves2Part1015)
/-- Generated certificate helper. -/
noncomputable def moves2Part1017 : MoveTable := (.node moves2Part1001 moves2Part1016)
/-- Generated certificate helper. -/
noncomputable def moves2Part1018 : MoveTable := (.node moves2Part0986 moves2Part1017)
/-- Generated certificate helper. -/
noncomputable def moves2Part1019 : MoveTable := (.node moves2Part0955 moves2Part1018)
/-- Generated certificate helper. -/
noncomputable def moves2Part1020 : MoveTable := (.node moves2Part0892 moves2Part1019)
/-- Generated certificate helper. -/
noncomputable def moves2Part1021 : MoveTable := (.node moves2Part0765 moves2Part1020)
/-- Generated certificate helper. -/
noncomputable def moves2Part1022 : MoveTable := (.node moves2Part0510 moves2Part1021)
/-- Generated certificate helper. -/
noncomputable def moves2Part1023 : MoveTable := (.leaf (⟨2, 2,
    (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2,
    -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1025 : MoveTable := (.node moves2Part1023 moves2Part1024)
/-- Generated certificate helper. -/
noncomputable def moves2Part1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0), ((1,
    2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0xb06f16cd6780128649c2312b478d45⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1028 : MoveTable := (.node moves2Part1026 moves2Part1027)
/-- Generated certificate helper. -/
noncomputable def moves2Part1029 : MoveTable := (.node moves2Part1025 moves2Part1028)
/-- Generated certificate helper. -/
noncomputable def moves2Part1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1032 : MoveTable := (.node moves2Part1030 moves2Part1031)
/-- Generated certificate helper. -/
noncomputable def moves2Part1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1035 : MoveTable := (.node moves2Part1033 moves2Part1034)
/-- Generated certificate helper. -/
noncomputable def moves2Part1036 : MoveTable := (.node moves2Part1032 moves2Part1035)
/-- Generated certificate helper. -/
noncomputable def moves2Part1037 : MoveTable := (.node moves2Part1029 moves2Part1036)
/-- Generated certificate helper. -/
noncomputable def moves2Part1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1040 : MoveTable := (.node moves2Part1038 moves2Part1039)
/-- Generated certificate helper. -/
noncomputable def moves2Part1041 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1043 : MoveTable := (.node moves2Part1041 moves2Part1042)
/-- Generated certificate helper. -/
noncomputable def moves2Part1044 : MoveTable := (.node moves2Part1040 moves2Part1043)
/-- Generated certificate helper. -/
noncomputable def moves2Part1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1047 : MoveTable := (.node moves2Part1045 moves2Part1046)
/-- Generated certificate helper. -/
noncomputable def moves2Part1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1050 : MoveTable := (.node moves2Part1048 moves2Part1049)
/-- Generated certificate helper. -/
noncomputable def moves2Part1051 : MoveTable := (.node moves2Part1047 moves2Part1050)
/-- Generated certificate helper. -/
noncomputable def moves2Part1052 : MoveTable := (.node moves2Part1044 moves2Part1051)
/-- Generated certificate helper. -/
noncomputable def moves2Part1053 : MoveTable := (.node moves2Part1037 moves2Part1052)
/-- Generated certificate helper. -/
noncomputable def moves2Part1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1056 : MoveTable := (.node moves2Part1054 moves2Part1055)
/-- Generated certificate helper. -/
noncomputable def moves2Part1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1058 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1059 : MoveTable := (.node moves2Part1057 moves2Part1058)
/-- Generated certificate helper. -/
noncomputable def moves2Part1060 : MoveTable := (.node moves2Part1056 moves2Part1059)
/-- Generated certificate helper. -/
noncomputable def moves2Part1061 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1063 : MoveTable := (.node moves2Part1061 moves2Part1062)
/-- Generated certificate helper. -/
noncomputable def moves2Part1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1066 : MoveTable := (.node moves2Part1064 moves2Part1065)
/-- Generated certificate helper. -/
noncomputable def moves2Part1067 : MoveTable := (.node moves2Part1063 moves2Part1066)
/-- Generated certificate helper. -/
noncomputable def moves2Part1068 : MoveTable := (.node moves2Part1060 moves2Part1067)
/-- Generated certificate helper. -/
noncomputable def moves2Part1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1071 : MoveTable := (.node moves2Part1069 moves2Part1070)
/-- Generated certificate helper. -/
noncomputable def moves2Part1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1073 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1074 : MoveTable := (.node moves2Part1072 moves2Part1073)
/-- Generated certificate helper. -/
noncomputable def moves2Part1075 : MoveTable := (.node moves2Part1071 moves2Part1074)
/-- Generated certificate helper. -/
noncomputable def moves2Part1076 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1078 : MoveTable := (.node moves2Part1076 moves2Part1077)
/-- Generated certificate helper. -/
noncomputable def moves2Part1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1081 : MoveTable := (.node moves2Part1079 moves2Part1080)
/-- Generated certificate helper. -/
noncomputable def moves2Part1082 : MoveTable := (.node moves2Part1078 moves2Part1081)
/-- Generated certificate helper. -/
noncomputable def moves2Part1083 : MoveTable := (.node moves2Part1075 moves2Part1082)
/-- Generated certificate helper. -/
noncomputable def moves2Part1084 : MoveTable := (.node moves2Part1068 moves2Part1083)
/-- Generated certificate helper. -/
noncomputable def moves2Part1085 : MoveTable := (.node moves2Part1053 moves2Part1084)
/-- Generated certificate helper. -/
noncomputable def moves2Part1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1087 : MoveTable := (.leaf (⟨0,
    2, (2, 0, 0), ((3, 0, 4), (0, 5, 0), (-4, 0, 3)), 0x93, 0, 0xa76980e1a1647c5305082c,
    0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1088 : MoveTable := (.node moves2Part1086 moves2Part1087)
/-- Generated certificate helper. -/
noncomputable def moves2Part1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4, 0, 3)), 0xc6, 0, 0xa722d03700cd8262f6044a, 0x958a475da954e2113e0038eb432d88⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1090 : MoveTable := (.leaf (⟨8,
    0, (3, 0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1091 : MoveTable := (.node moves2Part1089 moves2Part1090)
/-- Generated certificate helper. -/
noncomputable def moves2Part1092 : MoveTable := (.node moves2Part1088 moves2Part1091)
/-- Generated certificate helper. -/
noncomputable def moves2Part1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0, 0), (0,
    4, -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0,
    0x21138045304647ad884b54e, 0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1095 : MoveTable := (.node moves2Part1093 moves2Part1094)
/-- Generated certificate helper. -/
noncomputable def moves2Part1096 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1098 : MoveTable := (.node moves2Part1096 moves2Part1097)
/-- Generated certificate helper. -/
noncomputable def moves2Part1099 : MoveTable := (.node moves2Part1095 moves2Part1098)
/-- Generated certificate helper. -/
noncomputable def moves2Part1100 : MoveTable := (.node moves2Part1092 moves2Part1099)
/-- Generated certificate helper. -/
noncomputable def moves2Part1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1103 : MoveTable := (.node moves2Part1101 moves2Part1102)
/-- Generated certificate helper. -/
noncomputable def moves2Part1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1106 : MoveTable := (.node moves2Part1104 moves2Part1105)
/-- Generated certificate helper. -/
noncomputable def moves2Part1107 : MoveTable := (.node moves2Part1103 moves2Part1106)
/-- Generated certificate helper. -/
noncomputable def moves2Part1108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1109 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1110 : MoveTable := (.node moves2Part1108 moves2Part1109)
/-- Generated certificate helper. -/
noncomputable def moves2Part1111 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1113 : MoveTable := (.node moves2Part1111 moves2Part1112)
/-- Generated certificate helper. -/
noncomputable def moves2Part1114 : MoveTable := (.node moves2Part1110 moves2Part1113)
/-- Generated certificate helper. -/
noncomputable def moves2Part1115 : MoveTable := (.node moves2Part1107 moves2Part1114)
/-- Generated certificate helper. -/
noncomputable def moves2Part1116 : MoveTable := (.node moves2Part1100 moves2Part1115)
/-- Generated certificate helper. -/
noncomputable def moves2Part1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1119 : MoveTable := (.node moves2Part1117 moves2Part1118)
/-- Generated certificate helper. -/
noncomputable def moves2Part1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1122 : MoveTable := (.node moves2Part1120 moves2Part1121)
/-- Generated certificate helper. -/
noncomputable def moves2Part1123 : MoveTable := (.node moves2Part1119 moves2Part1122)
/-- Generated certificate helper. -/
noncomputable def moves2Part1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1126 : MoveTable := (.node moves2Part1124 moves2Part1125)
/-- Generated certificate helper. -/
noncomputable def moves2Part1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1129 : MoveTable := (.node moves2Part1127 moves2Part1128)
/-- Generated certificate helper. -/
noncomputable def moves2Part1130 : MoveTable := (.node moves2Part1126 moves2Part1129)
/-- Generated certificate helper. -/
noncomputable def moves2Part1131 : MoveTable := (.node moves2Part1123 moves2Part1130)
/-- Generated certificate helper. -/
noncomputable def moves2Part1132 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1134 : MoveTable := (.node moves2Part1132 moves2Part1133)
/-- Generated certificate helper. -/
noncomputable def moves2Part1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1137 : MoveTable := (.node moves2Part1135 moves2Part1136)
/-- Generated certificate helper. -/
noncomputable def moves2Part1138 : MoveTable := (.node moves2Part1134 moves2Part1137)
/-- Generated certificate helper. -/
noncomputable def moves2Part1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1141 : MoveTable := (.node moves2Part1139 moves2Part1140)
/-- Generated certificate helper. -/
noncomputable def moves2Part1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1144 : MoveTable := (.node moves2Part1142 moves2Part1143)
/-- Generated certificate helper. -/
noncomputable def moves2Part1145 : MoveTable := (.node moves2Part1141 moves2Part1144)
/-- Generated certificate helper. -/
noncomputable def moves2Part1146 : MoveTable := (.node moves2Part1138 moves2Part1145)
/-- Generated certificate helper. -/
noncomputable def moves2Part1147 : MoveTable := (.node moves2Part1131 moves2Part1146)
/-- Generated certificate helper. -/
noncomputable def moves2Part1148 : MoveTable := (.node moves2Part1116 moves2Part1147)
/-- Generated certificate helper. -/
noncomputable def moves2Part1149 : MoveTable := (.node moves2Part1085 moves2Part1148)
/-- Generated certificate helper. -/
noncomputable def moves2Part1150 : MoveTable := (.leaf (⟨3, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1ca2fa196850033b95966b8503a6a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1151 : MoveTable := (.leaf (⟨6, 0, (8, 0, 0), ((15, 0, 8), (8, 0,
    -15), (0,
    17, 0)), 0x9c, 0x1181d, 0, 0x55c6d93805889f0a1cc90b17541276⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1152 : MoveTable := (.node moves2Part1150 moves2Part1151)
/-- Generated certificate helper. -/
noncomputable def moves2Part1153 : MoveTable := (.leaf (⟨9, 1, (9, 0,
    0), ((-15, 0, 8), (0, 17, 0), (-8, 0, -15)), 0x39, 0x1888d, 0,
    0x855474c44e2a2e36d246206cf03173⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1154 : MoveTable := (.leaf (⟨1, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8,
    -15, 0)), 0xd2, 0x1832a, 0, 0x7b28640cf10ceae22e02b01b22dd49⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1155 : MoveTable := (.node moves2Part1153 moves2Part1154)
/-- Generated certificate helper. -/
noncomputable def moves2Part1156 : MoveTable := (.node moves2Part1152 moves2Part1155)
/-- Generated certificate helper. -/
noncomputable def moves2Part1157 : MoveTable := (.leaf (⟨7, 5,
    (1, 0, 0), ((1, 12, 12), (12, 8, -9), (-12, 9, -8)), 0x4e, 0xbb10, 0,
    0x649492bcc715223b04905baa09a2ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1158 : MoveTable := (.leaf (⟨4, 5, (16, 0, 0), ((-1, -12, 12), (-12,
    9, 8),
    (12, 8, 9)), 0xd8, 0xb82a, 0, 0x2a8cc3c9e98887425a019d6eb6b900⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1159 : MoveTable := (.node moves2Part1157 moves2Part1158)
/-- Generated certificate helper. -/
noncomputable def moves2Part1160 : MoveTable := (.leaf (⟨3, 5, (16,
    0, 0), ((-1, 12, -12), (-12, -9, -8), (12, -8, -9)), 0x27, 0xb544, 0,
    0x4be4761945a0c510c2c4021cd5deb3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1161 : MoveTable := (.leaf (⟨10, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8),
    (12, -8, 9)), 0xd8, 0x1a225, 0, 0x195a142ece04ae6a1c5564d50245e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1162 : MoveTable := (.node moves2Part1160 moves2Part1161)
/-- Generated certificate helper. -/
noncomputable def moves2Part1163 : MoveTable := (.node moves2Part1159 moves2Part1162)
/-- Generated certificate helper. -/
noncomputable def moves2Part1164 : MoveTable := (.node moves2Part1156 moves2Part1163)
/-- Generated certificate helper. -/
noncomputable def moves2Part1165 : MoveTable := (.leaf (⟨7, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x125973216fa0067704959954d8da12⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1166 : MoveTable := (.leaf (⟨3, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12),
    (-8, -12, -9)), 0xc6, 0x2959, 0, 0x310e062cb390d17ac4566a60e5068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1167 : MoveTable := (.node moves2Part1165 moves2Part1166)
/-- Generated certificate helper. -/
noncomputable def moves2Part1168 : MoveTable := (.leaf (⟨2, 13,
    (2, 0, 0), ((9, -8, -12), (8, -9, 12), (12, 12, 1)), 0x1e, 0xb544, 0,
    0xab2c1a424b888ef1901754da8498ae⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1169 : MoveTable := (.leaf (⟨10, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1),
    (-8, 9, 12)), 0x87, 0x10665, 0, 0x829b44bdc1a8a36920773b0c524c0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1170 : MoveTable := (.node moves2Part1168 moves2Part1169)
/-- Generated certificate helper. -/
noncomputable def moves2Part1171 : MoveTable := (.node moves2Part1167 moves2Part1170)
/-- Generated certificate helper. -/
noncomputable def moves2Part1172 : MoveTable := (.leaf (⟨0, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87, 0x8953, 0,
    0xba12f12d8601e830d5c46d8b29c151⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1173 : MoveTable := (.leaf (⟨10, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12),
    (12, -12, -1)), 0x1e, 0x8ae2, 0, 0x70c2581d2455a60346b25d2ec6a04f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1174 : MoveTable := (.node moves2Part1172 moves2Part1173)
/-- Generated certificate helper. -/
noncomputable def moves2Part1175 : MoveTable := (.leaf (⟨9, 14,
    (15, 0, 0), ((-9, -12, 8), (-12, 1, -12), (8, -12, -9)), 0xc6, 0x14e5, 0,
    0x2cdaab46500baa4050e348aec419eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1176 : MoveTable := (.leaf (⟨7, 13, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (12,
    -1, -12)), 0x9c, 0x19115, 0, 0x6a5459b9061809789c4fb52b262c30⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1177 : MoveTable := (.node moves2Part1175 moves2Part1176)
/-- Generated certificate helper. -/
noncomputable def moves2Part1178 : MoveTable := (.node moves2Part1174 moves2Part1177)
/-- Generated certificate helper. -/
noncomputable def moves2Part1179 : MoveTable := (.node moves2Part1171 moves2Part1178)
/-- Generated certificate helper. -/
noncomputable def moves2Part1180 : MoveTable := (.node moves2Part1164 moves2Part1179)
/-- Generated certificate helper. -/
noncomputable def moves2Part1181 : MoveTable := (.leaf (⟨5, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, -15, -8)), 0x1b, 0x2c688, 0,
    0x78c0e69c8ca42f3298228a15592576⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1182 : MoveTable := (.leaf (⟨4, 17, (0, 9, 0), ((17, 0, 0), (0, -15,
    8), (0,
    8, 15)), 0xd8, 0x2521a, 0, 0x54a2b45aa9284c2a5e13035e41b1c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1183 : MoveTable := (.node moves2Part1181 moves2Part1182)
/-- Generated certificate helper. -/
noncomputable def moves2Part1184 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1185 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1186 : MoveTable := (.node moves2Part1184 moves2Part1185)
/-- Generated certificate helper. -/
noncomputable def moves2Part1187 : MoveTable := (.node moves2Part1183 moves2Part1186)
/-- Generated certificate helper. -/
noncomputable def moves2Part1188 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1190 : MoveTable := (.node moves2Part1188 moves2Part1189)
/-- Generated certificate helper. -/
noncomputable def moves2Part1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1193 : MoveTable := (.node moves2Part1191 moves2Part1192)
/-- Generated certificate helper. -/
noncomputable def moves2Part1194 : MoveTable := (.node moves2Part1190 moves2Part1193)
/-- Generated certificate helper. -/
noncomputable def moves2Part1195 : MoveTable := (.node moves2Part1187 moves2Part1194)
/-- Generated certificate helper. -/
noncomputable def moves2Part1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1197 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1198 : MoveTable := (.node moves2Part1196 moves2Part1197)
/-- Generated certificate helper. -/
noncomputable def moves2Part1199 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1201 : MoveTable := (.node moves2Part1199 moves2Part1200)
/-- Generated certificate helper. -/
noncomputable def moves2Part1202 : MoveTable := (.node moves2Part1198 moves2Part1201)
/-- Generated certificate helper. -/
noncomputable def moves2Part1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1205 : MoveTable := (.node moves2Part1203 moves2Part1204)
/-- Generated certificate helper. -/
noncomputable def moves2Part1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1208 : MoveTable := (.node moves2Part1206 moves2Part1207)
/-- Generated certificate helper. -/
noncomputable def moves2Part1209 : MoveTable := (.node moves2Part1205 moves2Part1208)
/-- Generated certificate helper. -/
noncomputable def moves2Part1210 : MoveTable := (.node moves2Part1202 moves2Part1209)
/-- Generated certificate helper. -/
noncomputable def moves2Part1211 : MoveTable := (.node moves2Part1195 moves2Part1210)
/-- Generated certificate helper. -/
noncomputable def moves2Part1212 : MoveTable := (.node moves2Part1180 moves2Part1211)
/-- Generated certificate helper. -/
noncomputable def moves2Part1213 : MoveTable := (.leaf (⟨9, 19, (8, 0, 0), ((3, -22, -6), (18, 6,
    -13), (-14, 3, -18)),
    0x2d, 0x152e0, 0x14472e0c31c6811409885ed, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1214 : MoveTable := (.leaf (⟨5, 3, (15, 0, 0), ((-3, 14, -18), (6,
    18, 13), (-22, 3, 6)), 0xd2, 0x4ad1, 0x1c11280562d11491f0334e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1215 : MoveTable := (.node moves2Part1213 moves2Part1214)
/-- Generated certificate helper. -/
noncomputable def moves2Part1216 : MoveTable := (.leaf (⟨5, 0,
    (15, 0, 0), ((-3, 18, 14), (22, 6, -3), (6, -13, 18)), 0x36, 0xc15a,
    0x1a3221d10302f3414b29c49, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1217 : MoveTable := (.leaf (⟨0, 19, (15, 0, 0), ((-3, 6, -22), (-18,
    13, 6), (14,
    18, 3)), 0xc6, 0x1560c, 0x1443406e42cec009250b62f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1218 : MoveTable := (.node moves2Part1216 moves2Part1217)
/-- Generated certificate helper. -/
noncomputable def moves2Part1219 : MoveTable := (.node moves2Part1215 moves2Part1218)
/-- Generated certificate helper. -/
noncomputable def moves2Part1220 : MoveTable := (.leaf (⟨3, 23, (8, 0,
    0), ((3, 6, -22), (-14, 18, 3), (-18, -13, -6)), 0x36, 0x1d811, 0x125419eb506043b462645c0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1221 : MoveTable := (.leaf (⟨7, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1,
    0x1e26812182d447222560ce6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1222 : MoveTable := (.node moves2Part1220 moves2Part1221)
/-- Generated certificate helper. -/
noncomputable def moves2Part1223 : MoveTable := (.leaf (⟨7, 3, (8, 0, 0), ((3, 14, -18), (-6, 18,
    13),
    (22, 3, 6)), 0x87, 0x429d, 0x1c18a16c2814283c8919da6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1224 : MoveTable := (.leaf (⟨7, 23, (15, 0, 0), ((-3,
    -22, -6), (14, 3, -18), (18, -6, 13)), 0xe1, 0x1d508, 0x125584c4441ea688e373011, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1225 : MoveTable := (.node moves2Part1223 moves2Part1224)
/-- Generated certificate helper. -/
noncomputable def moves2Part1226 : MoveTable := (.node moves2Part1222 moves2Part1225)
/-- Generated certificate helper. -/
noncomputable def moves2Part1227 : MoveTable := (.node moves2Part1219 moves2Part1226)
/-- Generated certificate helper. -/
noncomputable def moves2Part1228 : MoveTable := (.leaf (⟨10, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0x2d1c006515047098f3a571, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1229 : MoveTable := (.leaf (⟨9, 14, (16, 0, 0), ((13, -6, 18), (-18,
    3, 14), (6, 22, 3)), 0x72, 0x2205d, 0xf40542244c54ada3640ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1230 : MoveTable := (.node moves2Part1228 moves2Part1229)
/-- Generated certificate helper. -/
noncomputable def moves2Part1231 : MoveTable := (.leaf (⟨8, 10, (16,
    0, 0), ((13, 6, -18), (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0x2d316041a00a13dcc59e29,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1232 : MoveTable := (.leaf (⟨4, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x693308e386025bc0d8a145, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1233 : MoveTable := (.node moves2Part1231 moves2Part1232)
/-- Generated certificate helper. -/
noncomputable def moves2Part1234 : MoveTable := (.node moves2Part1230 moves2Part1233)
/-- Generated certificate helper. -/
noncomputable def moves2Part1235 : MoveTable := (.leaf (⟨10, 12, (16, 0, 0), ((13, 6, 18), (6,
    -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x18221cb148d60705af540c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1236 : MoveTable := (.leaf (⟨4, 13, (7, 0,
    0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0x10369de5118317298082d24, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1237 : MoveTable := (.node moves2Part1235 moves2Part1236)
/-- Generated certificate helper. -/
noncomputable def moves2Part1238 : MoveTable := (.leaf (⟨3, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350,
    0x18288ce022ca90bdcd32910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1239 : MoveTable := (.leaf (⟨6, 12, (16, 0, 0), ((13, -6, -18), (6,
    22, -3), (18,
    -3, 14)), 0xb1, 0x1c445, 0x18202c69894e47b42e41a0a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1240 : MoveTable := (.node moves2Part1238 moves2Part1239)
/-- Generated certificate helper. -/
noncomputable def moves2Part1241 : MoveTable := (.node moves2Part1237 moves2Part1240)
/-- Generated certificate helper. -/
noncomputable def moves2Part1242 : MoveTable := (.node moves2Part1234 moves2Part1241)
/-- Generated certificate helper. -/
noncomputable def moves2Part1243 : MoveTable := (.node moves2Part1227 moves2Part1242)
/-- Generated certificate helper. -/
noncomputable def moves2Part1244 : MoveTable := (.leaf (⟨9, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b, 0x2205d,
    0xa5c50f11c69641a50b8c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1245 : MoveTable := (.leaf (⟨8, 5, (8, 0, 0), ((3, 22, -6), (18, -6,
    -13), (14, 3,
    18)), 0x87, 0x210ea, 0xab1a4e68b5ea02024609d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1246 : MoveTable := (.node moves2Part1244 moves2Part1245)
/-- Generated certificate helper. -/
noncomputable def moves2Part1247 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((3, 6,
    22), (-14, 18, -3), (18, 13, -6)), 0x9c, 0x23a42, 0x883a54e12cb1618236be00, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1248 : MoveTable := (.leaf (⟨3,
    3, (8, 0, 0), ((3, 18, -14), (-6, -13, -18), (22, -6, -3)), 0xc6, 0x2074a,
    0x2e03048544ab4bc9069867, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1249 : MoveTable := (.node moves2Part1247 moves2Part1248)
/-- Generated certificate helper. -/
noncomputable def moves2Part1250 : MoveTable := (.node moves2Part1246 moves2Part1249)
/-- Generated certificate helper. -/
noncomputable def moves2Part1251 : MoveTable := (.leaf (⟨1, 17, (15, 0, 0), ((-3, 18, -14),
    (-22, -6, -3), (6, -13, -18)), 0x63, 0x29622, 0xb71a0850d21891ac388af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1252 : MoveTable := (.leaf (⟨0, 23,
    (15, 0, 0), ((-3, 6, 22), (14, 18, -3), (18, -13, 6)), 0x63, 0x2b214,
    0xa9811417ad06188ed045cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1253 : MoveTable := (.node moves2Part1251 moves2Part1252)
/-- Generated certificate helper. -/
noncomputable def moves2Part1254 : MoveTable := (.leaf (⟨7, 16, (15, 0, 0), ((-3, 22, -6), (-14,
    3,
    18), (-18, -6, -13)), 0xe1, 0x28711, 0xce435f029d82201418ac69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1255 : MoveTable := (.leaf (⟨6, 3, (15, 0, 0),
    ((-3, 14, 18), (6, 18, -13), (-22, 3, -6)), 0x78, 0x20a99, 0x2e508a05b2282260f31da3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1256 : MoveTable := (.node moves2Part1254 moves2Part1255)
/-- Generated certificate helper. -/
noncomputable def moves2Part1257 : MoveTable := (.node moves2Part1253 moves2Part1256)
/-- Generated certificate helper. -/
noncomputable def moves2Part1258 : MoveTable := (.node moves2Part1250 moves2Part1257)
/-- Generated certificate helper. -/
noncomputable def moves2Part1259 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1261 : MoveTable := (.node moves2Part1259 moves2Part1260)
/-- Generated certificate helper. -/
noncomputable def moves2Part1262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1264 : MoveTable := (.node moves2Part1262 moves2Part1263)
/-- Generated certificate helper. -/
noncomputable def moves2Part1265 : MoveTable := (.node moves2Part1261 moves2Part1264)
/-- Generated certificate helper. -/
noncomputable def moves2Part1266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1268 : MoveTable := (.node moves2Part1266 moves2Part1267)
/-- Generated certificate helper. -/
noncomputable def moves2Part1269 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1271 : MoveTable := (.node moves2Part1269 moves2Part1270)
/-- Generated certificate helper. -/
noncomputable def moves2Part1272 : MoveTable := (.node moves2Part1268 moves2Part1271)
/-- Generated certificate helper. -/
noncomputable def moves2Part1273 : MoveTable := (.node moves2Part1265 moves2Part1272)
/-- Generated certificate helper. -/
noncomputable def moves2Part1274 : MoveTable := (.node moves2Part1258 moves2Part1273)
/-- Generated certificate helper. -/
noncomputable def moves2Part1275 : MoveTable := (.node moves2Part1243 moves2Part1274)
/-- Generated certificate helper. -/
noncomputable def moves2Part1276 : MoveTable := (.node moves2Part1212 moves2Part1275)
/-- Generated certificate helper. -/
noncomputable def moves2Part1277 : MoveTable := (.node moves2Part1149 moves2Part1276)
/-- Generated certificate helper. -/
noncomputable def moves2Part1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1,
    -2, -2), (2, 2, -1), (2, -1, 2)), 0, 0x1306c, 0x1cb0b4107a62c38864520a6,
    0x22aefad0b24ac730b22d320ee85802⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1279 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2,
    -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1280 : MoveTable := (.node moves2Part1278 moves2Part1279)
/-- Generated certificate helper. -/
noncomputable def moves2Part1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1,
    -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1283 : MoveTable := (.node moves2Part1281 moves2Part1282)
/-- Generated certificate helper. -/
noncomputable def moves2Part1284 : MoveTable := (.node moves2Part1280 moves2Part1283)
/-- Generated certificate helper. -/
noncomputable def moves2Part1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1287 : MoveTable := (.node moves2Part1285 moves2Part1286)
/-- Generated certificate helper. -/
noncomputable def moves2Part1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1290 : MoveTable := (.node moves2Part1288 moves2Part1289)
/-- Generated certificate helper. -/
noncomputable def moves2Part1291 : MoveTable := (.node moves2Part1287 moves2Part1290)
/-- Generated certificate helper. -/
noncomputable def moves2Part1292 : MoveTable := (.node moves2Part1284 moves2Part1291)
/-- Generated certificate helper. -/
noncomputable def moves2Part1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1295 : MoveTable := (.node moves2Part1293 moves2Part1294)
/-- Generated certificate helper. -/
noncomputable def moves2Part1296 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1298 : MoveTable := (.node moves2Part1296 moves2Part1297)
/-- Generated certificate helper. -/
noncomputable def moves2Part1299 : MoveTable := (.node moves2Part1295 moves2Part1298)
/-- Generated certificate helper. -/
noncomputable def moves2Part1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1302 : MoveTable := (.node moves2Part1300 moves2Part1301)
/-- Generated certificate helper. -/
noncomputable def moves2Part1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1305 : MoveTable := (.node moves2Part1303 moves2Part1304)
/-- Generated certificate helper. -/
noncomputable def moves2Part1306 : MoveTable := (.node moves2Part1302 moves2Part1305)
/-- Generated certificate helper. -/
noncomputable def moves2Part1307 : MoveTable := (.node moves2Part1299 moves2Part1306)
/-- Generated certificate helper. -/
noncomputable def moves2Part1308 : MoveTable := (.node moves2Part1292 moves2Part1307)
/-- Generated certificate helper. -/
noncomputable def moves2Part1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1311 : MoveTable := (.node moves2Part1309 moves2Part1310)
/-- Generated certificate helper. -/
noncomputable def moves2Part1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1313 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1314 : MoveTable := (.node moves2Part1312 moves2Part1313)
/-- Generated certificate helper. -/
noncomputable def moves2Part1315 : MoveTable := (.node moves2Part1311 moves2Part1314)
/-- Generated certificate helper. -/
noncomputable def moves2Part1316 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1318 : MoveTable := (.node moves2Part1316 moves2Part1317)
/-- Generated certificate helper. -/
noncomputable def moves2Part1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1321 : MoveTable := (.node moves2Part1319 moves2Part1320)
/-- Generated certificate helper. -/
noncomputable def moves2Part1322 : MoveTable := (.node moves2Part1318 moves2Part1321)
/-- Generated certificate helper. -/
noncomputable def moves2Part1323 : MoveTable := (.node moves2Part1315 moves2Part1322)
/-- Generated certificate helper. -/
noncomputable def moves2Part1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1326 : MoveTable := (.node moves2Part1324 moves2Part1325)
/-- Generated certificate helper. -/
noncomputable def moves2Part1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1328 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1329 : MoveTable := (.node moves2Part1327 moves2Part1328)
/-- Generated certificate helper. -/
noncomputable def moves2Part1330 : MoveTable := (.node moves2Part1326 moves2Part1329)
/-- Generated certificate helper. -/
noncomputable def moves2Part1331 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1333 : MoveTable := (.node moves2Part1331 moves2Part1332)
/-- Generated certificate helper. -/
noncomputable def moves2Part1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1336 : MoveTable := (.node moves2Part1334 moves2Part1335)
/-- Generated certificate helper. -/
noncomputable def moves2Part1337 : MoveTable := (.node moves2Part1333 moves2Part1336)
/-- Generated certificate helper. -/
noncomputable def moves2Part1338 : MoveTable := (.node moves2Part1330 moves2Part1337)
/-- Generated certificate helper. -/
noncomputable def moves2Part1339 : MoveTable := (.node moves2Part1323 moves2Part1338)
/-- Generated certificate helper. -/
noncomputable def moves2Part1340 : MoveTable := (.node moves2Part1308 moves2Part1339)
/-- Generated certificate helper. -/
noncomputable def moves2Part1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1342 : MoveTable := (.leaf (⟨7,
    0, (2, 0, 0), ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f,
    0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1343 : MoveTable := (.node moves2Part1341 moves2Part1342)
/-- Generated certificate helper. -/
noncomputable def moves2Part1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0, 0x8532182684e982a2b78c0e, 0xb54277cd885c24233684182372a5ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1345 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1346 : MoveTable := (.node moves2Part1344 moves2Part1345)
/-- Generated certificate helper. -/
noncomputable def moves2Part1347 : MoveTable := (.node moves2Part1343 moves2Part1346)
/-- Generated certificate helper. -/
noncomputable def moves2Part1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0, 0), (0,
    4, -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0,
    0x2302080530c27525cd5a1ec, 0x1942701844946d57b9ac4428954eeb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1350 : MoveTable := (.node moves2Part1348 moves2Part1349)
/-- Generated certificate helper. -/
noncomputable def moves2Part1351 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1353 : MoveTable := (.node moves2Part1351 moves2Part1352)
/-- Generated certificate helper. -/
noncomputable def moves2Part1354 : MoveTable := (.node moves2Part1350 moves2Part1353)
/-- Generated certificate helper. -/
noncomputable def moves2Part1355 : MoveTable := (.node moves2Part1347 moves2Part1354)
/-- Generated certificate helper. -/
noncomputable def moves2Part1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1358 : MoveTable := (.node moves2Part1356 moves2Part1357)
/-- Generated certificate helper. -/
noncomputable def moves2Part1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1361 : MoveTable := (.node moves2Part1359 moves2Part1360)
/-- Generated certificate helper. -/
noncomputable def moves2Part1362 : MoveTable := (.node moves2Part1358 moves2Part1361)
/-- Generated certificate helper. -/
noncomputable def moves2Part1363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1364 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1365 : MoveTable := (.node moves2Part1363 moves2Part1364)
/-- Generated certificate helper. -/
noncomputable def moves2Part1366 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1368 : MoveTable := (.node moves2Part1366 moves2Part1367)
/-- Generated certificate helper. -/
noncomputable def moves2Part1369 : MoveTable := (.node moves2Part1365 moves2Part1368)
/-- Generated certificate helper. -/
noncomputable def moves2Part1370 : MoveTable := (.node moves2Part1362 moves2Part1369)
/-- Generated certificate helper. -/
noncomputable def moves2Part1371 : MoveTable := (.node moves2Part1355 moves2Part1370)
/-- Generated certificate helper. -/
noncomputable def moves2Part1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1374 : MoveTable := (.node moves2Part1372 moves2Part1373)
/-- Generated certificate helper. -/
noncomputable def moves2Part1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1377 : MoveTable := (.node moves2Part1375 moves2Part1376)
/-- Generated certificate helper. -/
noncomputable def moves2Part1378 : MoveTable := (.node moves2Part1374 moves2Part1377)
/-- Generated certificate helper. -/
noncomputable def moves2Part1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1381 : MoveTable := (.node moves2Part1379 moves2Part1380)
/-- Generated certificate helper. -/
noncomputable def moves2Part1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1384 : MoveTable := (.node moves2Part1382 moves2Part1383)
/-- Generated certificate helper. -/
noncomputable def moves2Part1385 : MoveTable := (.node moves2Part1381 moves2Part1384)
/-- Generated certificate helper. -/
noncomputable def moves2Part1386 : MoveTable := (.node moves2Part1378 moves2Part1385)
/-- Generated certificate helper. -/
noncomputable def moves2Part1387 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1389 : MoveTable := (.node moves2Part1387 moves2Part1388)
/-- Generated certificate helper. -/
noncomputable def moves2Part1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1392 : MoveTable := (.node moves2Part1390 moves2Part1391)
/-- Generated certificate helper. -/
noncomputable def moves2Part1393 : MoveTable := (.node moves2Part1389 moves2Part1392)
/-- Generated certificate helper. -/
noncomputable def moves2Part1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1396 : MoveTable := (.node moves2Part1394 moves2Part1395)
/-- Generated certificate helper. -/
noncomputable def moves2Part1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1399 : MoveTable := (.node moves2Part1397 moves2Part1398)
/-- Generated certificate helper. -/
noncomputable def moves2Part1400 : MoveTable := (.node moves2Part1396 moves2Part1399)
/-- Generated certificate helper. -/
noncomputable def moves2Part1401 : MoveTable := (.node moves2Part1393 moves2Part1400)
/-- Generated certificate helper. -/
noncomputable def moves2Part1402 : MoveTable := (.node moves2Part1386 moves2Part1401)
/-- Generated certificate helper. -/
noncomputable def moves2Part1403 : MoveTable := (.node moves2Part1371 moves2Part1402)
/-- Generated certificate helper. -/
noncomputable def moves2Part1404 : MoveTable := (.node moves2Part1340 moves2Part1403)
/-- Generated certificate helper. -/
noncomputable def moves2Part1405 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1ca2fa196850033b95966b8503a6a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1406 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15, 0, -8), (8, 0,
    -15), (0,
    17, 0)), 0x63, 0xa8c5, 0, 0x4c08eab4e2b15979802a33d1258e91⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1407 : MoveTable := (.node moves2Part1405 moves2Part1406)
/-- Generated certificate helper. -/
noncomputable def moves2Part1408 : MoveTable := (.leaf (⟨5, 3, (8, 0,
    0), ((15, 0, -8), (-8, 0, -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x11db571209bb0b6504138d06b921e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1409 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8,
    -15, 0)), 0xd2, 0x1832a, 0, 0x7b28640cf10ceae22e02b01b22dd49⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1410 : MoveTable := (.node moves2Part1408 moves2Part1409)
/-- Generated certificate helper. -/
noncomputable def moves2Part1411 : MoveTable := (.node moves2Part1407 moves2Part1410)
/-- Generated certificate helper. -/
noncomputable def moves2Part1412 : MoveTable := (.leaf (⟨5, 4,
    (1, 0, 0), ((1, 12, 12), (12, 8, -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x5118f9a611a08f505e466a0762b82b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1413 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8),
    (-12, -8, -9)), 0x72, 0x8ae2, 0, 0xa3ee9b0d4c04e45a9c30110ce42db1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1414 : MoveTable := (.node moves2Part1412 moves2Part1413)
/-- Generated certificate helper. -/
noncomputable def moves2Part1415 : MoveTable := (.leaf (⟨9, 7,
    (1, 0, 0), ((1, -12, 12), (-12, 8, 9), (-12, -9, -8)), 0x4e, 0x1754, 0,
    0x5ba246890681c352ce401a58f552d7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1416 : MoveTable := (.leaf (⟨11, 7, (16, 0, 0), ((-1, 12, 12), (12,
    -8, 9),
    (12, 9, -8)), 0x1b, 0x86ac, 0, 0xb5d5463c69900b30d607419a28916e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1417 : MoveTable := (.node moves2Part1415 moves2Part1416)
/-- Generated certificate helper. -/
noncomputable def moves2Part1418 : MoveTable := (.node moves2Part1414 moves2Part1417)
/-- Generated certificate helper. -/
noncomputable def moves2Part1419 : MoveTable := (.node moves2Part1411 moves2Part1418)
/-- Generated certificate helper. -/
noncomputable def moves2Part1420 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x125973216fa0067704959954d8da12⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1421 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, 12, -8), (-8,
    -12, -9),
    (12, 1, -12)), 0x9c, 0x13948, 0, 0x100836a8d789d34b54327ae6c4160e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1422 : MoveTable := (.node moves2Part1420 moves2Part1421)
/-- Generated certificate helper. -/
noncomputable def moves2Part1423 : MoveTable := (.leaf (⟨3, 14,
    (2, 0, 0), ((9, -8, -12), (12, 12, 1), (-8, 9, -12)), 0x78, 0x1754, 0,
    0xb364584e2aa848e3807445de9588cc⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1424 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0), ((-9, 8, -12), (-8, 9,
    12),
    (12, 12, -1)), 0x1e, 0x1a225, 0, 0x9a1f05b985b06b28a4f42344605c6a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1425 : MoveTable := (.node moves2Part1423 moves2Part1424)
/-- Generated certificate helper. -/
noncomputable def moves2Part1426 : MoveTable := (.node moves2Part1422 moves2Part1425)
/-- Generated certificate helper. -/
noncomputable def moves2Part1427 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, -8, 12), (-8,
    -9, -12), (12, -12, 1)), 0xb4, 0x1ab01, 0,
    0x2b1cb83d1395436a1d3150ee0309a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1428 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12),
    (-12, 12, 1)), 0xe1, 0x13a21, 0, 0x690c2b81434c6870da5544e0f72cac⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1429 : MoveTable := (.node moves2Part1427 moves2Part1428)
/-- Generated certificate helper. -/
noncomputable def moves2Part1430 : MoveTable := (.leaf (⟨3, 12,
    (15, 0, 0), ((-9, -12, 8), (-8, 12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0xb994d19002a24f1906b6740a864d6f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1431 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 12, 8), (8, -12,
    9),
    (-12, 1, 12)), 0xc9, 0x1a14c, 0, 0x5bd932a1d0ada413c68900864536e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1432 : MoveTable := (.node moves2Part1430 moves2Part1431)
/-- Generated certificate helper. -/
noncomputable def moves2Part1433 : MoveTable := (.node moves2Part1429 moves2Part1432)
/-- Generated certificate helper. -/
noncomputable def moves2Part1434 : MoveTable := (.node moves2Part1426 moves2Part1433)
/-- Generated certificate helper. -/
noncomputable def moves2Part1435 : MoveTable := (.node moves2Part1419 moves2Part1434)
/-- Generated certificate helper. -/
noncomputable def moves2Part1436 : MoveTable := (.leaf (⟨4, 16, (0, 9, 0), ((17, 0, 0), (0, -15,
    -8), (0, -8, 15)), 0x27, 0x254c1, 0,
    0x446aa4cacb31441852771bdc03b584⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1437 : MoveTable := (.leaf (⟨4, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0,
    15, -8)), 0x1b, 0x2c688, 0, 0x6808f60ceebd2700944692971b2135⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1438 : MoveTable := (.node moves2Part1436 moves2Part1437)
/-- Generated certificate helper. -/
noncomputable def moves2Part1439 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1440 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1441 : MoveTable := (.node moves2Part1439 moves2Part1440)
/-- Generated certificate helper. -/
noncomputable def moves2Part1442 : MoveTable := (.node moves2Part1438 moves2Part1441)
/-- Generated certificate helper. -/
noncomputable def moves2Part1443 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1445 : MoveTable := (.node moves2Part1443 moves2Part1444)
/-- Generated certificate helper. -/
noncomputable def moves2Part1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1448 : MoveTable := (.node moves2Part1446 moves2Part1447)
/-- Generated certificate helper. -/
noncomputable def moves2Part1449 : MoveTable := (.node moves2Part1445 moves2Part1448)
/-- Generated certificate helper. -/
noncomputable def moves2Part1450 : MoveTable := (.node moves2Part1442 moves2Part1449)
/-- Generated certificate helper. -/
noncomputable def moves2Part1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1452 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1453 : MoveTable := (.node moves2Part1451 moves2Part1452)
/-- Generated certificate helper. -/
noncomputable def moves2Part1454 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1456 : MoveTable := (.node moves2Part1454 moves2Part1455)
/-- Generated certificate helper. -/
noncomputable def moves2Part1457 : MoveTable := (.node moves2Part1453 moves2Part1456)
/-- Generated certificate helper. -/
noncomputable def moves2Part1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1460 : MoveTable := (.node moves2Part1458 moves2Part1459)
/-- Generated certificate helper. -/
noncomputable def moves2Part1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1463 : MoveTable := (.node moves2Part1461 moves2Part1462)
/-- Generated certificate helper. -/
noncomputable def moves2Part1464 : MoveTable := (.node moves2Part1460 moves2Part1463)
/-- Generated certificate helper. -/
noncomputable def moves2Part1465 : MoveTable := (.node moves2Part1457 moves2Part1464)
/-- Generated certificate helper. -/
noncomputable def moves2Part1466 : MoveTable := (.node moves2Part1450 moves2Part1465)
/-- Generated certificate helper. -/
noncomputable def moves2Part1467 : MoveTable := (.node moves2Part1435 moves2Part1466)
/-- Generated certificate helper. -/
noncomputable def moves2Part1468 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0), ((-3, 22, 6), (18, 6,
    -13), (14, -3, 18)),
    0x87, 0x1422b, 0x1864362a2140e11c6f8052b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1469 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, -14, 18), (-22,
    3, 6), (6, 18, 13)), 0x1e, 0x15843, 0x18303c45725b059d5132081, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1470 : MoveTable := (.node moves2Part1468 moves2Part1469)
/-- Generated certificate helper. -/
noncomputable def moves2Part1471 : MoveTable := (.leaf (⟨1, 0,
    (15, 0, 0), ((-3, 18, 14), (22, 6, -3), (6, -13, 18)), 0x36, 0xc15a,
    0x1a3221d10302f3414b29c49, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1472 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0), ((-3, 6, -22), (14, 18,
    3), (-18,
    13, 6)), 0xc9, 0x1c445, 0x1042c44b538e908d8603e0d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1473 : MoveTable := (.node moves2Part1471 moves2Part1472)
/-- Generated certificate helper. -/
noncomputable def moves2Part1474 : MoveTable := (.node moves2Part1470 moves2Part1473)
/-- Generated certificate helper. -/
noncomputable def moves2Part1475 : MoveTable := (.leaf (⟨6, 6, (8, 0,
    0), ((3, 6, -22), (14, -18, -3), (-18, -13, -6)), 0x9c, 0x4ad1, 0x1e77112d606262ac0254103,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1476 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1,
    0x1e26812182d447222560ce6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1477 : MoveTable := (.node moves2Part1475 moves2Part1476)
/-- Generated certificate helper. -/
noncomputable def moves2Part1478 : MoveTable := (.leaf (⟨6, 21, (15, 0, 0), ((-3, -14, 18), (6,
    -18,
    -13), (22, 3, 6)), 0xd2, 0x545c, 0x1e28254d201618b8a819987, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1479 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0),
    ((3, 22, 6), (-14, -3, 18), (18, -6, 13)), 0xb4, 0x1c350, 0x104508e54c5cb604c37b410, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1480 : MoveTable := (.node moves2Part1478 moves2Part1479)
/-- Generated certificate helper. -/
noncomputable def moves2Part1481 : MoveTable := (.node moves2Part1477 moves2Part1480)
/-- Generated certificate helper. -/
noncomputable def moves2Part1482 : MoveTable := (.node moves2Part1474 moves2Part1481)
/-- Generated certificate helper. -/
noncomputable def moves2Part1483 : MoveTable := (.leaf (⟨11, 13, (16, 0, 0), ((13, -18, -6), (18,
    14, -3), (-6, 3, -22)),
    0x1b, 0x210ea, 0x680c446795a7601ca22d30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1484 : MoveTable := (.leaf (⟨5, 9, (7, 0, 0), ((-13, 6, -18), (6,
    22, 3), (-18, 3, 14)), 0x4e, 0x284cc, 0x4a68de03c0c55a5017448c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1485 : MoveTable := (.node moves2Part1483 moves2Part1484)
/-- Generated certificate helper. -/
noncomputable def moves2Part1486 : MoveTable := (.leaf (⟨2, 11,
    (7, 0, 0), ((-13, -6, 18), (-18, -3, -14), (-6, 22, 3)), 0x27, 0x2a80b,
    0x69392061302e02daf4162a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1487 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3,
    -22)), 0xb1, 0x2a318, 0x693308e386025bc0d8a145, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1488 : MoveTable := (.node moves2Part1486 moves2Part1487)
/-- Generated certificate helper. -/
noncomputable def moves2Part1489 : MoveTable := (.node moves2Part1485 moves2Part1488)
/-- Generated certificate helper. -/
noncomputable def moves2Part1490 : MoveTable := (.leaf (⟨7, 11, (16, 0,
    0), ((13, 6, 18), (18, 3, -14), (6, -22, 3)), 0x8d, 0x15843, 0x12321cd0609c1581ed444aa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1491 : MoveTable := (.leaf (⟨5, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x10369de5118317298082d24, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1492 : MoveTable := (.node moves2Part1490 moves2Part1491)
/-- Generated certificate helper. -/
noncomputable def moves2Part1493 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, 18, -6), (-18,
    -14,
    -3), (-6, 3, 22)), 0x1b, 0x15119, 0x123808e1238cc0356f2a151, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1494 : MoveTable := (.leaf (⟨11, 9, (16, 0, 0),
    ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x1421b40f81ca64ac287122c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1495 : MoveTable := (.node moves2Part1493 moves2Part1494)
/-- Generated certificate helper. -/
noncomputable def moves2Part1496 : MoveTable := (.node moves2Part1492 moves2Part1495)
/-- Generated certificate helper. -/
noncomputable def moves2Part1497 : MoveTable := (.node moves2Part1489 moves2Part1496)
/-- Generated certificate helper. -/
noncomputable def moves2Part1498 : MoveTable := (.node moves2Part1482 moves2Part1497)
/-- Generated certificate helper. -/
noncomputable def moves2Part1499 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (-22, -3,
    6)), 0x78, 0x284cc, 0x4f4c1aa0102b745051b0c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1500 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0), ((-3, -22, 6),
    (14, 3, 18), (-18, 6, 13)), 0xe1, 0x232a8, 0x88128a78a56e0b066781b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1501 : MoveTable := (.node moves2Part1499 moves2Part1500)
/-- Generated certificate helper. -/
noncomputable def moves2Part1502 : MoveTable := (.leaf (⟨7,
    1, (8, 0, 0), ((3, 6, 22), (-14, 18, -3), (18, 13, -6)), 0x9c, 0x23a42,
    0x883a54e12cb1618236be00, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1503 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (6, 13,
    18)), 0x36, 0x2a318, 0x6c1380d7c0a95a8f141824, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1504 : MoveTable := (.node moves2Part1502 moves2Part1503)
/-- Generated certificate helper. -/
noncomputable def moves2Part1505 : MoveTable := (.node moves2Part1501 moves2Part1504)
/-- Generated certificate helper. -/
noncomputable def moves2Part1506 : MoveTable := (.leaf (⟨6, 21, (15, 0,
    0), ((-3, 18, -14), (6, -13, -18), (22, 6, 3)), 0xc6, 0x282a3, 0x4f5120b485a0895c830cec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1507 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14, 18, -3)), 0x93, 0x2205d,
    0xcc891006b94510cef0c169, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1508 : MoveTable := (.node moves2Part1506 moves2Part1507)
/-- Generated certificate helper. -/
noncomputable def moves2Part1509 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18),
    (-18, -6, -13)), 0xb4, 0x2074a, 0xef4b1d1219a12816282868, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1510 : MoveTable := (.leaf (⟨1, 21, (15, 0, 0),
    ((-3, 14, 18), (6, 18, -13), (22, -3, 6)), 0x2d, 0x2885a, 0x4f58480536092a22e39983, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1511 : MoveTable := (.node moves2Part1509 moves2Part1510)
/-- Generated certificate helper. -/
noncomputable def moves2Part1512 : MoveTable := (.node moves2Part1508 moves2Part1511)
/-- Generated certificate helper. -/
noncomputable def moves2Part1513 : MoveTable := (.node moves2Part1505 moves2Part1512)
/-- Generated certificate helper. -/
noncomputable def moves2Part1514 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1516 : MoveTable := (.node moves2Part1514 moves2Part1515)
/-- Generated certificate helper. -/
noncomputable def moves2Part1517 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1519 : MoveTable := (.node moves2Part1517 moves2Part1518)
/-- Generated certificate helper. -/
noncomputable def moves2Part1520 : MoveTable := (.node moves2Part1516 moves2Part1519)
/-- Generated certificate helper. -/
noncomputable def moves2Part1521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1523 : MoveTable := (.node moves2Part1521 moves2Part1522)
/-- Generated certificate helper. -/
noncomputable def moves2Part1524 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1526 : MoveTable := (.node moves2Part1524 moves2Part1525)
/-- Generated certificate helper. -/
noncomputable def moves2Part1527 : MoveTable := (.node moves2Part1523 moves2Part1526)
/-- Generated certificate helper. -/
noncomputable def moves2Part1528 : MoveTable := (.node moves2Part1520 moves2Part1527)
/-- Generated certificate helper. -/
noncomputable def moves2Part1529 : MoveTable := (.node moves2Part1513 moves2Part1528)
/-- Generated certificate helper. -/
noncomputable def moves2Part1530 : MoveTable := (.node moves2Part1498 moves2Part1529)
/-- Generated certificate helper. -/
noncomputable def moves2Part1531 : MoveTable := (.node moves2Part1467 moves2Part1530)
/-- Generated certificate helper. -/
noncomputable def moves2Part1532 : MoveTable := (.node moves2Part1404 moves2Part1531)
/-- Generated certificate helper. -/
noncomputable def moves2Part1533 : MoveTable := (.node moves2Part1277 moves2Part1532)
/-- Generated certificate helper. -/
noncomputable def moves2Part1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0),
    ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1535 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127, 0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1536 : MoveTable := (.node moves2Part1534 moves2Part1535)
/-- Generated certificate helper. -/
noncomputable def moves2Part1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2,
    0x12c8394b1446809c80334af, 0x64d3518a12451447b8d66c56509c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1,
    -2, -2), (-2, 2, -1), (2, 1, -2)), 0, 0xbb10, 0x1ea6c10e8818228c263912b,
    0x24c43485922d5af59d57a5806445d0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1539 : MoveTable := (.node moves2Part1537 moves2Part1538)
/-- Generated certificate helper. -/
noncomputable def moves2Part1540 : MoveTable := (.node moves2Part1536 moves2Part1539)
/-- Generated certificate helper. -/
noncomputable def moves2Part1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1543 : MoveTable := (.node moves2Part1541 moves2Part1542)
/-- Generated certificate helper. -/
noncomputable def moves2Part1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1546 : MoveTable := (.node moves2Part1544 moves2Part1545)
/-- Generated certificate helper. -/
noncomputable def moves2Part1547 : MoveTable := (.node moves2Part1543 moves2Part1546)
/-- Generated certificate helper. -/
noncomputable def moves2Part1548 : MoveTable := (.node moves2Part1540 moves2Part1547)
/-- Generated certificate helper. -/
noncomputable def moves2Part1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1551 : MoveTable := (.node moves2Part1549 moves2Part1550)
/-- Generated certificate helper. -/
noncomputable def moves2Part1552 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1554 : MoveTable := (.node moves2Part1552 moves2Part1553)
/-- Generated certificate helper. -/
noncomputable def moves2Part1555 : MoveTable := (.node moves2Part1551 moves2Part1554)
/-- Generated certificate helper. -/
noncomputable def moves2Part1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1558 : MoveTable := (.node moves2Part1556 moves2Part1557)
/-- Generated certificate helper. -/
noncomputable def moves2Part1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1561 : MoveTable := (.node moves2Part1559 moves2Part1560)
/-- Generated certificate helper. -/
noncomputable def moves2Part1562 : MoveTable := (.node moves2Part1558 moves2Part1561)
/-- Generated certificate helper. -/
noncomputable def moves2Part1563 : MoveTable := (.node moves2Part1555 moves2Part1562)
/-- Generated certificate helper. -/
noncomputable def moves2Part1564 : MoveTable := (.node moves2Part1548 moves2Part1563)
/-- Generated certificate helper. -/
noncomputable def moves2Part1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1567 : MoveTable := (.node moves2Part1565 moves2Part1566)
/-- Generated certificate helper. -/
noncomputable def moves2Part1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1569 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1570 : MoveTable := (.node moves2Part1568 moves2Part1569)
/-- Generated certificate helper. -/
noncomputable def moves2Part1571 : MoveTable := (.node moves2Part1567 moves2Part1570)
/-- Generated certificate helper. -/
noncomputable def moves2Part1572 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1574 : MoveTable := (.node moves2Part1572 moves2Part1573)
/-- Generated certificate helper. -/
noncomputable def moves2Part1575 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1577 : MoveTable := (.node moves2Part1575 moves2Part1576)
/-- Generated certificate helper. -/
noncomputable def moves2Part1578 : MoveTable := (.node moves2Part1574 moves2Part1577)
/-- Generated certificate helper. -/
noncomputable def moves2Part1579 : MoveTable := (.node moves2Part1571 moves2Part1578)
/-- Generated certificate helper. -/
noncomputable def moves2Part1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1582 : MoveTable := (.node moves2Part1580 moves2Part1581)
/-- Generated certificate helper. -/
noncomputable def moves2Part1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1584 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1585 : MoveTable := (.node moves2Part1583 moves2Part1584)
/-- Generated certificate helper. -/
noncomputable def moves2Part1586 : MoveTable := (.node moves2Part1582 moves2Part1585)
/-- Generated certificate helper. -/
noncomputable def moves2Part1587 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1589 : MoveTable := (.node moves2Part1587 moves2Part1588)
/-- Generated certificate helper. -/
noncomputable def moves2Part1590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1592 : MoveTable := (.node moves2Part1590 moves2Part1591)
/-- Generated certificate helper. -/
noncomputable def moves2Part1593 : MoveTable := (.node moves2Part1589 moves2Part1592)
/-- Generated certificate helper. -/
noncomputable def moves2Part1594 : MoveTable := (.node moves2Part1586 moves2Part1593)
/-- Generated certificate helper. -/
noncomputable def moves2Part1595 : MoveTable := (.node moves2Part1579 moves2Part1594)
/-- Generated certificate helper. -/
noncomputable def moves2Part1596 : MoveTable := (.node moves2Part1564 moves2Part1595)
/-- Generated certificate helper. -/
noncomputable def moves2Part1597 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981, 0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0, -3)), 0x93, 0, 0xa76980e1a1647c5305082c,
    0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1599 : MoveTable := (.node moves2Part1597 moves2Part1598)
/-- Generated certificate helper. -/
noncomputable def moves2Part1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0, -5, 0),
    (4, 0, 3)), 0x93, 0, 0x862a923780ec8a20e6882b, 0x202724056f614f7a24d68d4628354e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1601 : MoveTable := (.leaf (⟨9,
    2, (2, 0, 0), ((3, -4, 0), (0, 0, 5), (-4, -3, 0)), 0x78, 0, 0xa7720c46ac038c1e90a982,
    0x715b24dae48a8338080f3558740d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1602 : MoveTable := (.node moves2Part1600 moves2Part1601)
/-- Generated certificate helper. -/
noncomputable def moves2Part1603 : MoveTable := (.node moves2Part1599 moves2Part1602)
/-- Generated certificate helper. -/
noncomputable def moves2Part1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0, 0), (0,
    3, 4), (0, -4, 3)), 0x72, 0, 0x230118e3010a17b1686a5ca, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0,
    0x2112840438c465a1ec525cd, 0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1606 : MoveTable := (.node moves2Part1604 moves2Part1605)
/-- Generated certificate helper. -/
noncomputable def moves2Part1607 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1609 : MoveTable := (.node moves2Part1607 moves2Part1608)
/-- Generated certificate helper. -/
noncomputable def moves2Part1610 : MoveTable := (.node moves2Part1606 moves2Part1609)
/-- Generated certificate helper. -/
noncomputable def moves2Part1611 : MoveTable := (.node moves2Part1603 moves2Part1610)
/-- Generated certificate helper. -/
noncomputable def moves2Part1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1614 : MoveTable := (.node moves2Part1612 moves2Part1613)
/-- Generated certificate helper. -/
noncomputable def moves2Part1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1617 : MoveTable := (.node moves2Part1615 moves2Part1616)
/-- Generated certificate helper. -/
noncomputable def moves2Part1618 : MoveTable := (.node moves2Part1614 moves2Part1617)
/-- Generated certificate helper. -/
noncomputable def moves2Part1619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1621 : MoveTable := (.node moves2Part1619 moves2Part1620)
/-- Generated certificate helper. -/
noncomputable def moves2Part1622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1624 : MoveTable := (.node moves2Part1622 moves2Part1623)
/-- Generated certificate helper. -/
noncomputable def moves2Part1625 : MoveTable := (.node moves2Part1621 moves2Part1624)
/-- Generated certificate helper. -/
noncomputable def moves2Part1626 : MoveTable := (.node moves2Part1618 moves2Part1625)
/-- Generated certificate helper. -/
noncomputable def moves2Part1627 : MoveTable := (.node moves2Part1611 moves2Part1626)
/-- Generated certificate helper. -/
noncomputable def moves2Part1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1630 : MoveTable := (.node moves2Part1628 moves2Part1629)
/-- Generated certificate helper. -/
noncomputable def moves2Part1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1633 : MoveTable := (.node moves2Part1631 moves2Part1632)
/-- Generated certificate helper. -/
noncomputable def moves2Part1634 : MoveTable := (.node moves2Part1630 moves2Part1633)
/-- Generated certificate helper. -/
noncomputable def moves2Part1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1637 : MoveTable := (.node moves2Part1635 moves2Part1636)
/-- Generated certificate helper. -/
noncomputable def moves2Part1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1640 : MoveTable := (.node moves2Part1638 moves2Part1639)
/-- Generated certificate helper. -/
noncomputable def moves2Part1641 : MoveTable := (.node moves2Part1637 moves2Part1640)
/-- Generated certificate helper. -/
noncomputable def moves2Part1642 : MoveTable := (.node moves2Part1634 moves2Part1641)
/-- Generated certificate helper. -/
noncomputable def moves2Part1643 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1645 : MoveTable := (.node moves2Part1643 moves2Part1644)
/-- Generated certificate helper. -/
noncomputable def moves2Part1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1648 : MoveTable := (.node moves2Part1646 moves2Part1647)
/-- Generated certificate helper. -/
noncomputable def moves2Part1649 : MoveTable := (.node moves2Part1645 moves2Part1648)
/-- Generated certificate helper. -/
noncomputable def moves2Part1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1652 : MoveTable := (.node moves2Part1650 moves2Part1651)
/-- Generated certificate helper. -/
noncomputable def moves2Part1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1655 : MoveTable := (.node moves2Part1653 moves2Part1654)
/-- Generated certificate helper. -/
noncomputable def moves2Part1656 : MoveTable := (.node moves2Part1652 moves2Part1655)
/-- Generated certificate helper. -/
noncomputable def moves2Part1657 : MoveTable := (.node moves2Part1649 moves2Part1656)
/-- Generated certificate helper. -/
noncomputable def moves2Part1658 : MoveTable := (.node moves2Part1642 moves2Part1657)
/-- Generated certificate helper. -/
noncomputable def moves2Part1659 : MoveTable := (.node moves2Part1627 moves2Part1658)
/-- Generated certificate helper. -/
noncomputable def moves2Part1660 : MoveTable := (.node moves2Part1596 moves2Part1659)
/-- Generated certificate helper. -/
noncomputable def moves2Part1661 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, 8, 0), (0, 0, 17),
    (8, -15, 0)), 0x78, 0x3362, 0,
    0xb008b0cdec6ca862dd0352602ab8f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1662 : MoveTable := (.leaf (⟨8, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8,
    0, 15)), 0x6c, 0x18a54, 0, 0x70a293aab01dd0534a8d9ad807d824⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1663 : MoveTable := (.node moves2Part1661 moves2Part1662)
/-- Generated certificate helper. -/
noncomputable def moves2Part1664 : MoveTable := (.leaf (⟨6, 2, (9, 0,
    0), ((-15, 0, 8), (0, -17, 0), (8, 0, 15)), 0xc6, 0x3855, 0,
    0xbc920558ad12e0474ea119a2c3bd14⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1665 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8,
    15, 0)), 0x87, 0x18561, 0, 0x4a85075627b9468934d4059649858f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1666 : MoveTable := (.node moves2Part1664 moves2Part1665)
/-- Generated certificate helper. -/
noncomputable def moves2Part1667 : MoveTable := (.node moves2Part1663 moves2Part1666)
/-- Generated certificate helper. -/
noncomputable def moves2Part1668 : MoveTable := (.leaf (⟨6, 6,
    (16, 0, 0), ((-1, -12, -12), (12, -9, 8), (-12, -8, 9)), 0x8d, 0x2959, 0,
    0x59dcd82292b987124ec5628150bc49⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1669 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, 12, -12), (12, -9,
    -8),
    (12, 8, 9)), 0x8d, 0x13a21, 0, 0x9b20a8912f3d2a2900d728c2d5a1d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1670 : MoveTable := (.node moves2Part1668 moves2Part1669)
/-- Generated certificate helper. -/
noncomputable def moves2Part1671 : MoveTable := (.leaf (⟨6, 4, (16,
    0, 0), ((-1, 12, -12), (-12, -9, -8), (-12, 8, 9)), 0x72, 0x13305, 0,
    0x7a4915419315687b9812b390b68465⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1672 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8),
    (12, -8, 9)), 0xd8, 0x1a225, 0, 0x195a142ece04ae6a1c5564d50245e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1673 : MoveTable := (.node moves2Part1671 moves2Part1672)
/-- Generated certificate helper. -/
noncomputable def moves2Part1674 : MoveTable := (.node moves2Part1670 moves2Part1673)
/-- Generated certificate helper. -/
noncomputable def moves2Part1675 : MoveTable := (.node moves2Part1667 moves2Part1674)
/-- Generated certificate helper. -/
noncomputable def moves2Part1676 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (-12, -1, -12)), 0xc9, 0x2a63, 0,
    0xadb41254e80ce461416b990faca71⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1677 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, -12, 8), (-8, -12,
    -9),
    (12, 1, -12)), 0x63, 0x8953, 0, 0x29c6472430b01538c8d56228f58aed⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1678 : MoveTable := (.node moves2Part1676 moves2Part1677)
/-- Generated certificate helper. -/
noncomputable def moves2Part1679 : MoveTable := (.leaf (⟨7, 15,
    (15, 0, 0), ((-9, 8, 12), (-12, -12, -1), (-8, 9, -12)), 0x2d, 0x270d, 0,
    0x2c93314ec1de488daa27052f6d20a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1680 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12,
    12, -1)), 0x4b, 0x1942c, 0, 0x2b9266a15305c643be2292e90b06ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1681 : MoveTable := (.node moves2Part1679 moves2Part1680)
/-- Generated certificate helper. -/
noncomputable def moves2Part1682 : MoveTable := (.node moves2Part1678 moves2Part1681)
/-- Generated certificate helper. -/
noncomputable def moves2Part1683 : MoveTable := (.leaf (⟨7,
    15, (15, 0, 0), ((-9, -8, 12), (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0,
    0xb9e9a3550b4455b8d125826429987⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1684 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (12,
    -12, -1)), 0xb4, 0xb82a, 0, 0x5ca140d99579c51b8083714c94366a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1685 : MoveTable := (.node moves2Part1683 moves2Part1684)
/-- Generated certificate helper. -/
noncomputable def moves2Part1686 : MoveTable := (.leaf (⟨11, 10, (2,
    0, 0), ((9, 12, -8), (-8, 12, 9), (-12, 1, -12)), 0x9c, 0x10665, 0,
    0x35de8956332b2c01c0875868d489ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1687 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, 12, 8), (-8, 12,
    -9), (12,
    -1, -12)), 0x36, 0x1754, 0, 0x431f412db7946a605a6a394834ba01⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1688 : MoveTable := (.node moves2Part1686 moves2Part1687)
/-- Generated certificate helper. -/
noncomputable def moves2Part1689 : MoveTable := (.node moves2Part1685 moves2Part1688)
/-- Generated certificate helper. -/
noncomputable def moves2Part1690 : MoveTable := (.node moves2Part1682 moves2Part1689)
/-- Generated certificate helper. -/
noncomputable def moves2Part1691 : MoveTable := (.node moves2Part1675 moves2Part1690)
/-- Generated certificate helper. -/
noncomputable def moves2Part1692 : MoveTable := (.leaf (⟨7, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4, 0x2c053, 0,
    0x610ed7006f9de14104c5b2d32aa911⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1693 : MoveTable := (.leaf (⟨7, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0,
    -15, 8)), 0x4e, 0x25650, 0, 0x5da4955628088a6bce90231a7039e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1694 : MoveTable := (.node moves2Part1692 moves2Part1693)
/-- Generated certificate helper. -/
noncomputable def moves2Part1695 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1696 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1697 : MoveTable := (.node moves2Part1695 moves2Part1696)
/-- Generated certificate helper. -/
noncomputable def moves2Part1698 : MoveTable := (.node moves2Part1694 moves2Part1697)
/-- Generated certificate helper. -/
noncomputable def moves2Part1699 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1701 : MoveTable := (.node moves2Part1699 moves2Part1700)
/-- Generated certificate helper. -/
noncomputable def moves2Part1702 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1704 : MoveTable := (.node moves2Part1702 moves2Part1703)
/-- Generated certificate helper. -/
noncomputable def moves2Part1705 : MoveTable := (.node moves2Part1701 moves2Part1704)
/-- Generated certificate helper. -/
noncomputable def moves2Part1706 : MoveTable := (.node moves2Part1698 moves2Part1705)
/-- Generated certificate helper. -/
noncomputable def moves2Part1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1708 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1709 : MoveTable := (.node moves2Part1707 moves2Part1708)
/-- Generated certificate helper. -/
noncomputable def moves2Part1710 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1712 : MoveTable := (.node moves2Part1710 moves2Part1711)
/-- Generated certificate helper. -/
noncomputable def moves2Part1713 : MoveTable := (.node moves2Part1709 moves2Part1712)
/-- Generated certificate helper. -/
noncomputable def moves2Part1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1716 : MoveTable := (.node moves2Part1714 moves2Part1715)
/-- Generated certificate helper. -/
noncomputable def moves2Part1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1719 : MoveTable := (.node moves2Part1717 moves2Part1718)
/-- Generated certificate helper. -/
noncomputable def moves2Part1720 : MoveTable := (.node moves2Part1716 moves2Part1719)
/-- Generated certificate helper. -/
noncomputable def moves2Part1721 : MoveTable := (.node moves2Part1713 moves2Part1720)
/-- Generated certificate helper. -/
noncomputable def moves2Part1722 : MoveTable := (.node moves2Part1706 moves2Part1721)
/-- Generated certificate helper. -/
noncomputable def moves2Part1723 : MoveTable := (.node moves2Part1691 moves2Part1722)
/-- Generated certificate helper. -/
noncomputable def moves2Part1724 : MoveTable := (.leaf (⟨7, 20, (8, 0, 0), ((3, -22, -6), (-18,
    -6, 13), (14, -3, 18)),
    0xd2, 0xd423, 0x1a74b20b2900f0986e8890a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1725 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, -14, 18), (-6,
    -18, -13), (22, -3, -6)), 0xd2, 0x4ad1, 0x1c11280562d11491f0334e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1726 : MoveTable := (.node moves2Part1724 moves2Part1725)
/-- Generated certificate helper. -/
noncomputable def moves2Part1727 : MoveTable := (.leaf (⟨11,
    17, (15, 0, 0), ((-3, 18, 14), (-22, -6, 3), (6, -13, 18)), 0x9c, 0xd702,
    0x160339101a8292458d3944f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1728 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, 6, -22), (14,
    18, 3), (18,
    -13, -6)), 0x9c, 0x1d284, 0x1252402a5bcc810da703a2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1729 : MoveTable := (.node moves2Part1727 moves2Part1728)
/-- Generated certificate helper. -/
noncomputable def moves2Part1730 : MoveTable := (.node moves2Part1726 moves2Part1729)
/-- Generated certificate helper. -/
noncomputable def moves2Part1731 : MoveTable := (.leaf (⟨5, 6, (15,
    0, 0), ((-3, -6, 22), (-14, 18, 3), (18, 13, 6)), 0x9c, 0x4ad1, 0x1e77112d606262ac0254103,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1732 : MoveTable := (.leaf (⟨2, 3, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (22, -6, 3)), 0x39, 0x466a,
    0x1c1601028a9657a60468cc7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1733 : MoveTable := (.node moves2Part1731 moves2Part1732)
/-- Generated certificate helper. -/
noncomputable def moves2Part1734 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (-22, -3, -6)), 0x78, 0x1c445, 0x1228bd8b30da1820ee01145, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1735 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0),
    ((3, 22, 6), (18, -6, 13), (14, 3, -18)), 0x2d, 0xc15a, 0x16548cc76c54f4008163850, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1736 : MoveTable := (.node moves2Part1734 moves2Part1735)
/-- Generated certificate helper. -/
noncomputable def moves2Part1737 : MoveTable := (.node moves2Part1733 moves2Part1736)
/-- Generated certificate helper. -/
noncomputable def moves2Part1738 : MoveTable := (.node moves2Part1730 moves2Part1737)
/-- Generated certificate helper. -/
noncomputable def moves2Part1739 : MoveTable := (.leaf (⟨1, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)),
    0x4e, 0x2a0e1, 0x691402771186681eb2a911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1740 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0x2b60dc0344e4521227c0ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1741 : MoveTable := (.node moves2Part1739 moves2Part1740)
/-- Generated certificate helper. -/
noncomputable def moves2Part1742 : MoveTable := (.leaf (⟨3, 8,
    (7, 0, 0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0xe21e050ac491b14879a2d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1743 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558,
    0x683b4af30a215380c82564, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1744 : MoveTable := (.node moves2Part1742 moves2Part1743)
/-- Generated certificate helper. -/
noncomputable def moves2Part1745 : MoveTable := (.node moves2Part1741 moves2Part1744)
/-- Generated certificate helper. -/
noncomputable def moves2Part1746 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, 6, 18), (-6,
    22, -3), (-18, -3, 14)), 0xb1, 0x4ad1, 0x161390d170183489486c0af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1747 : MoveTable := (.leaf (⟨1, 11, (7, 0,
    0), ((-13, -18, 6), (-18, 14, 3), (-6, -3, -22)), 0xe4, 0x152e0, 0x123619c409c507ada08a905,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1748 : MoveTable := (.node moves2Part1746 moves2Part1747)
/-- Generated certificate helper. -/
noncomputable def moves2Part1749 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (-6, 3, 22)), 0x4e,
    0xc15a, 0x103884c22bced0314e22570, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1750 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14),
    (6, 22, -3)), 0x8d, 0xd0d4, 0x1c01242b814875206c69a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1751 : MoveTable := (.node moves2Part1749 moves2Part1750)
/-- Generated certificate helper. -/
noncomputable def moves2Part1752 : MoveTable := (.node moves2Part1748 moves2Part1751)
/-- Generated certificate helper. -/
noncomputable def moves2Part1753 : MoveTable := (.node moves2Part1745 moves2Part1752)
/-- Generated certificate helper. -/
noncomputable def moves2Part1754 : MoveTable := (.node moves2Part1738 moves2Part1753)
/-- Generated certificate helper. -/
noncomputable def moves2Part1755 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)), 0x2d, 0x202d5,
    0x2e4458b0144a7c1241b4e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1756 : MoveTable := (.leaf (⟨7, 20, (8, 0, 0), ((3, 22, -6), (-18, 6,
    13), (14, 3,
    18)), 0x2d, 0x29622, 0xed03ca482d2c1b82650911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1757 : MoveTable := (.node moves2Part1755 moves2Part1756)
/-- Generated certificate helper. -/
noncomputable def moves2Part1758 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3,
    -6, -22), (14, -18, 3), (18, 13, -6)), 0xc9, 0x2b881, 0xa93216f0a89069c4363a20, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1759 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3), (6, 13, 18)), 0xc9, 0x29503,
    0xb0a46a440ce6349179447, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1760 : MoveTable := (.node moves2Part1758 moves2Part1759)
/-- Generated certificate helper. -/
noncomputable def moves2Part1761 : MoveTable := (.node moves2Part1757 moves2Part1760)
/-- Generated certificate helper. -/
noncomputable def moves2Part1762 : MoveTable := (.leaf (⟨2, 18, (8, 0, 0), ((3, -18, 14), (6,
    -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x2869e0c709438992f2808b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1763 : MoveTable := (.leaf (⟨5, 6, (15, 0,
    0), ((-3, 6, 22), (-14, -18, 3), (18, -13, 6)), 0xc9, 0x202d5, 0xef899814b5c4008ab1c10a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1764 : MoveTable := (.node moves2Part1762 moves2Part1763)
/-- Generated certificate helper. -/
noncomputable def moves2Part1765 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (14, -3, -18)), 0xd2, 0x21558,
    0xab53db131d23205008384c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1766 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22,
    3, -6)), 0x87, 0x23a42, 0x49684c362e2f3ba0829140, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1767 : MoveTable := (.node moves2Part1765 moves2Part1766)
/-- Generated certificate helper. -/
noncomputable def moves2Part1768 : MoveTable := (.node moves2Part1764 moves2Part1767)
/-- Generated certificate helper. -/
noncomputable def moves2Part1769 : MoveTable := (.node moves2Part1761 moves2Part1768)
/-- Generated certificate helper. -/
noncomputable def moves2Part1770 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1772 : MoveTable := (.node moves2Part1770 moves2Part1771)
/-- Generated certificate helper. -/
noncomputable def moves2Part1773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1775 : MoveTable := (.node moves2Part1773 moves2Part1774)
/-- Generated certificate helper. -/
noncomputable def moves2Part1776 : MoveTable := (.node moves2Part1772 moves2Part1775)
/-- Generated certificate helper. -/
noncomputable def moves2Part1777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1779 : MoveTable := (.node moves2Part1777 moves2Part1778)
/-- Generated certificate helper. -/
noncomputable def moves2Part1780 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1781 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1782 : MoveTable := (.node moves2Part1780 moves2Part1781)
/-- Generated certificate helper. -/
noncomputable def moves2Part1783 : MoveTable := (.node moves2Part1779 moves2Part1782)
/-- Generated certificate helper. -/
noncomputable def moves2Part1784 : MoveTable := (.node moves2Part1776 moves2Part1783)
/-- Generated certificate helper. -/
noncomputable def moves2Part1785 : MoveTable := (.node moves2Part1769 moves2Part1784)
/-- Generated certificate helper. -/
noncomputable def moves2Part1786 : MoveTable := (.node moves2Part1754 moves2Part1785)
/-- Generated certificate helper. -/
noncomputable def moves2Part1787 : MoveTable := (.node moves2Part1723 moves2Part1786)
/-- Generated certificate helper. -/
noncomputable def moves2Part1788 : MoveTable := (.node moves2Part1660 moves2Part1787)
/-- Generated certificate helper. -/
noncomputable def moves2Part1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0,
    0x14e5, 0x1891a05152e0e200277b4a6, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1790 : MoveTable := (.leaf (⟨10, 0, (2, 0,
    0), ((-1, 2, -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x18950a0372171090e0699e5,
    0x396f10342bb38cf251481565383069⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1791 : MoveTable := (.node moves2Part1789 moves2Part1790)
/-- Generated certificate helper. -/
noncomputable def moves2Part1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x1cb6452f801a120c473150a, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1794 : MoveTable := (.node moves2Part1792 moves2Part1793)
/-- Generated certificate helper. -/
noncomputable def moves2Part1795 : MoveTable := (.node moves2Part1791 moves2Part1794)
/-- Generated certificate helper. -/
noncomputable def moves2Part1796 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1798 : MoveTable := (.node moves2Part1796 moves2Part1797)
/-- Generated certificate helper. -/
noncomputable def moves2Part1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1801 : MoveTable := (.node moves2Part1799 moves2Part1800)
/-- Generated certificate helper. -/
noncomputable def moves2Part1802 : MoveTable := (.node moves2Part1798 moves2Part1801)
/-- Generated certificate helper. -/
noncomputable def moves2Part1803 : MoveTable := (.node moves2Part1795 moves2Part1802)
/-- Generated certificate helper. -/
noncomputable def moves2Part1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1806 : MoveTable := (.node moves2Part1804 moves2Part1805)
/-- Generated certificate helper. -/
noncomputable def moves2Part1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1808 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1809 : MoveTable := (.node moves2Part1807 moves2Part1808)
/-- Generated certificate helper. -/
noncomputable def moves2Part1810 : MoveTable := (.node moves2Part1806 moves2Part1809)
/-- Generated certificate helper. -/
noncomputable def moves2Part1811 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1813 : MoveTable := (.node moves2Part1811 moves2Part1812)
/-- Generated certificate helper. -/
noncomputable def moves2Part1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1816 : MoveTable := (.node moves2Part1814 moves2Part1815)
/-- Generated certificate helper. -/
noncomputable def moves2Part1817 : MoveTable := (.node moves2Part1813 moves2Part1816)
/-- Generated certificate helper. -/
noncomputable def moves2Part1818 : MoveTable := (.node moves2Part1810 moves2Part1817)
/-- Generated certificate helper. -/
noncomputable def moves2Part1819 : MoveTable := (.node moves2Part1803 moves2Part1818)
/-- Generated certificate helper. -/
noncomputable def moves2Part1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1822 : MoveTable := (.node moves2Part1820 moves2Part1821)
/-- Generated certificate helper. -/
noncomputable def moves2Part1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1825 : MoveTable := (.node moves2Part1823 moves2Part1824)
/-- Generated certificate helper. -/
noncomputable def moves2Part1826 : MoveTable := (.node moves2Part1822 moves2Part1825)
/-- Generated certificate helper. -/
noncomputable def moves2Part1827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1828 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1829 : MoveTable := (.node moves2Part1827 moves2Part1828)
/-- Generated certificate helper. -/
noncomputable def moves2Part1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1832 : MoveTable := (.node moves2Part1830 moves2Part1831)
/-- Generated certificate helper. -/
noncomputable def moves2Part1833 : MoveTable := (.node moves2Part1829 moves2Part1832)
/-- Generated certificate helper. -/
noncomputable def moves2Part1834 : MoveTable := (.node moves2Part1826 moves2Part1833)
/-- Generated certificate helper. -/
noncomputable def moves2Part1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1837 : MoveTable := (.node moves2Part1835 moves2Part1836)
/-- Generated certificate helper. -/
noncomputable def moves2Part1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1840 : MoveTable := (.node moves2Part1838 moves2Part1839)
/-- Generated certificate helper. -/
noncomputable def moves2Part1841 : MoveTable := (.node moves2Part1837 moves2Part1840)
/-- Generated certificate helper. -/
noncomputable def moves2Part1842 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1843 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1844 : MoveTable := (.node moves2Part1842 moves2Part1843)
/-- Generated certificate helper. -/
noncomputable def moves2Part1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1847 : MoveTable := (.node moves2Part1845 moves2Part1846)
/-- Generated certificate helper. -/
noncomputable def moves2Part1848 : MoveTable := (.node moves2Part1844 moves2Part1847)
/-- Generated certificate helper. -/
noncomputable def moves2Part1849 : MoveTable := (.node moves2Part1841 moves2Part1848)
/-- Generated certificate helper. -/
noncomputable def moves2Part1850 : MoveTable := (.node moves2Part1834 moves2Part1849)
/-- Generated certificate helper. -/
noncomputable def moves2Part1851 : MoveTable := (.node moves2Part1819 moves2Part1850)
/-- Generated certificate helper. -/
noncomputable def moves2Part1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0,
    3)), 0x6c, 0, 0xc45146903d87445d06844b, 0x53a0d18a3535a893dd855bd019c880⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1854 : MoveTable := (.node moves2Part1852 moves2Part1853)
/-- Generated certificate helper. -/
noncomputable def moves2Part1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f,
    0xef14954e6989482c52ad8e19bd0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1856 : MoveTable := (.leaf (⟨10, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0xe652c8573c418c18d02503, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1857 : MoveTable := (.node moves2Part1855 moves2Part1856)
/-- Generated certificate helper. -/
noncomputable def moves2Part1858 : MoveTable := (.node moves2Part1854 moves2Part1857)
/-- Generated certificate helper. -/
noncomputable def moves2Part1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x211110a0198e14a9ae5bd0c, 0xbad53a25106b1eeb56511100609c65⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5,
    0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b,
    0x208c0384a3ada32635cf5de6a4d208⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1861 : MoveTable := (.node moves2Part1859 moves2Part1860)
/-- Generated certificate helper. -/
noncomputable def moves2Part1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1864 : MoveTable := (.node moves2Part1862 moves2Part1863)
/-- Generated certificate helper. -/
noncomputable def moves2Part1865 : MoveTable := (.node moves2Part1861 moves2Part1864)
/-- Generated certificate helper. -/
noncomputable def moves2Part1866 : MoveTable := (.node moves2Part1858 moves2Part1865)
/-- Generated certificate helper. -/
noncomputable def moves2Part1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1869 : MoveTable := (.node moves2Part1867 moves2Part1868)
/-- Generated certificate helper. -/
noncomputable def moves2Part1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1872 : MoveTable := (.node moves2Part1870 moves2Part1871)
/-- Generated certificate helper. -/
noncomputable def moves2Part1873 : MoveTable := (.node moves2Part1869 moves2Part1872)
/-- Generated certificate helper. -/
noncomputable def moves2Part1874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1876 : MoveTable := (.node moves2Part1874 moves2Part1875)
/-- Generated certificate helper. -/
noncomputable def moves2Part1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1879 : MoveTable := (.node moves2Part1877 moves2Part1878)
/-- Generated certificate helper. -/
noncomputable def moves2Part1880 : MoveTable := (.node moves2Part1876 moves2Part1879)
/-- Generated certificate helper. -/
noncomputable def moves2Part1881 : MoveTable := (.node moves2Part1873 moves2Part1880)
/-- Generated certificate helper. -/
noncomputable def moves2Part1882 : MoveTable := (.node moves2Part1866 moves2Part1881)
/-- Generated certificate helper. -/
noncomputable def moves2Part1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1885 : MoveTable := (.node moves2Part1883 moves2Part1884)
/-- Generated certificate helper. -/
noncomputable def moves2Part1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1888 : MoveTable := (.node moves2Part1886 moves2Part1887)
/-- Generated certificate helper. -/
noncomputable def moves2Part1889 : MoveTable := (.node moves2Part1885 moves2Part1888)
/-- Generated certificate helper. -/
noncomputable def moves2Part1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1891 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1892 : MoveTable := (.node moves2Part1890 moves2Part1891)
/-- Generated certificate helper. -/
noncomputable def moves2Part1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1895 : MoveTable := (.node moves2Part1893 moves2Part1894)
/-- Generated certificate helper. -/
noncomputable def moves2Part1896 : MoveTable := (.node moves2Part1892 moves2Part1895)
/-- Generated certificate helper. -/
noncomputable def moves2Part1897 : MoveTable := (.node moves2Part1889 moves2Part1896)
/-- Generated certificate helper. -/
noncomputable def moves2Part1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1900 : MoveTable := (.node moves2Part1898 moves2Part1899)
/-- Generated certificate helper. -/
noncomputable def moves2Part1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1903 : MoveTable := (.node moves2Part1901 moves2Part1902)
/-- Generated certificate helper. -/
noncomputable def moves2Part1904 : MoveTable := (.node moves2Part1900 moves2Part1903)
/-- Generated certificate helper. -/
noncomputable def moves2Part1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1906 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1907 : MoveTable := (.node moves2Part1905 moves2Part1906)
/-- Generated certificate helper. -/
noncomputable def moves2Part1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1910 : MoveTable := (.node moves2Part1908 moves2Part1909)
/-- Generated certificate helper. -/
noncomputable def moves2Part1911 : MoveTable := (.node moves2Part1907 moves2Part1910)
/-- Generated certificate helper. -/
noncomputable def moves2Part1912 : MoveTable := (.node moves2Part1904 moves2Part1911)
/-- Generated certificate helper. -/
noncomputable def moves2Part1913 : MoveTable := (.node moves2Part1897 moves2Part1912)
/-- Generated certificate helper. -/
noncomputable def moves2Part1914 : MoveTable := (.node moves2Part1882 moves2Part1913)
/-- Generated certificate helper. -/
noncomputable def moves2Part1915 : MoveTable := (.node moves2Part1851 moves2Part1914)
/-- Generated certificate helper. -/
noncomputable def moves2Part1916 : MoveTable := (.leaf (⟨10, 3, (9,
    0, 0), ((-15, -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1ca2fa196850033b95966b8503a6a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1917 : MoveTable := (.leaf (⟨11, 3, (8, 0, 0), ((15, 0, 8), (-8, 0,
    15), (0,
    17, 0)), 0x36, 0x11ac4, 0, 0x79a481ae3404d412daec825c46d447⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1918 : MoveTable := (.node moves2Part1916 moves2Part1917)
/-- Generated certificate helper. -/
noncomputable def moves2Part1919 : MoveTable := (.leaf (⟨2, 0, (9, 0,
    0), ((-15, 0, 8), (-8, 0, -15), (0, 17, 0)), 0x36, 0x11ac4, 0,
    0x281d268eea83c51498f4b4c88aad81⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1920 : MoveTable := (.leaf (⟨5, 1, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (-8,
    -15, 0)), 0x2d, 0x3529, 0, 0x63e61590163524d1a2e589dd51412a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1921 : MoveTable := (.node moves2Part1919 moves2Part1920)
/-- Generated certificate helper. -/
noncomputable def moves2Part1922 : MoveTable := (.node moves2Part1918 moves2Part1921)
/-- Generated certificate helper. -/
noncomputable def moves2Part1923 : MoveTable := (.leaf (⟨0, 7,
    (1, 0, 0), ((1, 12, 12), (-12, 9, -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x6c50b338440c2a791413532c3ba68f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1924 : MoveTable := (.leaf (⟨4, 4, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (12,
    -9, -8)), 0x4e, 0x1a868, 0, 0xacae1d9a8918173d6828466963d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1925 : MoveTable := (.node moves2Part1923 moves2Part1924)
/-- Generated certificate helper. -/
noncomputable def moves2Part1926 : MoveTable := (.leaf (⟨2, 6, (16, 0,
    0), ((-1, 12, -12), (12, -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x6a0f25d1d0346e399496abd4960801⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1927 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8),
    (12, -8, 9)), 0xd8, 0x1a225, 0, 0x195a142ece04ae6a1c5564d50245e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1928 : MoveTable := (.node moves2Part1926 moves2Part1927)
/-- Generated certificate helper. -/
noncomputable def moves2Part1929 : MoveTable := (.node moves2Part1925 moves2Part1928)
/-- Generated certificate helper. -/
noncomputable def moves2Part1930 : MoveTable := (.node moves2Part1922 moves2Part1929)
/-- Generated certificate helper. -/
noncomputable def moves2Part1931 : MoveTable := (.leaf (⟨2, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x125973216fa0067704959954d8da12⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1932 : MoveTable := (.leaf (⟨9, 10, (15, 0, 0), ((-9, 12, -8), (8, 12,
    9),
    (12, 1, -12)), 0x36, 0x10b0b, 0, 0x9c6b243ee60598539203538496d02b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1933 : MoveTable := (.node moves2Part1931 moves2Part1932)
/-- Generated certificate helper. -/
noncomputable def moves2Part1934 : MoveTable := (.leaf (⟨8, 8,
    (15, 0, 0), ((-9, 8, 12), (12, 12, 1), (8, -9, 12)), 0xd2, 0x19115, 0,
    0x3a0740880f242abb46456994c74ee9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1935 : MoveTable := (.leaf (⟨10, 14, (2, 0, 0), ((9, -8, 12), (12, 12,
    -1),
    (-8, 9, 12)), 0xd2, 0x86ac, 0, 0x331627a5171d0e023aa18aa13916cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1936 : MoveTable := (.node moves2Part1934 moves2Part1935)
/-- Generated certificate helper. -/
noncomputable def moves2Part1937 : MoveTable := (.node moves2Part1933 moves2Part1936)
/-- Generated certificate helper. -/
noncomputable def moves2Part1938 : MoveTable := (.leaf (⟨9,
    9, (2, 0, 0), ((9, 8, -12), (-12, 12, -1), (8, 9, 12)), 0x78, 0x13948, 0,
    0x82d4c2a1e138264349a374455a5d36⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1939 : MoveTable := (.leaf (⟨4, 15, (2, 0, 0), ((9, 8, 12), (12, -12,
    -1), (8,
    9, -12)), 0x78, 0x2a63, 0, 0x61ca69916044ae3156d15428d7a42e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1940 : MoveTable := (.node moves2Part1938 moves2Part1939)
/-- Generated certificate helper. -/
noncomputable def moves2Part1941 : MoveTable := (.leaf (⟨4, 8, (2, 0,
    0), ((9, 12, -8), (-12, 1, -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0xa090f3806182c95896d264cc96dd4e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1942 : MoveTable := (.leaf (⟨6, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9),
    (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x5bd932a1d0ada413c68900864536e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1943 : MoveTable := (.node moves2Part1941 moves2Part1942)
/-- Generated certificate helper. -/
noncomputable def moves2Part1944 : MoveTable := (.node moves2Part1940 moves2Part1943)
/-- Generated certificate helper. -/
noncomputable def moves2Part1945 : MoveTable := (.node moves2Part1937 moves2Part1944)
/-- Generated certificate helper. -/
noncomputable def moves2Part1946 : MoveTable := (.node moves2Part1930 moves2Part1945)
/-- Generated certificate helper. -/
noncomputable def moves2Part1947 : MoveTable := (.leaf (⟨7, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)), 0x4e, 0x25650, 0,
    0x4d6c85c64a118259c2f43b98323da0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1948 : MoveTable := (.leaf (⟨6, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0,
    -15, 8)), 0x4e, 0x25650, 0, 0x5da4955628088a6bce90231a7039e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1949 : MoveTable := (.node moves2Part1947 moves2Part1948)
/-- Generated certificate helper. -/
noncomputable def moves2Part1950 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1951 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1952 : MoveTable := (.node moves2Part1950 moves2Part1951)
/-- Generated certificate helper. -/
noncomputable def moves2Part1953 : MoveTable := (.node moves2Part1949 moves2Part1952)
/-- Generated certificate helper. -/
noncomputable def moves2Part1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1956 : MoveTable := (.node moves2Part1954 moves2Part1955)
/-- Generated certificate helper. -/
noncomputable def moves2Part1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1958 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1959 : MoveTable := (.node moves2Part1957 moves2Part1958)
/-- Generated certificate helper. -/
noncomputable def moves2Part1960 : MoveTable := (.node moves2Part1956 moves2Part1959)
/-- Generated certificate helper. -/
noncomputable def moves2Part1961 : MoveTable := (.node moves2Part1953 moves2Part1960)
/-- Generated certificate helper. -/
noncomputable def moves2Part1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1963 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1964 : MoveTable := (.node moves2Part1962 moves2Part1963)
/-- Generated certificate helper. -/
noncomputable def moves2Part1965 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1967 : MoveTable := (.node moves2Part1965 moves2Part1966)
/-- Generated certificate helper. -/
noncomputable def moves2Part1968 : MoveTable := (.node moves2Part1964 moves2Part1967)
/-- Generated certificate helper. -/
noncomputable def moves2Part1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1971 : MoveTable := (.node moves2Part1969 moves2Part1970)
/-- Generated certificate helper. -/
noncomputable def moves2Part1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1974 : MoveTable := (.node moves2Part1972 moves2Part1973)
/-- Generated certificate helper. -/
noncomputable def moves2Part1975 : MoveTable := (.node moves2Part1971 moves2Part1974)
/-- Generated certificate helper. -/
noncomputable def moves2Part1976 : MoveTable := (.node moves2Part1968 moves2Part1975)
/-- Generated certificate helper. -/
noncomputable def moves2Part1977 : MoveTable := (.node moves2Part1961 moves2Part1976)
/-- Generated certificate helper. -/
noncomputable def moves2Part1978 : MoveTable := (.node moves2Part1946 moves2Part1977)
/-- Generated certificate helper. -/
noncomputable def moves2Part1979 : MoveTable := (.leaf (⟨3, 6, (8, 0, 0), ((3, -22, -6), (14, -3,
    18), (-18, -6, 13)),
    0xe1, 0x466a, 0x1e76262e3102d0144b80d48, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1980 : MoveTable := (.leaf (⟨5, 18, (8, 0, 0), ((3, -14, 18), (6,
    18, 13), (22, -3, -6)), 0x78, 0x1d811, 0x10113067535d07993122ca0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1981 : MoveTable := (.node moves2Part1979 moves2Part1980)
/-- Generated certificate helper. -/
noncomputable def moves2Part1982 : MoveTable := (.leaf (⟨11, 0,
    (15, 0, 0), ((-3, 18, 14), (22, 6, -3), (6, -13, 18)), 0x36, 0xc15a,
    0x1a3221d10302f3414b29c49, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1983 : MoveTable := (.leaf (⟨4, 6, (8, 0, 0), ((3, -6, 22), (14, 18,
    3), (-18, 13,
    6)), 0x36, 0x429d, 0x1e73442c6a48e101651a20a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1984 : MoveTable := (.node moves2Part1982 moves2Part1983)
/-- Generated certificate helper. -/
noncomputable def moves2Part1985 : MoveTable := (.node moves2Part1981 moves2Part1984)
/-- Generated certificate helper. -/
noncomputable def moves2Part1986 : MoveTable := (.leaf (⟨10, 19, (8, 0, 0),
    ((3, 6, -22), (18, 13, 6), (-14, 18, 3)), 0x93, 0x15843, 0x14461d6870e062a4407c5a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1987 : MoveTable := (.leaf (⟨2, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1,
    0x1e26812182d447222560ce6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1988 : MoveTable := (.node moves2Part1986 moves2Part1987)
/-- Generated certificate helper. -/
noncomputable def moves2Part1989 : MoveTable := (.leaf (⟨10, 21, (8, 0, 0), ((3, 14, -18), (-6,
    18,
    13), (-22, -3, -6)), 0xd2, 0x545c, 0x1e28254d201618b8a819987, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1990 : MoveTable := (.leaf (⟨10, 2, (15, 0, 0),
    ((-3, -22, -6), (18, -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0x186700a4545a878ce25a430, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1991 : MoveTable := (.node moves2Part1989 moves2Part1990)
/-- Generated certificate helper. -/
noncomputable def moves2Part1992 : MoveTable := (.node moves2Part1988 moves2Part1991)
/-- Generated certificate helper. -/
noncomputable def moves2Part1993 : MoveTable := (.node moves2Part1985 moves2Part1992)
/-- Generated certificate helper. -/
noncomputable def moves2Part1994 : MoveTable := (.leaf (⟨3, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0x2d1c006515047098f3a571, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1995 : MoveTable := (.leaf (⟨2, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0x2b60dc0344e4521227c0ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1996 : MoveTable := (.node moves2Part1994 moves2Part1995)
/-- Generated certificate helper. -/
noncomputable def moves2Part1997 : MoveTable := (.leaf (⟨0, 8,
    (7, 0, 0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0xe21e050ac491b14879a2d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1998 : MoveTable := (.leaf (⟨5, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x693308e386025bc0d8a145, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part1999 : MoveTable := (.node moves2Part1997 moves2Part1998)
/-- Generated certificate helper. -/
noncomputable def moves2Part2000 : MoveTable := (.node moves2Part1996 moves2Part1999)
/-- Generated certificate helper. -/
noncomputable def moves2Part2001 : MoveTable := (.leaf (⟨8, 9, (16, 0, 0), ((13, 6, 18), (-6,
    22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0x142314f0781a3405696448e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2002 : MoveTable := (.leaf (⟨7, 13, (7, 0,
    0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0x10369de5118317298082d24, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2003 : MoveTable := (.node moves2Part2001 moves2Part2002)
/-- Generated certificate helper. -/
noncomputable def moves2Part2004 : MoveTable := (.leaf (⟨9, 13, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (-6, 3, 22)), 0x4e, 0xc15a,
    0x103884c22bced0314e22570, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2005 : MoveTable := (.leaf (⟨7, 15, (7, 0, 0), ((-13, 6, 18), (6, 22,
    -3), (18,
    -3, 14)), 0x4e, 0x429d, 0x1611b00e89887428497960d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2006 : MoveTable := (.node moves2Part2004 moves2Part2005)
/-- Generated certificate helper. -/
noncomputable def moves2Part2007 : MoveTable := (.node moves2Part2003 moves2Part2006)
/-- Generated certificate helper. -/
noncomputable def moves2Part2008 : MoveTable := (.node moves2Part2000 moves2Part2007)
/-- Generated certificate helper. -/
noncomputable def moves2Part2009 : MoveTable := (.node moves2Part1993 moves2Part2008)
/-- Generated certificate helper. -/
noncomputable def moves2Part2010 : MoveTable := (.leaf (⟨4, 22, (15, 0, 0), ((-3, -14, -18), (22,
    3, -6), (-6, 18, -13)), 0xe1, 0x2a644,
    0x6c6c1c91140f545670a086, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2011 : MoveTable := (.leaf (⟨3, 1, (8, 0, 0), ((3, 22, -6), (-14, -3,
    -18), (18,
    -6, -13)), 0xe1, 0x232a8, 0x88128a78a56e0b066781b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2012 : MoveTable := (.node moves2Part2010 moves2Part2011)
/-- Generated certificate helper. -/
noncomputable def moves2Part2013 : MoveTable := (.leaf (⟨11, 6, (8, 0, 0),
    ((3, 6, 22), (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0xef239a90b0d15944052203, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2014 : MoveTable := (.leaf (⟨8, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6, 13, 18)), 0x9c, 0x22343,
    0xa1206b4c4ef6b0b071026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2015 : MoveTable := (.node moves2Part2013 moves2Part2014)
/-- Generated certificate helper. -/
noncomputable def moves2Part2016 : MoveTable := (.node moves2Part2012 moves2Part2015)
/-- Generated certificate helper. -/
noncomputable def moves2Part2017 : MoveTable := (.leaf (⟨6, 0, (8, 0, 0), ((3, -18, 14), (-22,
    -6, -3), (-6, 13, 18)), 0xc9, 0x210ea, 0x6d4122e601e18196a288e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2018 : MoveTable := (.leaf (⟨4, 5, (8, 0,
    0), ((3, -6, -22), (18, -13, 6), (14, 18, -3)), 0x6c, 0x21685, 0xab89de3525a6080881418e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2019 : MoveTable := (.node moves2Part2017 moves2Part2018)
/-- Generated certificate helper. -/
noncomputable def moves2Part2020 : MoveTable := (.leaf (⟨10, 6, (15, 0, 0), ((-3, 22, -6), (-14,
    3, 18), (18, 6, 13)), 0xb4, 0x2074a,
    0xef4b1d1219a12816282868, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2021 : MoveTable := (.leaf (⟨4, 7, (15, 0, 0), ((-3, 14, 18), (-22, 3,
    -6), (-6,
    -18, 13)), 0xe1, 0x22ac8, 0xa48ce27a22b2b60c219c1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2022 : MoveTable := (.node moves2Part2020 moves2Part2021)
/-- Generated certificate helper. -/
noncomputable def moves2Part2023 : MoveTable := (.node moves2Part2019 moves2Part2022)
/-- Generated certificate helper. -/
noncomputable def moves2Part2024 : MoveTable := (.node moves2Part2016 moves2Part2023)
/-- Generated certificate helper. -/
noncomputable def moves2Part2025 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2027 : MoveTable := (.node moves2Part2025 moves2Part2026)
/-- Generated certificate helper. -/
noncomputable def moves2Part2028 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2030 : MoveTable := (.node moves2Part2028 moves2Part2029)
/-- Generated certificate helper. -/
noncomputable def moves2Part2031 : MoveTable := (.node moves2Part2027 moves2Part2030)
/-- Generated certificate helper. -/
noncomputable def moves2Part2032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2034 : MoveTable := (.node moves2Part2032 moves2Part2033)
/-- Generated certificate helper. -/
noncomputable def moves2Part2035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2036 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2037 : MoveTable := (.node moves2Part2035 moves2Part2036)
/-- Generated certificate helper. -/
noncomputable def moves2Part2038 : MoveTable := (.node moves2Part2034 moves2Part2037)
/-- Generated certificate helper. -/
noncomputable def moves2Part2039 : MoveTable := (.node moves2Part2031 moves2Part2038)
/-- Generated certificate helper. -/
noncomputable def moves2Part2040 : MoveTable := (.node moves2Part2024 moves2Part2039)
/-- Generated certificate helper. -/
noncomputable def moves2Part2041 : MoveTable := (.node moves2Part2009 moves2Part2040)
/-- Generated certificate helper. -/
noncomputable def moves2Part2042 : MoveTable := (.node moves2Part1978 moves2Part2041)
/-- Generated certificate helper. -/
noncomputable def moves2Part2043 : MoveTable := (.node moves2Part1915 moves2Part2042)
/-- Generated certificate helper. -/
noncomputable def moves2Part2044 : MoveTable := (.node moves2Part1788 moves2Part2043)
/-- Generated certificate helper. -/
noncomputable def moves2Part2045 : MoveTable := (.node moves2Part1533 moves2Part2044)
/-- Generated certificate helper. -/
noncomputable def moves2Part2046 : MoveTable := (.node moves2Part1022 moves2Part2045)
/-- Generated certificate helper. -/
noncomputable def moves2Part2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2),
    (2, 2, -1)), 0, 0x1942c, 0x14f038506362830c254ace4, 0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305,
    0x1cb782216353019c8241945, 0xadca492a8f1a66b885ac81c06122ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2049 : MoveTable := (.node moves2Part2047 moves2Part2048)
/-- Generated certificate helper. -/
noncomputable def moves2Part2050 : MoveTable := (.leaf (⟨10, 2, (2, 0,
    0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2,
    1)), 0, 0x2959, 0x1a87c54b80523308053918e, 0xb06f16cd6780128649c2312b478d45⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2052 : MoveTable := (.node moves2Part2050 moves2Part2051)
/-- Generated certificate helper. -/
noncomputable def moves2Part2053 : MoveTable := (.node moves2Part2049 moves2Part2052)
/-- Generated certificate helper. -/
noncomputable def moves2Part2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2055 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2056 : MoveTable := (.node moves2Part2054 moves2Part2055)
/-- Generated certificate helper. -/
noncomputable def moves2Part2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2059 : MoveTable := (.node moves2Part2057 moves2Part2058)
/-- Generated certificate helper. -/
noncomputable def moves2Part2060 : MoveTable := (.node moves2Part2056 moves2Part2059)
/-- Generated certificate helper. -/
noncomputable def moves2Part2061 : MoveTable := (.node moves2Part2053 moves2Part2060)
/-- Generated certificate helper. -/
noncomputable def moves2Part2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2064 : MoveTable := (.node moves2Part2062 moves2Part2063)
/-- Generated certificate helper. -/
noncomputable def moves2Part2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2067 : MoveTable := (.node moves2Part2065 moves2Part2066)
/-- Generated certificate helper. -/
noncomputable def moves2Part2068 : MoveTable := (.node moves2Part2064 moves2Part2067)
/-- Generated certificate helper. -/
noncomputable def moves2Part2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2070 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2071 : MoveTable := (.node moves2Part2069 moves2Part2070)
/-- Generated certificate helper. -/
noncomputable def moves2Part2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2074 : MoveTable := (.node moves2Part2072 moves2Part2073)
/-- Generated certificate helper. -/
noncomputable def moves2Part2075 : MoveTable := (.node moves2Part2071 moves2Part2074)
/-- Generated certificate helper. -/
noncomputable def moves2Part2076 : MoveTable := (.node moves2Part2068 moves2Part2075)
/-- Generated certificate helper. -/
noncomputable def moves2Part2077 : MoveTable := (.node moves2Part2061 moves2Part2076)
/-- Generated certificate helper. -/
noncomputable def moves2Part2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2080 : MoveTable := (.node moves2Part2078 moves2Part2079)
/-- Generated certificate helper. -/
noncomputable def moves2Part2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2083 : MoveTable := (.node moves2Part2081 moves2Part2082)
/-- Generated certificate helper. -/
noncomputable def moves2Part2084 : MoveTable := (.node moves2Part2080 moves2Part2083)
/-- Generated certificate helper. -/
noncomputable def moves2Part2085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2087 : MoveTable := (.node moves2Part2085 moves2Part2086)
/-- Generated certificate helper. -/
noncomputable def moves2Part2088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2090 : MoveTable := (.node moves2Part2088 moves2Part2089)
/-- Generated certificate helper. -/
noncomputable def moves2Part2091 : MoveTable := (.node moves2Part2087 moves2Part2090)
/-- Generated certificate helper. -/
noncomputable def moves2Part2092 : MoveTable := (.node moves2Part2084 moves2Part2091)
/-- Generated certificate helper. -/
noncomputable def moves2Part2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2095 : MoveTable := (.node moves2Part2093 moves2Part2094)
/-- Generated certificate helper. -/
noncomputable def moves2Part2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2098 : MoveTable := (.node moves2Part2096 moves2Part2097)
/-- Generated certificate helper. -/
noncomputable def moves2Part2099 : MoveTable := (.node moves2Part2095 moves2Part2098)
/-- Generated certificate helper. -/
noncomputable def moves2Part2100 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2101 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2102 : MoveTable := (.node moves2Part2100 moves2Part2101)
/-- Generated certificate helper. -/
noncomputable def moves2Part2103 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2105 : MoveTable := (.node moves2Part2103 moves2Part2104)
/-- Generated certificate helper. -/
noncomputable def moves2Part2106 : MoveTable := (.node moves2Part2102 moves2Part2105)
/-- Generated certificate helper. -/
noncomputable def moves2Part2107 : MoveTable := (.node moves2Part2099 moves2Part2106)
/-- Generated certificate helper. -/
noncomputable def moves2Part2108 : MoveTable := (.node moves2Part2092 moves2Part2107)
/-- Generated certificate helper. -/
noncomputable def moves2Part2109 : MoveTable := (.node moves2Part2077 moves2Part2108)
/-- Generated certificate helper. -/
noncomputable def moves2Part2110 : MoveTable := (.leaf (⟨4, 3, (3, 0,
    0), ((-3, -4, 0), (4, -3, 0), (0, 0, 5)), 0x1e, 0, 0xc7105cf2154b636301a500,
    0xb088d3a60a0cdc3456e53322f92c14⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2112 : MoveTable := (.node moves2Part2110 moves2Part2111)
/-- Generated certificate helper. -/
noncomputable def moves2Part2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0, 0xc43b1e048caa83a285882d,
    0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0xe652c8573c418c18d02503, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2115 : MoveTable := (.node moves2Part2113 moves2Part2114)
/-- Generated certificate helper. -/
noncomputable def moves2Part2116 : MoveTable := (.node moves2Part2112 moves2Part2115)
/-- Generated certificate helper. -/
noncomputable def moves2Part2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0,
    0x21109cc30148273549621eb, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5,
    0, 0), (0, -3, 4), (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec,
    0x1942701844946d57b9ac4428954eeb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2119 : MoveTable := (.node moves2Part2117 moves2Part2118)
/-- Generated certificate helper. -/
noncomputable def moves2Part2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2122 : MoveTable := (.node moves2Part2120 moves2Part2121)
/-- Generated certificate helper. -/
noncomputable def moves2Part2123 : MoveTable := (.node moves2Part2119 moves2Part2122)
/-- Generated certificate helper. -/
noncomputable def moves2Part2124 : MoveTable := (.node moves2Part2116 moves2Part2123)
/-- Generated certificate helper. -/
noncomputable def moves2Part2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2127 : MoveTable := (.node moves2Part2125 moves2Part2126)
/-- Generated certificate helper. -/
noncomputable def moves2Part2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2129 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2130 : MoveTable := (.node moves2Part2128 moves2Part2129)
/-- Generated certificate helper. -/
noncomputable def moves2Part2131 : MoveTable := (.node moves2Part2127 moves2Part2130)
/-- Generated certificate helper. -/
noncomputable def moves2Part2132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2134 : MoveTable := (.node moves2Part2132 moves2Part2133)
/-- Generated certificate helper. -/
noncomputable def moves2Part2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2137 : MoveTable := (.node moves2Part2135 moves2Part2136)
/-- Generated certificate helper. -/
noncomputable def moves2Part2138 : MoveTable := (.node moves2Part2134 moves2Part2137)
/-- Generated certificate helper. -/
noncomputable def moves2Part2139 : MoveTable := (.node moves2Part2131 moves2Part2138)
/-- Generated certificate helper. -/
noncomputable def moves2Part2140 : MoveTable := (.node moves2Part2124 moves2Part2139)
/-- Generated certificate helper. -/
noncomputable def moves2Part2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2143 : MoveTable := (.node moves2Part2141 moves2Part2142)
/-- Generated certificate helper. -/
noncomputable def moves2Part2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2146 : MoveTable := (.node moves2Part2144 moves2Part2145)
/-- Generated certificate helper. -/
noncomputable def moves2Part2147 : MoveTable := (.node moves2Part2143 moves2Part2146)
/-- Generated certificate helper. -/
noncomputable def moves2Part2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2149 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2150 : MoveTable := (.node moves2Part2148 moves2Part2149)
/-- Generated certificate helper. -/
noncomputable def moves2Part2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2153 : MoveTable := (.node moves2Part2151 moves2Part2152)
/-- Generated certificate helper. -/
noncomputable def moves2Part2154 : MoveTable := (.node moves2Part2150 moves2Part2153)
/-- Generated certificate helper. -/
noncomputable def moves2Part2155 : MoveTable := (.node moves2Part2147 moves2Part2154)
/-- Generated certificate helper. -/
noncomputable def moves2Part2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2158 : MoveTable := (.node moves2Part2156 moves2Part2157)
/-- Generated certificate helper. -/
noncomputable def moves2Part2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2161 : MoveTable := (.node moves2Part2159 moves2Part2160)
/-- Generated certificate helper. -/
noncomputable def moves2Part2162 : MoveTable := (.node moves2Part2158 moves2Part2161)
/-- Generated certificate helper. -/
noncomputable def moves2Part2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2164 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2165 : MoveTable := (.node moves2Part2163 moves2Part2164)
/-- Generated certificate helper. -/
noncomputable def moves2Part2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2168 : MoveTable := (.node moves2Part2166 moves2Part2167)
/-- Generated certificate helper. -/
noncomputable def moves2Part2169 : MoveTable := (.node moves2Part2165 moves2Part2168)
/-- Generated certificate helper. -/
noncomputable def moves2Part2170 : MoveTable := (.node moves2Part2162 moves2Part2169)
/-- Generated certificate helper. -/
noncomputable def moves2Part2171 : MoveTable := (.node moves2Part2155 moves2Part2170)
/-- Generated certificate helper. -/
noncomputable def moves2Part2172 : MoveTable := (.node moves2Part2140 moves2Part2171)
/-- Generated certificate helper. -/
noncomputable def moves2Part2173 : MoveTable := (.node moves2Part2109 moves2Part2172)
/-- Generated certificate helper. -/
noncomputable def moves2Part2174 : MoveTable := (.leaf (⟨3, 0, (9,
    0, 0), ((-15, -8, 0), (-8, 15, 0), (0, 0, 17)), 0xe1, 0x11163, 0,
    0x90c0a2ddcd7c6023512742e61b3095⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2175 : MoveTable := (.leaf (⟨6, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8,
    0, 15)), 0x6c, 0x18a54, 0, 0x70a293aab01dd0534a8d9ad807d824⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2176 : MoveTable := (.node moves2Part2174 moves2Part2175)
/-- Generated certificate helper. -/
noncomputable def moves2Part2177 : MoveTable := (.leaf (⟨2, 2, (8, 0,
    0), ((15, 0, -8), (0, -17, 0), (-8, 0, -15)), 0x6c, 0x18a54, 0,
    0x30d9179e889b8355889095c09b29a5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2178 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0,
    0, 17)), 0x1e, 0xa760, 0, 0x5a03365aa4a18e98bc501c940b95ae⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2179 : MoveTable := (.node moves2Part2177 moves2Part2178)
/-- Generated certificate helper. -/
noncomputable def moves2Part2180 : MoveTable := (.node moves2Part2176 moves2Part2179)
/-- Generated certificate helper. -/
noncomputable def moves2Part2181 : MoveTable := (.leaf (⟨10, 5,
    (1, 0, 0), ((1, 12, 12), (12, 8, -9), (-12, 9, -8)), 0x4e, 0xbb10, 0,
    0x649492bcc715223b04905baa09a2ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2182 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (12,
    8, 9)), 0x27, 0x108e9, 0, 0x1242f0558ab14931c6e6a4a0873567⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2183 : MoveTable := (.node moves2Part2181 moves2Part2182)
/-- Generated certificate helper. -/
noncomputable def moves2Part2184 : MoveTable := (.leaf (⟨10, 5, (1, 0,
    0), ((1, -12, 12), (12, -8, -9), (-12, -9, -8)), 0xe4, 0x19115, 0,
    0x72c1544db70da04a08719312a794e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2185 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, -12, -12), (-12,
    -9, 8),
    (12, -8, 9)), 0x72, 0x22ec, 0, 0x951106b8eb88cd72da64489e1a814c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2186 : MoveTable := (.node moves2Part2184 moves2Part2185)
/-- Generated certificate helper. -/
noncomputable def moves2Part2187 : MoveTable := (.node moves2Part2183 moves2Part2186)
/-- Generated certificate helper. -/
noncomputable def moves2Part2188 : MoveTable := (.node moves2Part2180 moves2Part2187)
/-- Generated certificate helper. -/
noncomputable def moves2Part2189 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, 12, 8), (8, 12,
    -9), (12, 1, 12)), 0xc9, 0x2a63, 0,
    0xadb41254e80ce461416b990faca71⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2190 : MoveTable := (.leaf (⟨8, 15, (2, 0, 0), ((9, -12, 8), (12, 1,
    -12), (8,
    12, 9)), 0xc6, 0x2959, 0, 0x310e062cb390d17ac4566a60e5068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2191 : MoveTable := (.node moves2Part2189 moves2Part2190)
/-- Generated certificate helper. -/
noncomputable def moves2Part2192 : MoveTable := (.leaf (⟨5, 9, (15, 0,
    0), ((-9, 8, 12), (12, 12, 1), (-8, 9, -12)), 0x87, 0x1a14c, 0,
    0x8baa2bd2c99186d01c935c18a4142f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2193 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (8,
    -9, -12)), 0x2d, 0x1306c, 0, 0xbd056297024c071b646b26f4a8a2e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2194 : MoveTable := (.node moves2Part2192 moves2Part2193)
/-- Generated certificate helper. -/
noncomputable def moves2Part2195 : MoveTable := (.node moves2Part2191 moves2Part2194)
/-- Generated certificate helper. -/
noncomputable def moves2Part2196 : MoveTable := (.leaf (⟨5, 9,
    (15, 0, 0), ((-9, -8, 12), (12, -12, 1), (-8, -9, -12)), 0x78, 0x13948, 0,
    0x82d4c2a1e138264349a374455a5d36⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2197 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, 8, 12), (-12, 12,
    1), (8,
    9, -12)), 0xd2, 0x1a868, 0, 0x4da97155d168cd2990e0784a85320b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2198 : MoveTable := (.node moves2Part2196 moves2Part2197)
/-- Generated certificate helper. -/
noncomputable def moves2Part2199 : MoveTable := (.leaf (⟨7, 10, (15,
    0, 0), ((-9, -12, 8), (8, -12, -9), (12, -1, 12)), 0x9c, 0x10665, 0,
    0x35de8956332b2c01c0875868d489ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2200 : MoveTable := (.leaf (⟨8, 9, (2, 0, 0), ((9, 12, 8), (-12, 1,
    12), (8,
    -12, 9)), 0xc6, 0x13305, 0, 0x6216183d45010f390ccdade3672454⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2201 : MoveTable := (.node moves2Part2199 moves2Part2200)
/-- Generated certificate helper. -/
noncomputable def moves2Part2202 : MoveTable := (.node moves2Part2198 moves2Part2201)
/-- Generated certificate helper. -/
noncomputable def moves2Part2203 : MoveTable := (.node moves2Part2195 moves2Part2202)
/-- Generated certificate helper. -/
noncomputable def moves2Part2204 : MoveTable := (.node moves2Part2188 moves2Part2203)
/-- Generated certificate helper. -/
noncomputable def moves2Part2205 : MoveTable := (.leaf (⟨9, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x54a2b45aa9284c2a5e13035e41b1c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2206 : MoveTable := (.leaf (⟨9, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0,
    15, -8)), 0x1b, 0x2c688, 0, 0x6808f60ceebd2700944692971b2135⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2207 : MoveTable := (.node moves2Part2205 moves2Part2206)
/-- Generated certificate helper. -/
noncomputable def moves2Part2208 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2209 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2210 : MoveTable := (.node moves2Part2208 moves2Part2209)
/-- Generated certificate helper. -/
noncomputable def moves2Part2211 : MoveTable := (.node moves2Part2207 moves2Part2210)
/-- Generated certificate helper. -/
noncomputable def moves2Part2212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2214 : MoveTable := (.node moves2Part2212 moves2Part2213)
/-- Generated certificate helper. -/
noncomputable def moves2Part2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2217 : MoveTable := (.node moves2Part2215 moves2Part2216)
/-- Generated certificate helper. -/
noncomputable def moves2Part2218 : MoveTable := (.node moves2Part2214 moves2Part2217)
/-- Generated certificate helper. -/
noncomputable def moves2Part2219 : MoveTable := (.node moves2Part2211 moves2Part2218)
/-- Generated certificate helper. -/
noncomputable def moves2Part2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2221 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2222 : MoveTable := (.node moves2Part2220 moves2Part2221)
/-- Generated certificate helper. -/
noncomputable def moves2Part2223 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2224 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2225 : MoveTable := (.node moves2Part2223 moves2Part2224)
/-- Generated certificate helper. -/
noncomputable def moves2Part2226 : MoveTable := (.node moves2Part2222 moves2Part2225)
/-- Generated certificate helper. -/
noncomputable def moves2Part2227 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2229 : MoveTable := (.node moves2Part2227 moves2Part2228)
/-- Generated certificate helper. -/
noncomputable def moves2Part2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2232 : MoveTable := (.node moves2Part2230 moves2Part2231)
/-- Generated certificate helper. -/
noncomputable def moves2Part2233 : MoveTable := (.node moves2Part2229 moves2Part2232)
/-- Generated certificate helper. -/
noncomputable def moves2Part2234 : MoveTable := (.node moves2Part2226 moves2Part2233)
/-- Generated certificate helper. -/
noncomputable def moves2Part2235 : MoveTable := (.node moves2Part2219 moves2Part2234)
/-- Generated certificate helper. -/
noncomputable def moves2Part2236 : MoveTable := (.node moves2Part2204 moves2Part2235)
/-- Generated certificate helper. -/
noncomputable def moves2Part2237 : MoveTable := (.leaf (⟨3, 5, (15, 0, 0), ((-3, 22, 6), (-18, -6,
    13), (-14, 3, -18)),
    0x78, 0xc4e8, 0x1657aa2d3986909008809cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2238 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811, 0x10113067535d07993122ca0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2239 : MoveTable := (.node moves2Part2237 moves2Part2238)
/-- Generated certificate helper. -/
noncomputable def moves2Part2240 : MoveTable := (.leaf (⟨0, 7,
    (15, 0, 0), ((-3, 18, 14), (-22, -6, 3), (-6, 13, -18)), 0xc9, 0x14741,
    0x1403bd311ac482c1ac3102e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2241 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, -6, 22), (14, 18,
    3), (18,
    -13, -6)), 0x63, 0x545c, 0x1c63c04d620af081441a62b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2242 : MoveTable := (.node moves2Part2240 moves2Part2241)
/-- Generated certificate helper. -/
noncomputable def moves2Part2243 : MoveTable := (.node moves2Part2239 moves2Part2242)
/-- Generated certificate helper. -/
noncomputable def moves2Part2244 : MoveTable := (.leaf (⟨2, 6, (8, 0,
    0), ((3, 6, -22), (14, -18, -3), (-18, -13, -6)), 0x9c, 0x4ad1, 0x1e77112d606262ac0254103,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2245 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, 18, 14), (22, -6,
    3), (-6, -13, 18)), 0x36, 0xd423,
    0x16048543821c66b224788a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2246 : MoveTable := (.node moves2Part2244 moves2Part2245)
/-- Generated certificate helper. -/
noncomputable def moves2Part2247 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, -14, 18), (22,
    3,
    6), (6, -18, -13)), 0xe1, 0xc615, 0x1a38b10f205c082cca11527, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2248 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0),
    ((3, 22, 6), (18, -6, 13), (-14, -3, 18)), 0x78, 0x15119, 0x14440ce66416e480a26bc31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2249 : MoveTable := (.node moves2Part2247 moves2Part2248)
/-- Generated certificate helper. -/
noncomputable def moves2Part2250 : MoveTable := (.node moves2Part2246 moves2Part2249)
/-- Generated certificate helper. -/
noncomputable def moves2Part2251 : MoveTable := (.node moves2Part2243 moves2Part2250)
/-- Generated certificate helper. -/
noncomputable def moves2Part2252 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)),
    0x72, 0x2046b, 0x2b0446461dc6409492bdb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2253 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, -6, 18), (6,
    22, 3), (18, -3, -14)), 0xe4, 0x2340d, 0x4c581232c4876bdc1440ca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2254 : MoveTable := (.node moves2Part2252 moves2Part2253)
/-- Generated certificate helper. -/
noncomputable def moves2Part2255 : MoveTable := (.leaf (⟨4, 10,
    (16, 0, 0), ((13, 6, -18), (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881,
    0x2d316041a00a13dcc59e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2256 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (-18,
    14, -3)), 0xd8, 0x28711, 0x4a3bccd28e0042c298b1c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2257 : MoveTable := (.node moves2Part2255 moves2Part2256)
/-- Generated certificate helper. -/
noncomputable def moves2Part2258 : MoveTable := (.node moves2Part2254 moves2Part2257)
/-- Generated certificate helper. -/
noncomputable def moves2Part2259 : MoveTable := (.leaf (⟨7, 12, (16,
    0, 0), ((13, 6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x18221cb148d60705af540c8,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2260 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, -18, 6), (6, 3,
    22), (18, -14, -3)), 0x27, 0x466a,
    0x16171987190115250283da5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2261 : MoveTable := (.node moves2Part2259 moves2Part2260)
/-- Generated certificate helper. -/
noncomputable def moves2Part2262 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, 18, -6), (6, -3,
    -22), (-18, -14, -3)), 0x8d, 0x5313, 0x142800a3334ef0a50b231d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2263 : MoveTable := (.leaf (⟨4, 10, (16, 0,
    0), ((13, -6, -18), (6, 22, -3), (-18, 3, -14)), 0xe4, 0x1d284, 0x1a102868810c57304f49e2b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2264 : MoveTable := (.node moves2Part2262 moves2Part2263)
/-- Generated certificate helper. -/
noncomputable def moves2Part2265 : MoveTable := (.node moves2Part2261 moves2Part2264)
/-- Generated certificate helper. -/
noncomputable def moves2Part2266 : MoveTable := (.node moves2Part2258 moves2Part2265)
/-- Generated certificate helper. -/
noncomputable def moves2Part2267 : MoveTable := (.node moves2Part2251 moves2Part2266)
/-- Generated certificate helper. -/
noncomputable def moves2Part2268 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, -14, -18), (-6,
    18,
    -13), (-22, -3, 6)), 0x87, 0x2b214, 0x287414d19c4c4c5e602ca4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2269 : MoveTable := (.leaf (⟨3, 5, (15, 0, 0),
    ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0xab1a4e68b5ea02024609d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2270 : MoveTable := (.node moves2Part2268 moves2Part2269)
/-- Generated certificate helper. -/
noncomputable def moves2Part2271 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, 6, 22), (14, -18,
    3), (18, 13, -6)), 0x36, 0x2885a,
    0xce2bd88134f0510205a623, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2272 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3), (-6,
    -13, -18)), 0x9c, 0x22343, 0xa1206b4c4ef6b0b071026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2273 : MoveTable := (.node moves2Part2271 moves2Part2272)
/-- Generated certificate helper. -/
noncomputable def moves2Part2274 : MoveTable := (.node moves2Part2270 moves2Part2273)
/-- Generated certificate helper. -/
noncomputable def moves2Part2275 : MoveTable := (.leaf (⟨4, 17, (8,
    0, 0), ((3, -18, 14), (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0xb71a0850d21891ac388af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2276 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5,
    0xef899814b5c4008ab1c10a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2277 : MoveTable := (.node moves2Part2275 moves2Part2276)
/-- Generated certificate helper. -/
noncomputable def moves2Part2278 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13),
    (-14, 3, 18)), 0x87, 0x2a318, 0x8a5b99039903289208bc2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2279 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3,
    14, 18), (22, -3, 6), (6, 18, -13)), 0x1e, 0x21a13, 0x6d7008143e2c32a0b39522, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2280 : MoveTable := (.node moves2Part2278 moves2Part2279)
/-- Generated certificate helper. -/
noncomputable def moves2Part2281 : MoveTable := (.node moves2Part2277 moves2Part2280)
/-- Generated certificate helper. -/
noncomputable def moves2Part2282 : MoveTable := (.node moves2Part2274 moves2Part2281)
/-- Generated certificate helper. -/
noncomputable def moves2Part2283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2284 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2285 : MoveTable := (.node moves2Part2283 moves2Part2284)
/-- Generated certificate helper. -/
noncomputable def moves2Part2286 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2288 : MoveTable := (.node moves2Part2286 moves2Part2287)
/-- Generated certificate helper. -/
noncomputable def moves2Part2289 : MoveTable := (.node moves2Part2285 moves2Part2288)
/-- Generated certificate helper. -/
noncomputable def moves2Part2290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2292 : MoveTable := (.node moves2Part2290 moves2Part2291)
/-- Generated certificate helper. -/
noncomputable def moves2Part2293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2295 : MoveTable := (.node moves2Part2293 moves2Part2294)
/-- Generated certificate helper. -/
noncomputable def moves2Part2296 : MoveTable := (.node moves2Part2292 moves2Part2295)
/-- Generated certificate helper. -/
noncomputable def moves2Part2297 : MoveTable := (.node moves2Part2289 moves2Part2296)
/-- Generated certificate helper. -/
noncomputable def moves2Part2298 : MoveTable := (.node moves2Part2282 moves2Part2297)
/-- Generated certificate helper. -/
noncomputable def moves2Part2299 : MoveTable := (.node moves2Part2267 moves2Part2298)
/-- Generated certificate helper. -/
noncomputable def moves2Part2300 : MoveTable := (.node moves2Part2236 moves2Part2299)
/-- Generated certificate helper. -/
noncomputable def moves2Part2301 : MoveTable := (.node moves2Part2173 moves2Part2300)
/-- Generated certificate helper. -/
noncomputable def moves2Part2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2,
    -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2303 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2,
    1)), 0, 0x13305, 0x1cb782216353019c8241945, 0xadca492a8f1a66b885ac81c06122ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2304 : MoveTable := (.node moves2Part2302 moves2Part2303)
/-- Generated certificate helper. -/
noncomputable def moves2Part2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x1ea8a18d1400e094c322ce9, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1,
    -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2307 : MoveTable := (.node moves2Part2305 moves2Part2306)
/-- Generated certificate helper. -/
noncomputable def moves2Part2308 : MoveTable := (.node moves2Part2304 moves2Part2307)
/-- Generated certificate helper. -/
noncomputable def moves2Part2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2311 : MoveTable := (.node moves2Part2309 moves2Part2310)
/-- Generated certificate helper. -/
noncomputable def moves2Part2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2314 : MoveTable := (.node moves2Part2312 moves2Part2313)
/-- Generated certificate helper. -/
noncomputable def moves2Part2315 : MoveTable := (.node moves2Part2311 moves2Part2314)
/-- Generated certificate helper. -/
noncomputable def moves2Part2316 : MoveTable := (.node moves2Part2308 moves2Part2315)
/-- Generated certificate helper. -/
noncomputable def moves2Part2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2319 : MoveTable := (.node moves2Part2317 moves2Part2318)
/-- Generated certificate helper. -/
noncomputable def moves2Part2320 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2322 : MoveTable := (.node moves2Part2320 moves2Part2321)
/-- Generated certificate helper. -/
noncomputable def moves2Part2323 : MoveTable := (.node moves2Part2319 moves2Part2322)
/-- Generated certificate helper. -/
noncomputable def moves2Part2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2326 : MoveTable := (.node moves2Part2324 moves2Part2325)
/-- Generated certificate helper. -/
noncomputable def moves2Part2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2329 : MoveTable := (.node moves2Part2327 moves2Part2328)
/-- Generated certificate helper. -/
noncomputable def moves2Part2330 : MoveTable := (.node moves2Part2326 moves2Part2329)
/-- Generated certificate helper. -/
noncomputable def moves2Part2331 : MoveTable := (.node moves2Part2323 moves2Part2330)
/-- Generated certificate helper. -/
noncomputable def moves2Part2332 : MoveTable := (.node moves2Part2316 moves2Part2331)
/-- Generated certificate helper. -/
noncomputable def moves2Part2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2335 : MoveTable := (.node moves2Part2333 moves2Part2334)
/-- Generated certificate helper. -/
noncomputable def moves2Part2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2337 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2338 : MoveTable := (.node moves2Part2336 moves2Part2337)
/-- Generated certificate helper. -/
noncomputable def moves2Part2339 : MoveTable := (.node moves2Part2335 moves2Part2338)
/-- Generated certificate helper. -/
noncomputable def moves2Part2340 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2342 : MoveTable := (.node moves2Part2340 moves2Part2341)
/-- Generated certificate helper. -/
noncomputable def moves2Part2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2345 : MoveTable := (.node moves2Part2343 moves2Part2344)
/-- Generated certificate helper. -/
noncomputable def moves2Part2346 : MoveTable := (.node moves2Part2342 moves2Part2345)
/-- Generated certificate helper. -/
noncomputable def moves2Part2347 : MoveTable := (.node moves2Part2339 moves2Part2346)
/-- Generated certificate helper. -/
noncomputable def moves2Part2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2350 : MoveTable := (.node moves2Part2348 moves2Part2349)
/-- Generated certificate helper. -/
noncomputable def moves2Part2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2352 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2353 : MoveTable := (.node moves2Part2351 moves2Part2352)
/-- Generated certificate helper. -/
noncomputable def moves2Part2354 : MoveTable := (.node moves2Part2350 moves2Part2353)
/-- Generated certificate helper. -/
noncomputable def moves2Part2355 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2357 : MoveTable := (.node moves2Part2355 moves2Part2356)
/-- Generated certificate helper. -/
noncomputable def moves2Part2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2360 : MoveTable := (.node moves2Part2358 moves2Part2359)
/-- Generated certificate helper. -/
noncomputable def moves2Part2361 : MoveTable := (.node moves2Part2357 moves2Part2360)
/-- Generated certificate helper. -/
noncomputable def moves2Part2362 : MoveTable := (.node moves2Part2354 moves2Part2361)
/-- Generated certificate helper. -/
noncomputable def moves2Part2363 : MoveTable := (.node moves2Part2347 moves2Part2362)
/-- Generated certificate helper. -/
noncomputable def moves2Part2364 : MoveTable := (.node moves2Part2332 moves2Part2363)
/-- Generated certificate helper. -/
noncomputable def moves2Part2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981, 0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)), 0xc6, 0, 0x8661c0f1a545741115844d,
    0x7ac2894c04b9cacb1934729b010eb1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2367 : MoveTable := (.node moves2Part2365 moves2Part2366)
/-- Generated certificate helper. -/
noncomputable def moves2Part2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0, 0xe62bd615088e8362c40069, 0x8c8c0651eb45ea50ba6321ed0129a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x87, 0, 0xc44bca7530608c10e13561,
    0x689d554603b24d4b94ec0c9e059113⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2370 : MoveTable := (.node moves2Part2368 moves2Part2369)
/-- Generated certificate helper. -/
noncomputable def moves2Part2371 : MoveTable := (.node moves2Part2367 moves2Part2370)
/-- Generated certificate helper. -/
noncomputable def moves2Part2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0, 0), (0,
    3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0,
    0x2112840438c465a1ec525cd, 0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2374 : MoveTable := (.node moves2Part2372 moves2Part2373)
/-- Generated certificate helper. -/
noncomputable def moves2Part2375 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2377 : MoveTable := (.node moves2Part2375 moves2Part2376)
/-- Generated certificate helper. -/
noncomputable def moves2Part2378 : MoveTable := (.node moves2Part2374 moves2Part2377)
/-- Generated certificate helper. -/
noncomputable def moves2Part2379 : MoveTable := (.node moves2Part2371 moves2Part2378)
/-- Generated certificate helper. -/
noncomputable def moves2Part2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2382 : MoveTable := (.node moves2Part2380 moves2Part2381)
/-- Generated certificate helper. -/
noncomputable def moves2Part2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2384 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2385 : MoveTable := (.node moves2Part2383 moves2Part2384)
/-- Generated certificate helper. -/
noncomputable def moves2Part2386 : MoveTable := (.node moves2Part2382 moves2Part2385)
/-- Generated certificate helper. -/
noncomputable def moves2Part2387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2388 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2389 : MoveTable := (.node moves2Part2387 moves2Part2388)
/-- Generated certificate helper. -/
noncomputable def moves2Part2390 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2392 : MoveTable := (.node moves2Part2390 moves2Part2391)
/-- Generated certificate helper. -/
noncomputable def moves2Part2393 : MoveTable := (.node moves2Part2389 moves2Part2392)
/-- Generated certificate helper. -/
noncomputable def moves2Part2394 : MoveTable := (.node moves2Part2386 moves2Part2393)
/-- Generated certificate helper. -/
noncomputable def moves2Part2395 : MoveTable := (.node moves2Part2379 moves2Part2394)
/-- Generated certificate helper. -/
noncomputable def moves2Part2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2398 : MoveTable := (.node moves2Part2396 moves2Part2397)
/-- Generated certificate helper. -/
noncomputable def moves2Part2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2401 : MoveTable := (.node moves2Part2399 moves2Part2400)
/-- Generated certificate helper. -/
noncomputable def moves2Part2402 : MoveTable := (.node moves2Part2398 moves2Part2401)
/-- Generated certificate helper. -/
noncomputable def moves2Part2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2405 : MoveTable := (.node moves2Part2403 moves2Part2404)
/-- Generated certificate helper. -/
noncomputable def moves2Part2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2408 : MoveTable := (.node moves2Part2406 moves2Part2407)
/-- Generated certificate helper. -/
noncomputable def moves2Part2409 : MoveTable := (.node moves2Part2405 moves2Part2408)
/-- Generated certificate helper. -/
noncomputable def moves2Part2410 : MoveTable := (.node moves2Part2402 moves2Part2409)
/-- Generated certificate helper. -/
noncomputable def moves2Part2411 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2413 : MoveTable := (.node moves2Part2411 moves2Part2412)
/-- Generated certificate helper. -/
noncomputable def moves2Part2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2416 : MoveTable := (.node moves2Part2414 moves2Part2415)
/-- Generated certificate helper. -/
noncomputable def moves2Part2417 : MoveTable := (.node moves2Part2413 moves2Part2416)
/-- Generated certificate helper. -/
noncomputable def moves2Part2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2420 : MoveTable := (.node moves2Part2418 moves2Part2419)
/-- Generated certificate helper. -/
noncomputable def moves2Part2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2423 : MoveTable := (.node moves2Part2421 moves2Part2422)
/-- Generated certificate helper. -/
noncomputable def moves2Part2424 : MoveTable := (.node moves2Part2420 moves2Part2423)
/-- Generated certificate helper. -/
noncomputable def moves2Part2425 : MoveTable := (.node moves2Part2417 moves2Part2424)
/-- Generated certificate helper. -/
noncomputable def moves2Part2426 : MoveTable := (.node moves2Part2410 moves2Part2425)
/-- Generated certificate helper. -/
noncomputable def moves2Part2427 : MoveTable := (.node moves2Part2395 moves2Part2426)
/-- Generated certificate helper. -/
noncomputable def moves2Part2428 : MoveTable := (.node moves2Part2364 moves2Part2427)
/-- Generated certificate helper. -/
noncomputable def moves2Part2429 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4, 0xa12b, 0,
    0x256cc9850b49cd4809f1734b702a43⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2430 : MoveTable := (.leaf (⟨4, 2, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (8,
    0, -15)), 0x93, 0x3a8c, 0, 0x696ca02657241620d66ea21e7644c3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2431 : MoveTable := (.node moves2Part2429 moves2Part2430)
/-- Generated certificate helper. -/
noncomputable def moves2Part2432 : MoveTable := (.leaf (⟨0, 1, (8, 0,
    0), ((15, 0, -8), (0, 17, 0), (8, 0, 15)), 0x93, 0x3a8c, 0, 0x91f66026ba34d241477ac0ea8a5c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2433 : MoveTable := (.leaf (⟨10, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0,
    0x7b28640cf10ceae22e02b01b22dd49⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2434 : MoveTable := (.node moves2Part2432 moves2Part2433)
/-- Generated certificate helper. -/
noncomputable def moves2Part2435 : MoveTable := (.node moves2Part2431 moves2Part2434)
/-- Generated certificate helper. -/
noncomputable def moves2Part2436 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 12, 12),
    (12, -9, 8), (-12, -8, 9)), 0x72, 0x19942, 0, 0x401aebae75804961d2227a4f2330aa⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2437 : MoveTable := (.leaf (⟨10,
    7, (16, 0, 0), ((-1, -12, 12), (12, -9, -8), (12, 8, 9)), 0x72, 0x8ae2, 0,
    0xa3ee9b0d4c04e45a9c30110ce42db1⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2438 : MoveTable := (.node moves2Part2436 moves2Part2437)
/-- Generated certificate helper. -/
noncomputable def moves2Part2439 : MoveTable := (.leaf (⟨2, 7, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (12, 9, 8)), 0x4e, 0x1754, 0, 0x5ba246890681c352ce401a58f552d7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2440 : MoveTable := (.leaf (⟨5, 6, (1,
    0, 0), ((1, -12, -12), (-12, 8, -9), (12, 9, -8)), 0x4e, 0x10665, 0,
    0x582526af25a65b8cd1741743c9a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2441 : MoveTable := (.node moves2Part2439 moves2Part2440)
/-- Generated certificate helper. -/
noncomputable def moves2Part2442 : MoveTable := (.node moves2Part2438 moves2Part2441)
/-- Generated certificate helper. -/
noncomputable def moves2Part2443 : MoveTable := (.node moves2Part2435 moves2Part2442)
/-- Generated certificate helper. -/
noncomputable def moves2Part2444 : MoveTable := (.leaf (⟨11, 11, (2, 0, 0), ((9,
    -12, -8), (-8, -12, 9), (12, 1, 12)), 0x9c, 0x18ab, 0, 0xbb562a3d883563254ec00c1c9190a7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2445 : MoveTable := (.leaf (⟨7, 12, (2, 0, 0), ((9, -12, 8), (8, 12,
    9), (-12, -1, 12)), 0x9c, 0x13948, 0,
    0x100836a8d789d34b54327ae6c4160e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2446 : MoveTable := (.node moves2Part2444 moves2Part2445)
/-- Generated certificate helper. -/
noncomputable def moves2Part2447 : MoveTable := (.leaf (⟨7, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (-8, 9, -12)), 0x87, 0x1a14c, 0, 0x8baa2bd2c99186d01c935c18a4142f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2448 : MoveTable := (.leaf (⟨10, 10, (2,
    0, 0), ((9, -8, 12), (-8, 9, 12), (-12, -12, 1)), 0xb4, 0x22ec, 0,
    0x1354172d343c083032c5aa27789a4f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2449 : MoveTable := (.node moves2Part2447 moves2Part2448)
/-- Generated certificate helper. -/
noncomputable def moves2Part2450 : MoveTable := (.node moves2Part2446 moves2Part2449)
/-- Generated certificate helper. -/
noncomputable def moves2Part2451 : MoveTable := (.leaf (⟨9, 15, (15, 0, 0), ((-9, -8, 12),
    (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0, 0xb9e9a3550b4455b8d125826429987⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2452 : MoveTable := (.leaf (⟨9, 13, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (12, -12, -1)), 0xb4, 0xb82a, 0,
    0x5ca140d99579c51b8083714c94366a⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2453 : MoveTable := (.node moves2Part2451 moves2Part2452)
/-- Generated certificate helper. -/
noncomputable def moves2Part2454 : MoveTable := (.leaf (⟨4, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (8, -12, -9)), 0xc6, 0x14e5, 0, 0x2cdaab46500baa4050e348aec419eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2455 : MoveTable := (.leaf (⟨9, 12,
    (15, 0, 0), ((-9, -12, -8), (-8, 12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0,
    0x5bd932a1d0ada413c68900864536e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2456 : MoveTable := (.node moves2Part2454 moves2Part2455)
/-- Generated certificate helper. -/
noncomputable def moves2Part2457 : MoveTable := (.node moves2Part2453 moves2Part2456)
/-- Generated certificate helper. -/
noncomputable def moves2Part2458 : MoveTable := (.node moves2Part2450 moves2Part2457)
/-- Generated certificate helper. -/
noncomputable def moves2Part2459 : MoveTable := (.node moves2Part2443 moves2Part2458)
/-- Generated certificate helper. -/
noncomputable def moves2Part2460 : MoveTable := (.leaf (⟨8, 16, (0, 15,
    0), ((17, 0, 0), (0, 8, -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x54a2b45aa9284c2a5e13035e41b1c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2461 : MoveTable := (.leaf (⟨9, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0,
    -15, 8)), 0x4e, 0x25650, 0, 0x5da4955628088a6bce90231a7039e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2462 : MoveTable := (.node moves2Part2460 moves2Part2461)
/-- Generated certificate helper. -/
noncomputable def moves2Part2463 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2464 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2465 : MoveTable := (.node moves2Part2463 moves2Part2464)
/-- Generated certificate helper. -/
noncomputable def moves2Part2466 : MoveTable := (.node moves2Part2462 moves2Part2465)
/-- Generated certificate helper. -/
noncomputable def moves2Part2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2469 : MoveTable := (.node moves2Part2467 moves2Part2468)
/-- Generated certificate helper. -/
noncomputable def moves2Part2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2472 : MoveTable := (.node moves2Part2470 moves2Part2471)
/-- Generated certificate helper. -/
noncomputable def moves2Part2473 : MoveTable := (.node moves2Part2469 moves2Part2472)
/-- Generated certificate helper. -/
noncomputable def moves2Part2474 : MoveTable := (.node moves2Part2466 moves2Part2473)
/-- Generated certificate helper. -/
noncomputable def moves2Part2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2476 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2477 : MoveTable := (.node moves2Part2475 moves2Part2476)
/-- Generated certificate helper. -/
noncomputable def moves2Part2478 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2480 : MoveTable := (.node moves2Part2478 moves2Part2479)
/-- Generated certificate helper. -/
noncomputable def moves2Part2481 : MoveTable := (.node moves2Part2477 moves2Part2480)
/-- Generated certificate helper. -/
noncomputable def moves2Part2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2484 : MoveTable := (.node moves2Part2482 moves2Part2483)
/-- Generated certificate helper. -/
noncomputable def moves2Part2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2487 : MoveTable := (.node moves2Part2485 moves2Part2486)
/-- Generated certificate helper. -/
noncomputable def moves2Part2488 : MoveTable := (.node moves2Part2484 moves2Part2487)
/-- Generated certificate helper. -/
noncomputable def moves2Part2489 : MoveTable := (.node moves2Part2481 moves2Part2488)
/-- Generated certificate helper. -/
noncomputable def moves2Part2490 : MoveTable := (.node moves2Part2474 moves2Part2489)
/-- Generated certificate helper. -/
noncomputable def moves2Part2491 : MoveTable := (.node moves2Part2459 moves2Part2490)
/-- Generated certificate helper. -/
noncomputable def moves2Part2492 : MoveTable := (.leaf (⟨0, 1, (15, 0, 0), ((-3, 22, 6), (14, -3,
    18), (-18, -6, 13)),
    0x1e, 0x1c0a9, 0x1045ba2929c4a1982c801af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2493 : MoveTable := (.leaf (⟨3, 4, (8, 0, 0), ((3, -14, 18), (6,
    18, 13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0x1220b4665b1f171d102a880, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2494 : MoveTable := (.node moves2Part2492 moves2Part2493)
/-- Generated certificate helper. -/
noncomputable def moves2Part2495 : MoveTable := (.leaf (⟨2, 0,
    (15, 0, 0), ((-3, 18, 14), (22, 6, -3), (6, -13, 18)), 0x36, 0xc15a,
    0x1a3221d10302f3414b29c49, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2496 : MoveTable := (.leaf (⟨11, 23, (15, 0, 0), ((-3, 6, -22), (14,
    18, 3), (18,
    -13, -6)), 0x9c, 0x1d284, 0x1252402a5bcc810da703a2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2497 : MoveTable := (.node moves2Part2495 moves2Part2496)
/-- Generated certificate helper. -/
noncomputable def moves2Part2498 : MoveTable := (.node moves2Part2494 moves2Part2497)
/-- Generated certificate helper. -/
noncomputable def moves2Part2499 : MoveTable := (.leaf (⟨9, 16, (15,
    0, 0), ((-3, -6, 22), (-14, 18, 3), (-18, -13, -6)), 0xc9, 0x58ca, 0x1c67950c68a07228015c523,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2500 : MoveTable := (.leaf (⟨6, 22, (8, 0, 0), ((3, 18, 14), (-22, 6,
    -3), (6, 13, -18)), 0xc9, 0x152e0,
    0x183709a083d2552e27404c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2501 : MoveTable := (.node moves2Part2499 moves2Part2500)
/-- Generated certificate helper. -/
noncomputable def moves2Part2502 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (22, 3, 6)), 0x2d, 0x1d284, 0x101839aa38d828a4cf01564, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2503 : MoveTable := (.leaf (⟨4, 16, (8, 0, 0),
    ((3, 22, 6), (14, 3, -18), (18, -6, 13)), 0x1e, 0x5313, 0x1c6608a77c10d504804ac71, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2504 : MoveTable := (.node moves2Part2502 moves2Part2503)
/-- Generated certificate helper. -/
noncomputable def moves2Part2505 : MoveTable := (.node moves2Part2501 moves2Part2504)
/-- Generated certificate helper. -/
noncomputable def moves2Part2506 : MoveTable := (.node moves2Part2498 moves2Part2505)
/-- Generated certificate helper. -/
noncomputable def moves2Part2507 : MoveTable := (.leaf (⟨0, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0x2d1c006515047098f3a571, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2508 : MoveTable := (.leaf (⟨11, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0x2b60dc0344e4521227c0ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2509 : MoveTable := (.node moves2Part2507 moves2Part2508)
/-- Generated certificate helper. -/
noncomputable def moves2Part2510 : MoveTable := (.leaf (⟨1, 10,
    (7, 0, 0), ((-13, -6, 18), (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0x2d316041a00a13dcc59e29,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2511 : MoveTable := (.leaf (⟨10, 14, (16, 0, 0), ((13, 18, 6), (-18,
    14, -3), (6, 3, -22)), 0x1b, 0x22343,
    0xf228c8286226a46b83987, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2512 : MoveTable := (.node moves2Part2510 moves2Part2511)
/-- Generated certificate helper. -/
noncomputable def moves2Part2513 : MoveTable := (.node moves2Part2509 moves2Part2512)
/-- Generated certificate helper. -/
noncomputable def moves2Part2514 : MoveTable := (.leaf (⟨11, 10, (7, 0, 0), ((-13, -6, -18),
    (-6, 22, -3), (18, 3, -14)), 0x1b, 0x1d811, 0x1a12989040d407898e5c4e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2515 : MoveTable := (.leaf (⟨7, 14,
    (16, 0, 0), ((13, 18, -6), (-18, 14, 3), (6, 3, 22)), 0x4e, 0x1422b,
    0x1e051106094514b563831c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2516 : MoveTable := (.node moves2Part2514 moves2Part2515)
/-- Generated certificate helper. -/
noncomputable def moves2Part2517 : MoveTable := (.leaf (⟨4, 9, (16, 0, 0), ((13, -18, 6), (-6, 3,
    22),
    (18, 14, 3)), 0x8d, 0x5313, 0x142800a3334ef0a50b231d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2518 : MoveTable := (.leaf (⟨3, 11, (7, 0, 0), ((-13,
    6, 18), (-18, 3, -14), (-6, -22, 3)), 0x72, 0x1560c, 0x1230b84c818e46bc0b51628, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2519 : MoveTable := (.node moves2Part2517 moves2Part2518)
/-- Generated certificate helper. -/
noncomputable def moves2Part2520 : MoveTable := (.node moves2Part2516 moves2Part2519)
/-- Generated certificate helper. -/
noncomputable def moves2Part2521 : MoveTable := (.node moves2Part2513 moves2Part2520)
/-- Generated certificate helper. -/
noncomputable def moves2Part2522 : MoveTable := (.node moves2Part2506 moves2Part2521)
/-- Generated certificate helper. -/
noncomputable def moves2Part2523 : MoveTable := (.leaf (⟨9, 4, (15, 0, 0), ((-3, -14, -18), (-6,
    18, -13), (22, 3,
    -6)), 0xd2, 0x2340d, 0x497c56c1982d441c702885, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2524 : MoveTable := (.leaf (⟨1, 5, (15, 0, 0), ((-3, -22, 6),
    (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0xab1a4e68b5ea02024609d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2525 : MoveTable := (.node moves2Part2523 moves2Part2524)
/-- Generated certificate helper. -/
noncomputable def moves2Part2526 : MoveTable := (.leaf (⟨8, 16, (15, 0, 0), ((-3, -6, -22), (-14,
    18, -3), (-18, -13, 6)), 0x36, 0x2885a,
    0xce2bd88134f0510205a623, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2527 : MoveTable := (.leaf (⟨4, 0, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (-6, -13,
    -18)), 0x63, 0x21558, 0x6d0bc0c7448852cd049c45, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2528 : MoveTable := (.node moves2Part2526 moves2Part2527)
/-- Generated certificate helper. -/
noncomputable def moves2Part2529 : MoveTable := (.node moves2Part2525 moves2Part2528)
/-- Generated certificate helper. -/
noncomputable def moves2Part2530 : MoveTable := (.leaf (⟨0, 22, (15, 0,
    0), ((-3, 18, -14), (22, 6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1, 0x6c4960f681c289d4b204c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2531 : MoveTable := (.leaf (⟨10, 23, (15, 0, 0), ((-3, 6, 22), (14,
    18, -3), (18, -13, 6)), 0x63, 0x2b214,
    0xa9811417ad06188ed045cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2532 : MoveTable := (.node moves2Part2530 moves2Part2531)
/-- Generated certificate helper. -/
noncomputable def moves2Part2533 : MoveTable := (.leaf (⟨5, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13),
    (-14, 3, 18)), 0x87, 0x2a318, 0x8a5b99039903289208bc2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2534 : MoveTable := (.leaf (⟨10, 17, (15, 0, 0),
    ((-3, 14, 18), (-22, 3, -6), (6, 18, -13)), 0xb4, 0x298d0, 0xb40cc17260a2322d29de2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2535 : MoveTable := (.node moves2Part2533 moves2Part2534)
/-- Generated certificate helper. -/
noncomputable def moves2Part2536 : MoveTable := (.node moves2Part2532 moves2Part2535)
/-- Generated certificate helper. -/
noncomputable def moves2Part2537 : MoveTable := (.node moves2Part2529 moves2Part2536)
/-- Generated certificate helper. -/
noncomputable def moves2Part2538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2539 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2540 : MoveTable := (.node moves2Part2538 moves2Part2539)
/-- Generated certificate helper. -/
noncomputable def moves2Part2541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2543 : MoveTable := (.node moves2Part2541 moves2Part2542)
/-- Generated certificate helper. -/
noncomputable def moves2Part2544 : MoveTable := (.node moves2Part2540 moves2Part2543)
/-- Generated certificate helper. -/
noncomputable def moves2Part2545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2547 : MoveTable := (.node moves2Part2545 moves2Part2546)
/-- Generated certificate helper. -/
noncomputable def moves2Part2548 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2550 : MoveTable := (.node moves2Part2548 moves2Part2549)
/-- Generated certificate helper. -/
noncomputable def moves2Part2551 : MoveTable := (.node moves2Part2547 moves2Part2550)
/-- Generated certificate helper. -/
noncomputable def moves2Part2552 : MoveTable := (.node moves2Part2544 moves2Part2551)
/-- Generated certificate helper. -/
noncomputable def moves2Part2553 : MoveTable := (.node moves2Part2537 moves2Part2552)
/-- Generated certificate helper. -/
noncomputable def moves2Part2554 : MoveTable := (.node moves2Part2522 moves2Part2553)
/-- Generated certificate helper. -/
noncomputable def moves2Part2555 : MoveTable := (.node moves2Part2491 moves2Part2554)
/-- Generated certificate helper. -/
noncomputable def moves2Part2556 : MoveTable := (.node moves2Part2428 moves2Part2555)
/-- Generated certificate helper. -/
noncomputable def moves2Part2557 : MoveTable := (.node moves2Part2301 moves2Part2556)
/-- Generated certificate helper. -/
noncomputable def moves2Part2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0),
    ((-1, 2, 2), (2, 2, -1), (-2, 1, -2)), 0, 0x10665, 0x10d0ac714be0a28806638e4,
    0xabcca2168363a4282408bb6cb09e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2559 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127, 0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2560 : MoveTable := (.node moves2Part2558 moves2Part2559)
/-- Generated certificate helper. -/
noncomputable def moves2Part2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x1ea8a18d1400e094c322ce9, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2562 : MoveTable := (.leaf (⟨2, 3, (2, 0, 0), ((-1,
    -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2563 : MoveTable := (.node moves2Part2561 moves2Part2562)
/-- Generated certificate helper. -/
noncomputable def moves2Part2564 : MoveTable := (.node moves2Part2560 moves2Part2563)
/-- Generated certificate helper. -/
noncomputable def moves2Part2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2567 : MoveTable := (.node moves2Part2565 moves2Part2566)
/-- Generated certificate helper. -/
noncomputable def moves2Part2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2570 : MoveTable := (.node moves2Part2568 moves2Part2569)
/-- Generated certificate helper. -/
noncomputable def moves2Part2571 : MoveTable := (.node moves2Part2567 moves2Part2570)
/-- Generated certificate helper. -/
noncomputable def moves2Part2572 : MoveTable := (.node moves2Part2564 moves2Part2571)
/-- Generated certificate helper. -/
noncomputable def moves2Part2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2575 : MoveTable := (.node moves2Part2573 moves2Part2574)
/-- Generated certificate helper. -/
noncomputable def moves2Part2576 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2578 : MoveTable := (.node moves2Part2576 moves2Part2577)
/-- Generated certificate helper. -/
noncomputable def moves2Part2579 : MoveTable := (.node moves2Part2575 moves2Part2578)
/-- Generated certificate helper. -/
noncomputable def moves2Part2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2582 : MoveTable := (.node moves2Part2580 moves2Part2581)
/-- Generated certificate helper. -/
noncomputable def moves2Part2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2585 : MoveTable := (.node moves2Part2583 moves2Part2584)
/-- Generated certificate helper. -/
noncomputable def moves2Part2586 : MoveTable := (.node moves2Part2582 moves2Part2585)
/-- Generated certificate helper. -/
noncomputable def moves2Part2587 : MoveTable := (.node moves2Part2579 moves2Part2586)
/-- Generated certificate helper. -/
noncomputable def moves2Part2588 : MoveTable := (.node moves2Part2572 moves2Part2587)
/-- Generated certificate helper. -/
noncomputable def moves2Part2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2591 : MoveTable := (.node moves2Part2589 moves2Part2590)
/-- Generated certificate helper. -/
noncomputable def moves2Part2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2593 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2594 : MoveTable := (.node moves2Part2592 moves2Part2593)
/-- Generated certificate helper. -/
noncomputable def moves2Part2595 : MoveTable := (.node moves2Part2591 moves2Part2594)
/-- Generated certificate helper. -/
noncomputable def moves2Part2596 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2598 : MoveTable := (.node moves2Part2596 moves2Part2597)
/-- Generated certificate helper. -/
noncomputable def moves2Part2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2601 : MoveTable := (.node moves2Part2599 moves2Part2600)
/-- Generated certificate helper. -/
noncomputable def moves2Part2602 : MoveTable := (.node moves2Part2598 moves2Part2601)
/-- Generated certificate helper. -/
noncomputable def moves2Part2603 : MoveTable := (.node moves2Part2595 moves2Part2602)
/-- Generated certificate helper. -/
noncomputable def moves2Part2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2606 : MoveTable := (.node moves2Part2604 moves2Part2605)
/-- Generated certificate helper. -/
noncomputable def moves2Part2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2608 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2609 : MoveTable := (.node moves2Part2607 moves2Part2608)
/-- Generated certificate helper. -/
noncomputable def moves2Part2610 : MoveTable := (.node moves2Part2606 moves2Part2609)
/-- Generated certificate helper. -/
noncomputable def moves2Part2611 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2613 : MoveTable := (.node moves2Part2611 moves2Part2612)
/-- Generated certificate helper. -/
noncomputable def moves2Part2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2616 : MoveTable := (.node moves2Part2614 moves2Part2615)
/-- Generated certificate helper. -/
noncomputable def moves2Part2617 : MoveTable := (.node moves2Part2613 moves2Part2616)
/-- Generated certificate helper. -/
noncomputable def moves2Part2618 : MoveTable := (.node moves2Part2610 moves2Part2617)
/-- Generated certificate helper. -/
noncomputable def moves2Part2619 : MoveTable := (.node moves2Part2603 moves2Part2618)
/-- Generated certificate helper. -/
noncomputable def moves2Part2620 : MoveTable := (.node moves2Part2588 moves2Part2619)
/-- Generated certificate helper. -/
noncomputable def moves2Part2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0), ((-3, -4, 0), (0, 0,
    5), (4, -3, 0)), 0x2d, 0, 0xa71816d2190e4be1113141, 0x25ec9934ae9855178050a2c683b2a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3), (0, 5, 0)), 0x36, 0, 0xe67104a0ade5645b048c08,
    0x5be8c01a512d6e81cdc14b542858e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2623 : MoveTable := (.node moves2Part2621 moves2Part2622)
/-- Generated certificate helper. -/
noncomputable def moves2Part2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4, 0, -3)), 0x93, 0, 0x862a923780ec8a20e6882b, 0x202724056f614f7a24d68d4628354e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2626 : MoveTable := (.node moves2Part2624 moves2Part2625)
/-- Generated certificate helper. -/
noncomputable def moves2Part2627 : MoveTable := (.node moves2Part2623 moves2Part2626)
/-- Generated certificate helper. -/
noncomputable def moves2Part2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0, 0), (0,
    4, -3), (0, 3, 4)), 0x1b, 0, 0x23001ca2098835bd0c4a9ae, 0x2bda60b9825216919c0484653a56d7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0,
    0x21120c26288074316f729a9, 0x8c272ad2f638c804292b794cd7044c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2630 : MoveTable := (.node moves2Part2628 moves2Part2629)
/-- Generated certificate helper. -/
noncomputable def moves2Part2631 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2633 : MoveTable := (.node moves2Part2631 moves2Part2632)
/-- Generated certificate helper. -/
noncomputable def moves2Part2634 : MoveTable := (.node moves2Part2630 moves2Part2633)
/-- Generated certificate helper. -/
noncomputable def moves2Part2635 : MoveTable := (.node moves2Part2627 moves2Part2634)
/-- Generated certificate helper. -/
noncomputable def moves2Part2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2638 : MoveTable := (.node moves2Part2636 moves2Part2637)
/-- Generated certificate helper. -/
noncomputable def moves2Part2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2640 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2641 : MoveTable := (.node moves2Part2639 moves2Part2640)
/-- Generated certificate helper. -/
noncomputable def moves2Part2642 : MoveTable := (.node moves2Part2638 moves2Part2641)
/-- Generated certificate helper. -/
noncomputable def moves2Part2643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2644 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2645 : MoveTable := (.node moves2Part2643 moves2Part2644)
/-- Generated certificate helper. -/
noncomputable def moves2Part2646 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2648 : MoveTable := (.node moves2Part2646 moves2Part2647)
/-- Generated certificate helper. -/
noncomputable def moves2Part2649 : MoveTable := (.node moves2Part2645 moves2Part2648)
/-- Generated certificate helper. -/
noncomputable def moves2Part2650 : MoveTable := (.node moves2Part2642 moves2Part2649)
/-- Generated certificate helper. -/
noncomputable def moves2Part2651 : MoveTable := (.node moves2Part2635 moves2Part2650)
/-- Generated certificate helper. -/
noncomputable def moves2Part2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2654 : MoveTable := (.node moves2Part2652 moves2Part2653)
/-- Generated certificate helper. -/
noncomputable def moves2Part2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2657 : MoveTable := (.node moves2Part2655 moves2Part2656)
/-- Generated certificate helper. -/
noncomputable def moves2Part2658 : MoveTable := (.node moves2Part2654 moves2Part2657)
/-- Generated certificate helper. -/
noncomputable def moves2Part2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2661 : MoveTable := (.node moves2Part2659 moves2Part2660)
/-- Generated certificate helper. -/
noncomputable def moves2Part2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2664 : MoveTable := (.node moves2Part2662 moves2Part2663)
/-- Generated certificate helper. -/
noncomputable def moves2Part2665 : MoveTable := (.node moves2Part2661 moves2Part2664)
/-- Generated certificate helper. -/
noncomputable def moves2Part2666 : MoveTable := (.node moves2Part2658 moves2Part2665)
/-- Generated certificate helper. -/
noncomputable def moves2Part2667 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2669 : MoveTable := (.node moves2Part2667 moves2Part2668)
/-- Generated certificate helper. -/
noncomputable def moves2Part2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2672 : MoveTable := (.node moves2Part2670 moves2Part2671)
/-- Generated certificate helper. -/
noncomputable def moves2Part2673 : MoveTable := (.node moves2Part2669 moves2Part2672)
/-- Generated certificate helper. -/
noncomputable def moves2Part2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2676 : MoveTable := (.node moves2Part2674 moves2Part2675)
/-- Generated certificate helper. -/
noncomputable def moves2Part2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2679 : MoveTable := (.node moves2Part2677 moves2Part2678)
/-- Generated certificate helper. -/
noncomputable def moves2Part2680 : MoveTable := (.node moves2Part2676 moves2Part2679)
/-- Generated certificate helper. -/
noncomputable def moves2Part2681 : MoveTable := (.node moves2Part2673 moves2Part2680)
/-- Generated certificate helper. -/
noncomputable def moves2Part2682 : MoveTable := (.node moves2Part2666 moves2Part2681)
/-- Generated certificate helper. -/
noncomputable def moves2Part2683 : MoveTable := (.node moves2Part2651 moves2Part2682)
/-- Generated certificate helper. -/
noncomputable def moves2Part2684 : MoveTable := (.node moves2Part2620 moves2Part2683)
/-- Generated certificate helper. -/
noncomputable def moves2Part2685 : MoveTable := (.leaf (⟨10, 0, (9, 0, 0), ((-15, -8, 0), (-8, 15,
    0), (0, 0, 17)), 0xe1, 0x11163, 0,
    0x90c0a2ddcd7c6023512742e61b3095⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2686 : MoveTable := (.leaf (⟨3, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8,
    0, 15)), 0xc6, 0x3855, 0, 0x5cc0cb3c81919b4b8ca81393151e15⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2687 : MoveTable := (.node moves2Part2685 moves2Part2686)
/-- Generated certificate helper. -/
noncomputable def moves2Part2688 : MoveTable := (.leaf (⟨9, 3, (8, 0,
    0), ((15, 0, -8), (-8, 0, -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x11db571209bb0b6504138d06b921e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2689 : MoveTable := (.leaf (⟨7, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0,
    0, 17)), 0x1e, 0xa760, 0, 0x5a03365aa4a18e98bc501c940b95ae⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2690 : MoveTable := (.node moves2Part2688 moves2Part2689)
/-- Generated certificate helper. -/
noncomputable def moves2Part2691 : MoveTable := (.node moves2Part2687 moves2Part2690)
/-- Generated certificate helper. -/
noncomputable def moves2Part2692 : MoveTable := (.leaf (⟨4, 7,
    (1, 0, 0), ((1, 12, 12), (-12, 9, -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x6c50b338440c2a791413532c3ba68f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2693 : MoveTable := (.leaf (⟨8, 6, (1, 0, 0), ((1, 12, -12), (-12, -8,
    -9),
    (12, -9, -8)), 0xe4, 0x2a63, 0, 0x83a8b91d0d1de26b10b30804c4a9f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2694 : MoveTable := (.node moves2Part2692 moves2Part2693)
/-- Generated certificate helper. -/
noncomputable def moves2Part2695 : MoveTable := (.leaf (⟨10, 6,
    (1, 0, 0), ((1, -12, 12), (-12, 8, 9), (12, 9, 8)), 0x1b, 0x270d, 0,
    0x6a0f25d1d0346e399496abd4960801⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2696 : MoveTable := (.leaf (⟨9, 5, (16, 0, 0), ((-1, 12, 12), (-12,
    -9, 8),
    (12, -8, 9)), 0x8d, 0x1942c, 0, 0xacd7773408b1030146835158691d2f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2697 : MoveTable := (.node moves2Part2695 moves2Part2696)
/-- Generated certificate helper. -/
noncomputable def moves2Part2698 : MoveTable := (.node moves2Part2694 moves2Part2697)
/-- Generated certificate helper. -/
noncomputable def moves2Part2699 : MoveTable := (.node moves2Part2691 moves2Part2698)
/-- Generated certificate helper. -/
noncomputable def moves2Part2700 : MoveTable := (.leaf (⟨10, 8, (15, 0, 0), ((-9, 12, 8), (12, 1,
    12), (8, 12, -9)), 0xc6, 0xb82a, 0,
    0x9b126bb5ca2c6565c2a4151e801c23⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2701 : MoveTable := (.leaf (⟨3, 11, (2, 0, 0), ((9, -12, 8), (-8, -12,
    -9),
    (12, 1, -12)), 0x63, 0x8953, 0, 0x29c6472430b01538c8d56228f58aed⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2702 : MoveTable := (.node moves2Part2700 moves2Part2701)
/-- Generated certificate helper. -/
noncomputable def moves2Part2703 : MoveTable := (.leaf (⟨9, 11,
    (2, 0, 0), ((9, -8, -12), (-8, 9, -12), (12, 12, 1)), 0xb4, 0x851d, 0,
    0x224f02846e04eca956267890d65e8b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2704 : MoveTable := (.leaf (⟨4, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12),
    (12, 12, -1)), 0x4b, 0x1942c, 0, 0x2b9266a15305c643be2292e90b06ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2705 : MoveTable := (.node moves2Part2703 moves2Part2704)
/-- Generated certificate helper. -/
noncomputable def moves2Part2706 : MoveTable := (.node moves2Part2702 moves2Part2705)
/-- Generated certificate helper. -/
noncomputable def moves2Part2707 : MoveTable := (.leaf (⟨5, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2, 0x10b0b, 0,
    0xb9e9a3550b4455b8d125826429987⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2708 : MoveTable := (.leaf (⟨1, 15, (15, 0, 0), ((-9, -8, -12), (-12,
    12, 1),
    (-8, -9, 12)), 0x78, 0x2a63, 0, 0x61ca69916044ae3156d15428d7a42e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2709 : MoveTable := (.node moves2Part2707 moves2Part2708)
/-- Generated certificate helper. -/
noncomputable def moves2Part2710 : MoveTable := (.leaf (⟨7, 11,
    (2, 0, 0), ((9, 12, -8), (-8, 12, 9), (12, -1, 12)), 0xc9, 0x86ac, 0,
    0x8052e20ce59a816a9a516dc4b7d10c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2711 : MoveTable := (.leaf (⟨4, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12, 9),
    (-12, 1, 12)), 0x36, 0x1754, 0, 0x431f412db7946a605a6a394834ba01⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2712 : MoveTable := (.node moves2Part2710 moves2Part2711)
/-- Generated certificate helper. -/
noncomputable def moves2Part2713 : MoveTable := (.node moves2Part2709 moves2Part2712)
/-- Generated certificate helper. -/
noncomputable def moves2Part2714 : MoveTable := (.node moves2Part2706 moves2Part2713)
/-- Generated certificate helper. -/
noncomputable def moves2Part2715 : MoveTable := (.node moves2Part2699 moves2Part2714)
/-- Generated certificate helper. -/
noncomputable def moves2Part2716 : MoveTable := (.leaf (⟨11, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x54a2b45aa9284c2a5e13035e41b1c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2717 : MoveTable := (.leaf (⟨10, 17, (0, 8, 0), ((17, 0, 0), (0, 15,
    -8), (0,
    -8, -15)), 0x27, 0x254c1, 0, 0x4d6c85c64a118259c2f43b98323da0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2718 : MoveTable := (.node moves2Part2716 moves2Part2717)
/-- Generated certificate helper. -/
noncomputable def moves2Part2719 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2720 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2721 : MoveTable := (.node moves2Part2719 moves2Part2720)
/-- Generated certificate helper. -/
noncomputable def moves2Part2722 : MoveTable := (.node moves2Part2718 moves2Part2721)
/-- Generated certificate helper. -/
noncomputable def moves2Part2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2725 : MoveTable := (.node moves2Part2723 moves2Part2724)
/-- Generated certificate helper. -/
noncomputable def moves2Part2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2728 : MoveTable := (.node moves2Part2726 moves2Part2727)
/-- Generated certificate helper. -/
noncomputable def moves2Part2729 : MoveTable := (.node moves2Part2725 moves2Part2728)
/-- Generated certificate helper. -/
noncomputable def moves2Part2730 : MoveTable := (.node moves2Part2722 moves2Part2729)
/-- Generated certificate helper. -/
noncomputable def moves2Part2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2732 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2733 : MoveTable := (.node moves2Part2731 moves2Part2732)
/-- Generated certificate helper. -/
noncomputable def moves2Part2734 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2736 : MoveTable := (.node moves2Part2734 moves2Part2735)
/-- Generated certificate helper. -/
noncomputable def moves2Part2737 : MoveTable := (.node moves2Part2733 moves2Part2736)
/-- Generated certificate helper. -/
noncomputable def moves2Part2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2740 : MoveTable := (.node moves2Part2738 moves2Part2739)
/-- Generated certificate helper. -/
noncomputable def moves2Part2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2743 : MoveTable := (.node moves2Part2741 moves2Part2742)
/-- Generated certificate helper. -/
noncomputable def moves2Part2744 : MoveTable := (.node moves2Part2740 moves2Part2743)
/-- Generated certificate helper. -/
noncomputable def moves2Part2745 : MoveTable := (.node moves2Part2737 moves2Part2744)
/-- Generated certificate helper. -/
noncomputable def moves2Part2746 : MoveTable := (.node moves2Part2730 moves2Part2745)
/-- Generated certificate helper. -/
noncomputable def moves2Part2747 : MoveTable := (.node moves2Part2715 moves2Part2746)
/-- Generated certificate helper. -/
noncomputable def moves2Part2748 : MoveTable := (.leaf (⟨8, 23, (15, 0, 0), ((-3, 22, 6), (14, -3,
    18), (18, 6, -13)),
    0x4b, 0x1d062, 0x12553e082182b19c4d8818e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2749 : MoveTable := (.leaf (⟨0, 18, (15, 0, 0), ((-3, 14, -18),
    (-6, -18, -13), (-22, 3, 6)), 0x78, 0x1d811, 0x10113067535d07993122ca0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2750 : MoveTable := (.node moves2Part2748 moves2Part2749)
/-- Generated certificate helper. -/
noncomputable def moves2Part2751 : MoveTable := (.leaf (⟨7, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741,
    0x1403bd311ac482c1ac3102e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2752 : MoveTable := (.leaf (⟨6, 1, (8, 0, 0), ((3, -6, 22), (-14, -18,
    -3), (18,
    -13, -6)), 0xc9, 0x1c445, 0x1042c44b538e908d8603e0d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2753 : MoveTable := (.node moves2Part2751 moves2Part2752)
/-- Generated certificate helper. -/
noncomputable def moves2Part2754 : MoveTable := (.node moves2Part2750 moves2Part2753)
/-- Generated certificate helper. -/
noncomputable def moves2Part2755 : MoveTable := (.leaf (⟨11, 1, (8,
    0, 0), ((3, 6, -22), (-14, 18, 3), (18, 13, 6)), 0x63, 0x1ca0a, 0x10449dca58a25330616c1e0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2756 : MoveTable := (.leaf (⟨0, 4, (15, 0, 0), ((-3, -18, -14), (-6,
    -13, 18), (22, -6, 3)), 0xc6, 0x1c0a9,
    0x12258de18b58643a07500a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2757 : MoveTable := (.node moves2Part2755 moves2Part2756)
/-- Generated certificate helper. -/
noncomputable def moves2Part2758 : MoveTable := (.leaf (⟨7, 22, (15, 0, 0), ((-3, -14, 18), (22,
    3,
    6), (-6, 18, 13)), 0xb4, 0x1560c, 0x1838352e289e08a8eb09106, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2759 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0),
    ((3, 22, 6), (-18, 6, -13), (-14, -3, 18)), 0xd2, 0x14741, 0x186700a4545a878ce25a430, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2760 : MoveTable := (.node moves2Part2758 moves2Part2759)
/-- Generated certificate helper. -/
noncomputable def moves2Part2761 : MoveTable := (.node moves2Part2757 moves2Part2760)
/-- Generated certificate helper. -/
noncomputable def moves2Part2762 : MoveTable := (.node moves2Part2754 moves2Part2761)
/-- Generated certificate helper. -/
noncomputable def moves2Part2763 : MoveTable := (.leaf (⟨3, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)),
    0x72, 0x2046b, 0x2b0446461dc6409492bdb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2764 : MoveTable := (.leaf (⟨0, 15, (7, 0, 0), ((-13, 6, -18), (6,
    22, 3), (18, -3, -14)), 0x1b, 0x202d5, 0x2b60dc0344e4521227c0ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2765 : MoveTable := (.node moves2Part2763 moves2Part2764)
/-- Generated certificate helper. -/
noncomputable def moves2Part2766 : MoveTable := (.leaf (⟨4, 8,
    (7, 0, 0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0xe21e050ac491b14879a2d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2767 : MoveTable := (.leaf (⟨2, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558,
    0x683b4af30a215380c82564, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2768 : MoveTable := (.node moves2Part2766 moves2Part2767)
/-- Generated certificate helper. -/
noncomputable def moves2Part2769 : MoveTable := (.node moves2Part2765 moves2Part2768)
/-- Generated certificate helper. -/
noncomputable def moves2Part2770 : MoveTable := (.leaf (⟨4, 12, (16, 0, 0), ((13, 6, 18), (6,
    -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x18221cb148d60705af540c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2771 : MoveTable := (.leaf (⟨11, 11, (16,
    0, 0), ((13, 18, -6), (18, -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0x123619c409c507ada08a905,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2772 : MoveTable := (.node moves2Part2770 moves2Part2771)
/-- Generated certificate helper. -/
noncomputable def moves2Part2773 : MoveTable := (.leaf (⟨9, 11, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (6, -3, -22)), 0x1b,
    0x15119, 0x123808e1238cc0356f2a151, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2774 : MoveTable := (.leaf (⟨8, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0x1c01242b814875206c69a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2775 : MoveTable := (.node moves2Part2773 moves2Part2774)
/-- Generated certificate helper. -/
noncomputable def moves2Part2776 : MoveTable := (.node moves2Part2772 moves2Part2775)
/-- Generated certificate helper. -/
noncomputable def moves2Part2777 : MoveTable := (.node moves2Part2769 moves2Part2776)
/-- Generated certificate helper. -/
noncomputable def moves2Part2778 : MoveTable := (.node moves2Part2762 moves2Part2777)
/-- Generated certificate helper. -/
noncomputable def moves2Part2779 : MoveTable := (.leaf (⟨3, 22, (8, 0, 0), ((3, 14, 18), (-22, -3,
    6), (6, -18, 13)), 0xe1, 0x2a644,
    0x6c6c1c91140f545670a086, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2780 : MoveTable := (.leaf (⟨9, 23, (15, 0, 0), ((-3, -22, 6), (14, 3,
    18), (18,
    -6, -13)), 0xb4, 0x2b460, 0xa90ac868214f1346770191, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2781 : MoveTable := (.node moves2Part2779 moves2Part2780)
/-- Generated certificate helper. -/
noncomputable def moves2Part2782 : MoveTable := (.leaf (⟨10, 20, (8, 0, 0),
    ((3, 6, 22), (-18, -13, 6), (14, -18, 3)), 0x93, 0x298d0, 0xed22dec024b07186142a22, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2783 : MoveTable := (.leaf (⟨7, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151,
    0x491ac2f6c4cc720f051404, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2784 : MoveTable := (.node moves2Part2782 moves2Part2783)
/-- Generated certificate helper. -/
noncomputable def moves2Part2785 : MoveTable := (.node moves2Part2781 moves2Part2784)
/-- Generated certificate helper. -/
noncomputable def moves2Part2786 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((3, -18, 14), (6,
    -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x2869e0c709438992f2808b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2787 : MoveTable := (.leaf (⟨7, 6, (8, 0,
    0), ((3, -6, -22), (14, 18, -3), (-18, 13, -6)), 0xc9, 0x202d5, 0xef899814b5c4008ab1c10a,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2788 : MoveTable := (.node moves2Part2786 moves2Part2787)
/-- Generated certificate helper. -/
noncomputable def moves2Part2789 : MoveTable := (.leaf (⟨3, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87,
    0x2a318, 0x8a5b99039903289208bc2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2790 : MoveTable := (.leaf (⟨9, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0x4f58480536092a22e39983, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2791 : MoveTable := (.node moves2Part2789 moves2Part2790)
/-- Generated certificate helper. -/
noncomputable def moves2Part2792 : MoveTable := (.node moves2Part2788 moves2Part2791)
/-- Generated certificate helper. -/
noncomputable def moves2Part2793 : MoveTable := (.node moves2Part2785 moves2Part2792)
/-- Generated certificate helper. -/
noncomputable def moves2Part2794 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2795 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2796 : MoveTable := (.node moves2Part2794 moves2Part2795)
/-- Generated certificate helper. -/
noncomputable def moves2Part2797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2799 : MoveTable := (.node moves2Part2797 moves2Part2798)
/-- Generated certificate helper. -/
noncomputable def moves2Part2800 : MoveTable := (.node moves2Part2796 moves2Part2799)
/-- Generated certificate helper. -/
noncomputable def moves2Part2801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2803 : MoveTable := (.node moves2Part2801 moves2Part2802)
/-- Generated certificate helper. -/
noncomputable def moves2Part2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2806 : MoveTable := (.node moves2Part2804 moves2Part2805)
/-- Generated certificate helper. -/
noncomputable def moves2Part2807 : MoveTable := (.node moves2Part2803 moves2Part2806)
/-- Generated certificate helper. -/
noncomputable def moves2Part2808 : MoveTable := (.node moves2Part2800 moves2Part2807)
/-- Generated certificate helper. -/
noncomputable def moves2Part2809 : MoveTable := (.node moves2Part2793 moves2Part2808)
/-- Generated certificate helper. -/
noncomputable def moves2Part2810 : MoveTable := (.node moves2Part2778 moves2Part2809)
/-- Generated certificate helper. -/
noncomputable def moves2Part2811 : MoveTable := (.node moves2Part2747 moves2Part2810)
/-- Generated certificate helper. -/
noncomputable def moves2Part2812 : MoveTable := (.node moves2Part2684 moves2Part2811)
/-- Generated certificate helper. -/
noncomputable def moves2Part2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2,
    1, -2)), 0, 0x86ac, 0x12c1287043a2b204076bcc5, 0x1a60c94c555209433ece0ac0dbc4e5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2814 : MoveTable := (.leaf (⟨4,
    2, (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2815 : MoveTable := (.node moves2Part2813 moves2Part2814)
/-- Generated certificate helper. -/
noncomputable def moves2Part2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1, 2, 2), (-2, 2, -1),
    (-2, -1, 2)), 0, 0x8953,
    0x12c5c5c880d4238024299ed, 0xa8a7264123a110a759e629e3768161⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2818 : MoveTable := (.node moves2Part2816 moves2Part2817)
/-- Generated certificate helper. -/
noncomputable def moves2Part2819 : MoveTable := (.node moves2Part2815 moves2Part2818)
/-- Generated certificate helper. -/
noncomputable def moves2Part2820 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2822 : MoveTable := (.node moves2Part2820 moves2Part2821)
/-- Generated certificate helper. -/
noncomputable def moves2Part2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2825 : MoveTable := (.node moves2Part2823 moves2Part2824)
/-- Generated certificate helper. -/
noncomputable def moves2Part2826 : MoveTable := (.node moves2Part2822 moves2Part2825)
/-- Generated certificate helper. -/
noncomputable def moves2Part2827 : MoveTable := (.node moves2Part2819 moves2Part2826)
/-- Generated certificate helper. -/
noncomputable def moves2Part2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2830 : MoveTable := (.node moves2Part2828 moves2Part2829)
/-- Generated certificate helper. -/
noncomputable def moves2Part2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2832 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2833 : MoveTable := (.node moves2Part2831 moves2Part2832)
/-- Generated certificate helper. -/
noncomputable def moves2Part2834 : MoveTable := (.node moves2Part2830 moves2Part2833)
/-- Generated certificate helper. -/
noncomputable def moves2Part2835 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2837 : MoveTable := (.node moves2Part2835 moves2Part2836)
/-- Generated certificate helper. -/
noncomputable def moves2Part2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2840 : MoveTable := (.node moves2Part2838 moves2Part2839)
/-- Generated certificate helper. -/
noncomputable def moves2Part2841 : MoveTable := (.node moves2Part2837 moves2Part2840)
/-- Generated certificate helper. -/
noncomputable def moves2Part2842 : MoveTable := (.node moves2Part2834 moves2Part2841)
/-- Generated certificate helper. -/
noncomputable def moves2Part2843 : MoveTable := (.node moves2Part2827 moves2Part2842)
/-- Generated certificate helper. -/
noncomputable def moves2Part2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2846 : MoveTable := (.node moves2Part2844 moves2Part2845)
/-- Generated certificate helper. -/
noncomputable def moves2Part2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2848 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2849 : MoveTable := (.node moves2Part2847 moves2Part2848)
/-- Generated certificate helper. -/
noncomputable def moves2Part2850 : MoveTable := (.node moves2Part2846 moves2Part2849)
/-- Generated certificate helper. -/
noncomputable def moves2Part2851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2852 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2853 : MoveTable := (.node moves2Part2851 moves2Part2852)
/-- Generated certificate helper. -/
noncomputable def moves2Part2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2856 : MoveTable := (.node moves2Part2854 moves2Part2855)
/-- Generated certificate helper. -/
noncomputable def moves2Part2857 : MoveTable := (.node moves2Part2853 moves2Part2856)
/-- Generated certificate helper. -/
noncomputable def moves2Part2858 : MoveTable := (.node moves2Part2850 moves2Part2857)
/-- Generated certificate helper. -/
noncomputable def moves2Part2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2861 : MoveTable := (.node moves2Part2859 moves2Part2860)
/-- Generated certificate helper. -/
noncomputable def moves2Part2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2864 : MoveTable := (.node moves2Part2862 moves2Part2863)
/-- Generated certificate helper. -/
noncomputable def moves2Part2865 : MoveTable := (.node moves2Part2861 moves2Part2864)
/-- Generated certificate helper. -/
noncomputable def moves2Part2866 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2867 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2868 : MoveTable := (.node moves2Part2866 moves2Part2867)
/-- Generated certificate helper. -/
noncomputable def moves2Part2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2871 : MoveTable := (.node moves2Part2869 moves2Part2870)
/-- Generated certificate helper. -/
noncomputable def moves2Part2872 : MoveTable := (.node moves2Part2868 moves2Part2871)
/-- Generated certificate helper. -/
noncomputable def moves2Part2873 : MoveTable := (.node moves2Part2865 moves2Part2872)
/-- Generated certificate helper. -/
noncomputable def moves2Part2874 : MoveTable := (.node moves2Part2858 moves2Part2873)
/-- Generated certificate helper. -/
noncomputable def moves2Part2875 : MoveTable := (.node moves2Part2843 moves2Part2874)
/-- Generated certificate helper. -/
noncomputable def moves2Part2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0),
    ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5,
    0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2878 : MoveTable := (.node moves2Part2876 moves2Part2877)
/-- Generated certificate helper. -/
noncomputable def moves2Part2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0, 0xe62bd615088e8362c40069,
    0x8c8c0651eb45ea50ba6321ed0129a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4,
    -3, 0)), 0x78, 0, 0xa7720c46ac038c1e90a982, 0x715b24dae48a8338080f3558740d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2881 : MoveTable := (.node moves2Part2879 moves2Part2880)
/-- Generated certificate helper. -/
noncomputable def moves2Part2882 : MoveTable := (.node moves2Part2878 moves2Part2881)
/-- Generated certificate helper. -/
noncomputable def moves2Part2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0,
    0x21109cc30148273549621eb, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5,
    0, 0), (0, 4, 3), (0, -3, 4)), 0x1b, 0, 0x2303002438865729a94316f,
    0x443214c7b4ab16bd8e552e85c269⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2885 : MoveTable := (.node moves2Part2883 moves2Part2884)
/-- Generated certificate helper. -/
noncomputable def moves2Part2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2888 : MoveTable := (.node moves2Part2886 moves2Part2887)
/-- Generated certificate helper. -/
noncomputable def moves2Part2889 : MoveTable := (.node moves2Part2885 moves2Part2888)
/-- Generated certificate helper. -/
noncomputable def moves2Part2890 : MoveTable := (.node moves2Part2882 moves2Part2889)
/-- Generated certificate helper. -/
noncomputable def moves2Part2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2893 : MoveTable := (.node moves2Part2891 moves2Part2892)
/-- Generated certificate helper. -/
noncomputable def moves2Part2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2895 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2896 : MoveTable := (.node moves2Part2894 moves2Part2895)
/-- Generated certificate helper. -/
noncomputable def moves2Part2897 : MoveTable := (.node moves2Part2893 moves2Part2896)
/-- Generated certificate helper. -/
noncomputable def moves2Part2898 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2900 : MoveTable := (.node moves2Part2898 moves2Part2899)
/-- Generated certificate helper. -/
noncomputable def moves2Part2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2903 : MoveTable := (.node moves2Part2901 moves2Part2902)
/-- Generated certificate helper. -/
noncomputable def moves2Part2904 : MoveTable := (.node moves2Part2900 moves2Part2903)
/-- Generated certificate helper. -/
noncomputable def moves2Part2905 : MoveTable := (.node moves2Part2897 moves2Part2904)
/-- Generated certificate helper. -/
noncomputable def moves2Part2906 : MoveTable := (.node moves2Part2890 moves2Part2905)
/-- Generated certificate helper. -/
noncomputable def moves2Part2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2909 : MoveTable := (.node moves2Part2907 moves2Part2908)
/-- Generated certificate helper. -/
noncomputable def moves2Part2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2911 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2912 : MoveTable := (.node moves2Part2910 moves2Part2911)
/-- Generated certificate helper. -/
noncomputable def moves2Part2913 : MoveTable := (.node moves2Part2909 moves2Part2912)
/-- Generated certificate helper. -/
noncomputable def moves2Part2914 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2916 : MoveTable := (.node moves2Part2914 moves2Part2915)
/-- Generated certificate helper. -/
noncomputable def moves2Part2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2919 : MoveTable := (.node moves2Part2917 moves2Part2918)
/-- Generated certificate helper. -/
noncomputable def moves2Part2920 : MoveTable := (.node moves2Part2916 moves2Part2919)
/-- Generated certificate helper. -/
noncomputable def moves2Part2921 : MoveTable := (.node moves2Part2913 moves2Part2920)
/-- Generated certificate helper. -/
noncomputable def moves2Part2922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2924 : MoveTable := (.node moves2Part2922 moves2Part2923)
/-- Generated certificate helper. -/
noncomputable def moves2Part2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2926 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2927 : MoveTable := (.node moves2Part2925 moves2Part2926)
/-- Generated certificate helper. -/
noncomputable def moves2Part2928 : MoveTable := (.node moves2Part2924 moves2Part2927)
/-- Generated certificate helper. -/
noncomputable def moves2Part2929 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2931 : MoveTable := (.node moves2Part2929 moves2Part2930)
/-- Generated certificate helper. -/
noncomputable def moves2Part2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2934 : MoveTable := (.node moves2Part2932 moves2Part2933)
/-- Generated certificate helper. -/
noncomputable def moves2Part2935 : MoveTable := (.node moves2Part2931 moves2Part2934)
/-- Generated certificate helper. -/
noncomputable def moves2Part2936 : MoveTable := (.node moves2Part2928 moves2Part2935)
/-- Generated certificate helper. -/
noncomputable def moves2Part2937 : MoveTable := (.node moves2Part2921 moves2Part2936)
/-- Generated certificate helper. -/
noncomputable def moves2Part2938 : MoveTable := (.node moves2Part2906 moves2Part2937)
/-- Generated certificate helper. -/
noncomputable def moves2Part2939 : MoveTable := (.node moves2Part2875 moves2Part2938)
/-- Generated certificate helper. -/
noncomputable def moves2Part2940 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 8,
    0), (8, -15, 0), (0, 0, 17)), 0xb4, 0xa12b, 0, 0x256cc9850b49cd4809f1734b702a43⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2941 : MoveTable := (.leaf (⟨0,
    0, (8, 0, 0), ((15, 0, 8), (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0,
    0x55c6d93805889f0a1cc90b17541276⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2942 : MoveTable := (.node moves2Part2940 moves2Part2941)
/-- Generated certificate helper. -/
noncomputable def moves2Part2943 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15, 0, -8), (0, 17,
    0), (8, 0, 15)), 0x93, 0x3a8c, 0, 0x91f66026ba34d241477ac0ea8a5c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2944 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0),
    ((15, -8, 0), (0, 0, 17), (8, 15, 0)), 0x87, 0x18561, 0, 0x4a85075627b9468934d4059649858f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2945 : MoveTable := (.node moves2Part2943 moves2Part2944)
/-- Generated certificate helper. -/
noncomputable def moves2Part2946 : MoveTable := (.node moves2Part2942 moves2Part2945)
/-- Generated certificate helper. -/
noncomputable def moves2Part2947 : MoveTable := (.leaf (⟨1, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b,
    0x13948, 0, 0x5118f9a611a08f505e466a0762b82b⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2948 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, -12, 12),
    (12, 8, 9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x83a8b91d0d1de26b10b30804c4a9f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2949 : MoveTable := (.node moves2Part2947 moves2Part2948)
/-- Generated certificate helper. -/
noncomputable def moves2Part2950 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, 12, -12), (12, 9,
    8), (-12, 8, 9)), 0xd8, 0x1035c, 0,
    0x532a078522990b635e233adae44254⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2951 : MoveTable := (.leaf (⟨5, 7, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9),
    (12, 9, -8)), 0x1b, 0x86ac, 0, 0xb5d5463c69900b30d607419a28916e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2952 : MoveTable := (.node moves2Part2950 moves2Part2951)
/-- Generated certificate helper. -/
noncomputable def moves2Part2953 : MoveTable := (.node moves2Part2949 moves2Part2952)
/-- Generated certificate helper. -/
noncomputable def moves2Part2954 : MoveTable := (.node moves2Part2946 moves2Part2953)
/-- Generated certificate helper. -/
noncomputable def moves2Part2955 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x125973216fa0067704959954d8da12⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2956 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12),
    (-8, -12, -9)), 0xc6, 0x2959, 0, 0x310e062cb390d17ac4566a60e5068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2957 : MoveTable := (.node moves2Part2955 moves2Part2956)
/-- Generated certificate helper. -/
noncomputable def moves2Part2958 : MoveTable := (.leaf (⟨6, 14,
    (2, 0, 0), ((9, -8, -12), (12, 12, 1), (-8, 9, -12)), 0x78, 0x1754, 0,
    0xb364584e2aa848e3807445de9588cc⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2959 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1),
    (-8, 9, 12)), 0x78, 0xb0a5, 0, 0xba5d3531a6916d1aac9003c221d0e8⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2960 : MoveTable := (.node moves2Part2958 moves2Part2959)
/-- Generated certificate helper. -/
noncomputable def moves2Part2961 : MoveTable := (.node moves2Part2957 moves2Part2960)
/-- Generated certificate helper. -/
noncomputable def moves2Part2962 : MoveTable := (.leaf (⟨0,
    15, (15, 0, 0), ((-9, -8, 12), (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0,
    0xb9e9a3550b4455b8d125826429987⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2963 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9, 8, 12), (-12, 12,
    1), (-8,
    -9, 12)), 0x87, 0x19aa0, 0, 0x78041a0d075d6042ca364de6e628cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2964 : MoveTable := (.node moves2Part2962 moves2Part2963)
/-- Generated certificate helper. -/
noncomputable def moves2Part2965 : MoveTable := (.leaf (⟨9, 8, (2, 0,
    0), ((9, 12, -8), (-12, 1, -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0xa090f3806182c95896d264cc96dd4e⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2966 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9, 12, 8), (-12, 1,
    12), (-8,
    12, -9)), 0x93, 0xb544, 0, 0x539b732593b4a252560b184e043e82⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2967 : MoveTable := (.node moves2Part2965 moves2Part2966)
/-- Generated certificate helper. -/
noncomputable def moves2Part2968 : MoveTable := (.node moves2Part2964 moves2Part2967)
/-- Generated certificate helper. -/
noncomputable def moves2Part2969 : MoveTable := (.node moves2Part2961 moves2Part2968)
/-- Generated certificate helper. -/
noncomputable def moves2Part2970 : MoveTable := (.node moves2Part2954 moves2Part2969)
/-- Generated certificate helper. -/
noncomputable def moves2Part2971 : MoveTable := (.leaf (⟨10, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x54a2b45aa9284c2a5e13035e41b1c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2972 : MoveTable := (.leaf (⟨10, 16, (0, 9, 0), ((17, 0, 0), (0, -15,
    8), (0,
    -8, -15)), 0x8d, 0x2c419, 0, 0x610ed7006f9de14104c5b2d32aa911⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2973 : MoveTable := (.node moves2Part2971 moves2Part2972)
/-- Generated certificate helper. -/
noncomputable def moves2Part2974 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2975 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2976 : MoveTable := (.node moves2Part2974 moves2Part2975)
/-- Generated certificate helper. -/
noncomputable def moves2Part2977 : MoveTable := (.node moves2Part2973 moves2Part2976)
/-- Generated certificate helper. -/
noncomputable def moves2Part2978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2980 : MoveTable := (.node moves2Part2978 moves2Part2979)
/-- Generated certificate helper. -/
noncomputable def moves2Part2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2983 : MoveTable := (.node moves2Part2981 moves2Part2982)
/-- Generated certificate helper. -/
noncomputable def moves2Part2984 : MoveTable := (.node moves2Part2980 moves2Part2983)
/-- Generated certificate helper. -/
noncomputable def moves2Part2985 : MoveTable := (.node moves2Part2977 moves2Part2984)
/-- Generated certificate helper. -/
noncomputable def moves2Part2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2987 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2988 : MoveTable := (.node moves2Part2986 moves2Part2987)
/-- Generated certificate helper. -/
noncomputable def moves2Part2989 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2991 : MoveTable := (.node moves2Part2989 moves2Part2990)
/-- Generated certificate helper. -/
noncomputable def moves2Part2992 : MoveTable := (.node moves2Part2988 moves2Part2991)
/-- Generated certificate helper. -/
noncomputable def moves2Part2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2995 : MoveTable := (.node moves2Part2993 moves2Part2994)
/-- Generated certificate helper. -/
noncomputable def moves2Part2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part2998 : MoveTable := (.node moves2Part2996 moves2Part2997)
/-- Generated certificate helper. -/
noncomputable def moves2Part2999 : MoveTable := (.node moves2Part2995 moves2Part2998)
/-- Generated certificate helper. -/
noncomputable def moves2Part3000 : MoveTable := (.node moves2Part2992 moves2Part2999)
/-- Generated certificate helper. -/
noncomputable def moves2Part3001 : MoveTable := (.node moves2Part2985 moves2Part3000)
/-- Generated certificate helper. -/
noncomputable def moves2Part3002 : MoveTable := (.node moves2Part2970 moves2Part3001)
/-- Generated certificate helper. -/
noncomputable def moves2Part3003 : MoveTable := (.leaf (⟨7, 2, (15, 0, 0), ((-3, 22, 6), (18, 6,
    -13), (14, -3, 18)),
    0x87, 0x1422b, 0x1864362a2140e11c6f8052b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3004 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, -14, 18), (6,
    18, 13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0x1220b4665b1f171d102a880, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3005 : MoveTable := (.node moves2Part3003 moves2Part3004)
/-- Generated certificate helper. -/
noncomputable def moves2Part3006 : MoveTable := (.leaf (⟨9, 3,
    (15, 0, 0), ((-3, 18, 14), (6, -13, 18), (-22, -6, 3)), 0x6c, 0x454b,
    0x1c12ad511200c2412f3986d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3007 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, 6, -22), (18,
    -13, -6), (14,
    18, 3)), 0x6c, 0x140cd, 0x18624408734aa189e70ae09, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3008 : MoveTable := (.node moves2Part3006 moves2Part3007)
/-- Generated certificate helper. -/
noncomputable def moves2Part3009 : MoveTable := (.node moves2Part3005 moves2Part3008)
/-- Generated certificate helper. -/
noncomputable def moves2Part3010 : MoveTable := (.leaf (⟨1, 6, (15, 0,
    0), ((-3, -6, 22), (-14, 18, 3), (18, 13, 6)), 0x9c, 0x4ad1, 0x1e77112d606262ac0254103, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3011 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 18, 14), (22, -6,
    3), (6, 13, -18)), 0x63, 0x1422b,
    0x140409638a5e76360570486, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3012 : MoveTable := (.node moves2Part3010 moves2Part3011)
/-- Generated certificate helper. -/
noncomputable def moves2Part3013 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (22, 3, 6)), 0x2d, 0x1d284, 0x101839aa38d828a4cf01564, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3014 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0),
    ((-3, -22, -6), (18, -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0x186700a4545a878ce25a430, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3015 : MoveTable := (.node moves2Part3013 moves2Part3014)
/-- Generated certificate helper. -/
noncomputable def moves2Part3016 : MoveTable := (.node moves2Part3012 moves2Part3015)
/-- Generated certificate helper. -/
noncomputable def moves2Part3017 : MoveTable := (.node moves2Part3009 moves2Part3016)
/-- Generated certificate helper. -/
noncomputable def moves2Part3018 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -18, -6), (-6, 3,
    -22), (18, 14, -3)),
    0x27, 0x282a3, 0x4a04065699e74856823991, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3019 : MoveTable := (.leaf (⟨5, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0x2b60dc0344e4521227c0ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3020 : MoveTable := (.node moves2Part3018 moves2Part3019)
/-- Generated certificate helper. -/
noncomputable def moves2Part3021 : MoveTable := (.leaf (⟨9, 12,
    (7, 0, 0), ((-13, -6, 18), (-6, 22, 3), (-18, -3, -14)), 0x1b, 0x23a42,
    0x4c392251a40b0b9ed51a08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3022 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6,
    -3, 22)), 0xe4, 0x21558, 0x683b4af30a215380c82564, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3023 : MoveTable := (.node moves2Part3021 moves2Part3022)
/-- Generated certificate helper. -/
noncomputable def moves2Part3024 : MoveTable := (.node moves2Part3020 moves2Part3023)
/-- Generated certificate helper. -/
noncomputable def moves2Part3025 : MoveTable := (.leaf (⟨10, 13, (16,
    0, 0), ((13, 6, 18), (18, 3, -14), (-6, 22, -3)), 0xd8, 0xca83, 0x103298f1685e2501cc4c08b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3026 : MoveTable := (.leaf (⟨5, 8, (16, 0, 0), ((13, 18, -6), (-18,
    14, 3), (-6, -3, -22)), 0x1b, 0xd423,
    0x1c05952711030431438b5e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3027 : MoveTable := (.node moves2Part3025 moves2Part3026)
/-- Generated certificate helper. -/
noncomputable def moves2Part3028 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0x18288ce022ca90bdcd32910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3029 : MoveTable := (.leaf (⟨9, 9, (16, 0,
    0), ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x1421b40f81ca64ac287122c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3030 : MoveTable := (.node moves2Part3028 moves2Part3029)
/-- Generated certificate helper. -/
noncomputable def moves2Part3031 : MoveTable := (.node moves2Part3027 moves2Part3030)
/-- Generated certificate helper. -/
noncomputable def moves2Part3032 : MoveTable := (.node moves2Part3024 moves2Part3031)
/-- Generated certificate helper. -/
noncomputable def moves2Part3033 : MoveTable := (.node moves2Part3017 moves2Part3032)
/-- Generated certificate helper. -/
noncomputable def moves2Part3034 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6,
    -18, 13)), 0x4b, 0x2205d, 0xa5c50f11c69641a50b8c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3035 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, -22,
    6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0xcc038858a90d1bc4758530, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3036 : MoveTable := (.node moves2Part3034 moves2Part3035)
/-- Generated certificate helper. -/
noncomputable def moves2Part3037 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -6, -22), (18,
    13, -6), (14, -18, 3)), 0xc6, 0x22ac8,
    0xcc2a9cd0209179c624ae01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3038 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6,
    3)), 0x39, 0x23151, 0x491ac2f6c4cc720f051404, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3039 : MoveTable := (.node moves2Part3037 moves2Part3038)
/-- Generated certificate helper. -/
noncomputable def moves2Part3040 : MoveTable := (.node moves2Part3036 moves2Part3039)
/-- Generated certificate helper. -/
noncomputable def moves2Part3041 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0),
    ((3, -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x2869e0c709438992f2808b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3042 : MoveTable := (.leaf (⟨7, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14, 18, -3)), 0x93, 0x2205d,
    0xcc891006b94510cef0c169, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3043 : MoveTable := (.node moves2Part3041 moves2Part3042)
/-- Generated certificate helper. -/
noncomputable def moves2Part3044 : MoveTable := (.leaf (⟨1, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13),
    (-14, 3, 18)), 0x78, 0x29503, 0xed62570215e0305c38a04a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3045 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3,
    14, 18), (6, 18, -13), (-22, 3, -6)), 0x78, 0x20a99, 0x2e508a05b2282260f31da3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3046 : MoveTable := (.node moves2Part3044 moves2Part3045)
/-- Generated certificate helper. -/
noncomputable def moves2Part3047 : MoveTable := (.node moves2Part3043 moves2Part3046)
/-- Generated certificate helper. -/
noncomputable def moves2Part3048 : MoveTable := (.node moves2Part3040 moves2Part3047)
/-- Generated certificate helper. -/
noncomputable def moves2Part3049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3051 : MoveTable := (.node moves2Part3049 moves2Part3050)
/-- Generated certificate helper. -/
noncomputable def moves2Part3052 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3053 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3054 : MoveTable := (.node moves2Part3052 moves2Part3053)
/-- Generated certificate helper. -/
noncomputable def moves2Part3055 : MoveTable := (.node moves2Part3051 moves2Part3054)
/-- Generated certificate helper. -/
noncomputable def moves2Part3056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3058 : MoveTable := (.node moves2Part3056 moves2Part3057)
/-- Generated certificate helper. -/
noncomputable def moves2Part3059 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3061 : MoveTable := (.node moves2Part3059 moves2Part3060)
/-- Generated certificate helper. -/
noncomputable def moves2Part3062 : MoveTable := (.node moves2Part3058 moves2Part3061)
/-- Generated certificate helper. -/
noncomputable def moves2Part3063 : MoveTable := (.node moves2Part3055 moves2Part3062)
/-- Generated certificate helper. -/
noncomputable def moves2Part3064 : MoveTable := (.node moves2Part3048 moves2Part3063)
/-- Generated certificate helper. -/
noncomputable def moves2Part3065 : MoveTable := (.node moves2Part3033 moves2Part3064)
/-- Generated certificate helper. -/
noncomputable def moves2Part3066 : MoveTable := (.node moves2Part3002 moves2Part3065)
/-- Generated certificate helper. -/
noncomputable def moves2Part3067 : MoveTable := (.node moves2Part2939 moves2Part3066)
/-- Generated certificate helper. -/
noncomputable def moves2Part3068 : MoveTable := (.node moves2Part2812 moves2Part3067)
/-- Generated certificate helper. -/
noncomputable def moves2Part3069 : MoveTable := (.node moves2Part2557 moves2Part3068)
/-- Generated certificate helper. -/
noncomputable def moves2Part3070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3072 : MoveTable := (.node moves2Part3070 moves2Part3071)
/-- Generated certificate helper. -/
noncomputable def moves2Part3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3075 : MoveTable := (.node moves2Part3073 moves2Part3074)
/-- Generated certificate helper. -/
noncomputable def moves2Part3076 : MoveTable := (.node moves2Part3072 moves2Part3075)
/-- Generated certificate helper. -/
noncomputable def moves2Part3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3079 : MoveTable := (.node moves2Part3077 moves2Part3078)
/-- Generated certificate helper. -/
noncomputable def moves2Part3080 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3082 : MoveTable := (.node moves2Part3080 moves2Part3081)
/-- Generated certificate helper. -/
noncomputable def moves2Part3083 : MoveTable := (.node moves2Part3079 moves2Part3082)
/-- Generated certificate helper. -/
noncomputable def moves2Part3084 : MoveTable := (.node moves2Part3076 moves2Part3083)
/-- Generated certificate helper. -/
noncomputable def moves2Part3085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3087 : MoveTable := (.node moves2Part3085 moves2Part3086)
/-- Generated certificate helper. -/
noncomputable def moves2Part3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3090 : MoveTable := (.node moves2Part3088 moves2Part3089)
/-- Generated certificate helper. -/
noncomputable def moves2Part3091 : MoveTable := (.node moves2Part3087 moves2Part3090)
/-- Generated certificate helper. -/
noncomputable def moves2Part3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3094 : MoveTable := (.node moves2Part3092 moves2Part3093)
/-- Generated certificate helper. -/
noncomputable def moves2Part3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3097 : MoveTable := (.node moves2Part3095 moves2Part3096)
/-- Generated certificate helper. -/
noncomputable def moves2Part3098 : MoveTable := (.node moves2Part3094 moves2Part3097)
/-- Generated certificate helper. -/
noncomputable def moves2Part3099 : MoveTable := (.node moves2Part3091 moves2Part3098)
/-- Generated certificate helper. -/
noncomputable def moves2Part3100 : MoveTable := (.node moves2Part3084 moves2Part3099)
/-- Generated certificate helper. -/
noncomputable def moves2Part3101 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3103 : MoveTable := (.node moves2Part3101 moves2Part3102)
/-- Generated certificate helper. -/
noncomputable def moves2Part3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3106 : MoveTable := (.node moves2Part3104 moves2Part3105)
/-- Generated certificate helper. -/
noncomputable def moves2Part3107 : MoveTable := (.node moves2Part3103 moves2Part3106)
/-- Generated certificate helper. -/
noncomputable def moves2Part3108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3110 : MoveTable := (.node moves2Part3108 moves2Part3109)
/-- Generated certificate helper. -/
noncomputable def moves2Part3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3112 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3113 : MoveTable := (.node moves2Part3111 moves2Part3112)
/-- Generated certificate helper. -/
noncomputable def moves2Part3114 : MoveTable := (.node moves2Part3110 moves2Part3113)
/-- Generated certificate helper. -/
noncomputable def moves2Part3115 : MoveTable := (.node moves2Part3107 moves2Part3114)
/-- Generated certificate helper. -/
noncomputable def moves2Part3116 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3118 : MoveTable := (.node moves2Part3116 moves2Part3117)
/-- Generated certificate helper. -/
noncomputable def moves2Part3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3121 : MoveTable := (.node moves2Part3119 moves2Part3120)
/-- Generated certificate helper. -/
noncomputable def moves2Part3122 : MoveTable := (.node moves2Part3118 moves2Part3121)
/-- Generated certificate helper. -/
noncomputable def moves2Part3123 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3125 : MoveTable := (.node moves2Part3123 moves2Part3124)
/-- Generated certificate helper. -/
noncomputable def moves2Part3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3127 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3128 : MoveTable := (.node moves2Part3126 moves2Part3127)
/-- Generated certificate helper. -/
noncomputable def moves2Part3129 : MoveTable := (.node moves2Part3125 moves2Part3128)
/-- Generated certificate helper. -/
noncomputable def moves2Part3130 : MoveTable := (.node moves2Part3122 moves2Part3129)
/-- Generated certificate helper. -/
noncomputable def moves2Part3131 : MoveTable := (.node moves2Part3115 moves2Part3130)
/-- Generated certificate helper. -/
noncomputable def moves2Part3132 : MoveTable := (.node moves2Part3100 moves2Part3131)
/-- Generated certificate helper. -/
noncomputable def moves2Part3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3134 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3135 : MoveTable := (.node moves2Part3133 moves2Part3134)
/-- Generated certificate helper. -/
noncomputable def moves2Part3136 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3138 : MoveTable := (.node moves2Part3136 moves2Part3137)
/-- Generated certificate helper. -/
noncomputable def moves2Part3139 : MoveTable := (.node moves2Part3135 moves2Part3138)
/-- Generated certificate helper. -/
noncomputable def moves2Part3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3142 : MoveTable := (.node moves2Part3140 moves2Part3141)
/-- Generated certificate helper. -/
noncomputable def moves2Part3143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3145 : MoveTable := (.node moves2Part3143 moves2Part3144)
/-- Generated certificate helper. -/
noncomputable def moves2Part3146 : MoveTable := (.node moves2Part3142 moves2Part3145)
/-- Generated certificate helper. -/
noncomputable def moves2Part3147 : MoveTable := (.node moves2Part3139 moves2Part3146)
/-- Generated certificate helper. -/
noncomputable def moves2Part3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3149 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3150 : MoveTable := (.node moves2Part3148 moves2Part3149)
/-- Generated certificate helper. -/
noncomputable def moves2Part3151 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3153 : MoveTable := (.node moves2Part3151 moves2Part3152)
/-- Generated certificate helper. -/
noncomputable def moves2Part3154 : MoveTable := (.node moves2Part3150 moves2Part3153)
/-- Generated certificate helper. -/
noncomputable def moves2Part3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3157 : MoveTable := (.node moves2Part3155 moves2Part3156)
/-- Generated certificate helper. -/
noncomputable def moves2Part3158 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3160 : MoveTable := (.node moves2Part3158 moves2Part3159)
/-- Generated certificate helper. -/
noncomputable def moves2Part3161 : MoveTable := (.node moves2Part3157 moves2Part3160)
/-- Generated certificate helper. -/
noncomputable def moves2Part3162 : MoveTable := (.node moves2Part3154 moves2Part3161)
/-- Generated certificate helper. -/
noncomputable def moves2Part3163 : MoveTable := (.node moves2Part3147 moves2Part3162)
/-- Generated certificate helper. -/
noncomputable def moves2Part3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3166 : MoveTable := (.node moves2Part3164 moves2Part3165)
/-- Generated certificate helper. -/
noncomputable def moves2Part3167 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3169 : MoveTable := (.node moves2Part3167 moves2Part3168)
/-- Generated certificate helper. -/
noncomputable def moves2Part3170 : MoveTable := (.node moves2Part3166 moves2Part3169)
/-- Generated certificate helper. -/
noncomputable def moves2Part3171 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3173 : MoveTable := (.node moves2Part3171 moves2Part3172)
/-- Generated certificate helper. -/
noncomputable def moves2Part3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3176 : MoveTable := (.node moves2Part3174 moves2Part3175)
/-- Generated certificate helper. -/
noncomputable def moves2Part3177 : MoveTable := (.node moves2Part3173 moves2Part3176)
/-- Generated certificate helper. -/
noncomputable def moves2Part3178 : MoveTable := (.node moves2Part3170 moves2Part3177)
/-- Generated certificate helper. -/
noncomputable def moves2Part3179 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3181 : MoveTable := (.node moves2Part3179 moves2Part3180)
/-- Generated certificate helper. -/
noncomputable def moves2Part3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3184 : MoveTable := (.node moves2Part3182 moves2Part3183)
/-- Generated certificate helper. -/
noncomputable def moves2Part3185 : MoveTable := (.node moves2Part3181 moves2Part3184)
/-- Generated certificate helper. -/
noncomputable def moves2Part3186 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3188 : MoveTable := (.node moves2Part3186 moves2Part3187)
/-- Generated certificate helper. -/
noncomputable def moves2Part3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3191 : MoveTable := (.node moves2Part3189 moves2Part3190)
/-- Generated certificate helper. -/
noncomputable def moves2Part3192 : MoveTable := (.node moves2Part3188 moves2Part3191)
/-- Generated certificate helper. -/
noncomputable def moves2Part3193 : MoveTable := (.node moves2Part3185 moves2Part3192)
/-- Generated certificate helper. -/
noncomputable def moves2Part3194 : MoveTable := (.node moves2Part3178 moves2Part3193)
/-- Generated certificate helper. -/
noncomputable def moves2Part3195 : MoveTable := (.node moves2Part3163 moves2Part3194)
/-- Generated certificate helper. -/
noncomputable def moves2Part3196 : MoveTable := (.node moves2Part3132 moves2Part3195)
/-- Generated certificate helper. -/
noncomputable def moves2Part3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3198 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3199 : MoveTable := (.node moves2Part3197 moves2Part3198)
/-- Generated certificate helper. -/
noncomputable def moves2Part3200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3202 : MoveTable := (.node moves2Part3200 moves2Part3201)
/-- Generated certificate helper. -/
noncomputable def moves2Part3203 : MoveTable := (.node moves2Part3199 moves2Part3202)
/-- Generated certificate helper. -/
noncomputable def moves2Part3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3205 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3206 : MoveTable := (.node moves2Part3204 moves2Part3205)
/-- Generated certificate helper. -/
noncomputable def moves2Part3207 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3209 : MoveTable := (.node moves2Part3207 moves2Part3208)
/-- Generated certificate helper. -/
noncomputable def moves2Part3210 : MoveTable := (.node moves2Part3206 moves2Part3209)
/-- Generated certificate helper. -/
noncomputable def moves2Part3211 : MoveTable := (.node moves2Part3203 moves2Part3210)
/-- Generated certificate helper. -/
noncomputable def moves2Part3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3214 : MoveTable := (.node moves2Part3212 moves2Part3213)
/-- Generated certificate helper. -/
noncomputable def moves2Part3215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3217 : MoveTable := (.node moves2Part3215 moves2Part3216)
/-- Generated certificate helper. -/
noncomputable def moves2Part3218 : MoveTable := (.node moves2Part3214 moves2Part3217)
/-- Generated certificate helper. -/
noncomputable def moves2Part3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3220 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3221 : MoveTable := (.node moves2Part3219 moves2Part3220)
/-- Generated certificate helper. -/
noncomputable def moves2Part3222 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3224 : MoveTable := (.node moves2Part3222 moves2Part3223)
/-- Generated certificate helper. -/
noncomputable def moves2Part3225 : MoveTable := (.node moves2Part3221 moves2Part3224)
/-- Generated certificate helper. -/
noncomputable def moves2Part3226 : MoveTable := (.node moves2Part3218 moves2Part3225)
/-- Generated certificate helper. -/
noncomputable def moves2Part3227 : MoveTable := (.node moves2Part3211 moves2Part3226)
/-- Generated certificate helper. -/
noncomputable def moves2Part3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3230 : MoveTable := (.node moves2Part3228 moves2Part3229)
/-- Generated certificate helper. -/
noncomputable def moves2Part3231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3233 : MoveTable := (.node moves2Part3231 moves2Part3232)
/-- Generated certificate helper. -/
noncomputable def moves2Part3234 : MoveTable := (.node moves2Part3230 moves2Part3233)
/-- Generated certificate helper. -/
noncomputable def moves2Part3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3237 : MoveTable := (.node moves2Part3235 moves2Part3236)
/-- Generated certificate helper. -/
noncomputable def moves2Part3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3240 : MoveTable := (.node moves2Part3238 moves2Part3239)
/-- Generated certificate helper. -/
noncomputable def moves2Part3241 : MoveTable := (.node moves2Part3237 moves2Part3240)
/-- Generated certificate helper. -/
noncomputable def moves2Part3242 : MoveTable := (.node moves2Part3234 moves2Part3241)
/-- Generated certificate helper. -/
noncomputable def moves2Part3243 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3245 : MoveTable := (.node moves2Part3243 moves2Part3244)
/-- Generated certificate helper. -/
noncomputable def moves2Part3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3248 : MoveTable := (.node moves2Part3246 moves2Part3247)
/-- Generated certificate helper. -/
noncomputable def moves2Part3249 : MoveTable := (.node moves2Part3245 moves2Part3248)
/-- Generated certificate helper. -/
noncomputable def moves2Part3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3252 : MoveTable := (.node moves2Part3250 moves2Part3251)
/-- Generated certificate helper. -/
noncomputable def moves2Part3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3255 : MoveTable := (.node moves2Part3253 moves2Part3254)
/-- Generated certificate helper. -/
noncomputable def moves2Part3256 : MoveTable := (.node moves2Part3252 moves2Part3255)
/-- Generated certificate helper. -/
noncomputable def moves2Part3257 : MoveTable := (.node moves2Part3249 moves2Part3256)
/-- Generated certificate helper. -/
noncomputable def moves2Part3258 : MoveTable := (.node moves2Part3242 moves2Part3257)
/-- Generated certificate helper. -/
noncomputable def moves2Part3259 : MoveTable := (.node moves2Part3227 moves2Part3258)
/-- Generated certificate helper. -/
noncomputable def moves2Part3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3261 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3262 : MoveTable := (.node moves2Part3260 moves2Part3261)
/-- Generated certificate helper. -/
noncomputable def moves2Part3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3265 : MoveTable := (.node moves2Part3263 moves2Part3264)
/-- Generated certificate helper. -/
noncomputable def moves2Part3266 : MoveTable := (.node moves2Part3262 moves2Part3265)
/-- Generated certificate helper. -/
noncomputable def moves2Part3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3268 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3269 : MoveTable := (.node moves2Part3267 moves2Part3268)
/-- Generated certificate helper. -/
noncomputable def moves2Part3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3272 : MoveTable := (.node moves2Part3270 moves2Part3271)
/-- Generated certificate helper. -/
noncomputable def moves2Part3273 : MoveTable := (.node moves2Part3269 moves2Part3272)
/-- Generated certificate helper. -/
noncomputable def moves2Part3274 : MoveTable := (.node moves2Part3266 moves2Part3273)
/-- Generated certificate helper. -/
noncomputable def moves2Part3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3276 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3277 : MoveTable := (.node moves2Part3275 moves2Part3276)
/-- Generated certificate helper. -/
noncomputable def moves2Part3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3280 : MoveTable := (.node moves2Part3278 moves2Part3279)
/-- Generated certificate helper. -/
noncomputable def moves2Part3281 : MoveTable := (.node moves2Part3277 moves2Part3280)
/-- Generated certificate helper. -/
noncomputable def moves2Part3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3284 : MoveTable := (.node moves2Part3282 moves2Part3283)
/-- Generated certificate helper. -/
noncomputable def moves2Part3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3287 : MoveTable := (.node moves2Part3285 moves2Part3286)
/-- Generated certificate helper. -/
noncomputable def moves2Part3288 : MoveTable := (.node moves2Part3284 moves2Part3287)
/-- Generated certificate helper. -/
noncomputable def moves2Part3289 : MoveTable := (.node moves2Part3281 moves2Part3288)
/-- Generated certificate helper. -/
noncomputable def moves2Part3290 : MoveTable := (.node moves2Part3274 moves2Part3289)
/-- Generated certificate helper. -/
noncomputable def moves2Part3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3292 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3293 : MoveTable := (.node moves2Part3291 moves2Part3292)
/-- Generated certificate helper. -/
noncomputable def moves2Part3294 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3296 : MoveTable := (.node moves2Part3294 moves2Part3295)
/-- Generated certificate helper. -/
noncomputable def moves2Part3297 : MoveTable := (.node moves2Part3293 moves2Part3296)
/-- Generated certificate helper. -/
noncomputable def moves2Part3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3299 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3300 : MoveTable := (.node moves2Part3298 moves2Part3299)
/-- Generated certificate helper. -/
noncomputable def moves2Part3301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3303 : MoveTable := (.node moves2Part3301 moves2Part3302)
/-- Generated certificate helper. -/
noncomputable def moves2Part3304 : MoveTable := (.node moves2Part3300 moves2Part3303)
/-- Generated certificate helper. -/
noncomputable def moves2Part3305 : MoveTable := (.node moves2Part3297 moves2Part3304)
/-- Generated certificate helper. -/
noncomputable def moves2Part3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3307 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3308 : MoveTable := (.node moves2Part3306 moves2Part3307)
/-- Generated certificate helper. -/
noncomputable def moves2Part3309 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3311 : MoveTable := (.node moves2Part3309 moves2Part3310)
/-- Generated certificate helper. -/
noncomputable def moves2Part3312 : MoveTable := (.node moves2Part3308 moves2Part3311)
/-- Generated certificate helper. -/
noncomputable def moves2Part3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3314 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3315 : MoveTable := (.node moves2Part3313 moves2Part3314)
/-- Generated certificate helper. -/
noncomputable def moves2Part3316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3318 : MoveTable := (.node moves2Part3316 moves2Part3317)
/-- Generated certificate helper. -/
noncomputable def moves2Part3319 : MoveTable := (.node moves2Part3315 moves2Part3318)
/-- Generated certificate helper. -/
noncomputable def moves2Part3320 : MoveTable := (.node moves2Part3312 moves2Part3319)
/-- Generated certificate helper. -/
noncomputable def moves2Part3321 : MoveTable := (.node moves2Part3305 moves2Part3320)
/-- Generated certificate helper. -/
noncomputable def moves2Part3322 : MoveTable := (.node moves2Part3290 moves2Part3321)
/-- Generated certificate helper. -/
noncomputable def moves2Part3323 : MoveTable := (.node moves2Part3259 moves2Part3322)
/-- Generated certificate helper. -/
noncomputable def moves2Part3324 : MoveTable := (.node moves2Part3196 moves2Part3323)
/-- Generated certificate helper. -/
noncomputable def moves2Part3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3326 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3327 : MoveTable := (.node moves2Part3325 moves2Part3326)
/-- Generated certificate helper. -/
noncomputable def moves2Part3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3330 : MoveTable := (.node moves2Part3328 moves2Part3329)
/-- Generated certificate helper. -/
noncomputable def moves2Part3331 : MoveTable := (.node moves2Part3327 moves2Part3330)
/-- Generated certificate helper. -/
noncomputable def moves2Part3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3334 : MoveTable := (.node moves2Part3332 moves2Part3333)
/-- Generated certificate helper. -/
noncomputable def moves2Part3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3337 : MoveTable := (.node moves2Part3335 moves2Part3336)
/-- Generated certificate helper. -/
noncomputable def moves2Part3338 : MoveTable := (.node moves2Part3334 moves2Part3337)
/-- Generated certificate helper. -/
noncomputable def moves2Part3339 : MoveTable := (.node moves2Part3331 moves2Part3338)
/-- Generated certificate helper. -/
noncomputable def moves2Part3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3342 : MoveTable := (.node moves2Part3340 moves2Part3341)
/-- Generated certificate helper. -/
noncomputable def moves2Part3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3345 : MoveTable := (.node moves2Part3343 moves2Part3344)
/-- Generated certificate helper. -/
noncomputable def moves2Part3346 : MoveTable := (.node moves2Part3342 moves2Part3345)
/-- Generated certificate helper. -/
noncomputable def moves2Part3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3348 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3349 : MoveTable := (.node moves2Part3347 moves2Part3348)
/-- Generated certificate helper. -/
noncomputable def moves2Part3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3352 : MoveTable := (.node moves2Part3350 moves2Part3351)
/-- Generated certificate helper. -/
noncomputable def moves2Part3353 : MoveTable := (.node moves2Part3349 moves2Part3352)
/-- Generated certificate helper. -/
noncomputable def moves2Part3354 : MoveTable := (.node moves2Part3346 moves2Part3353)
/-- Generated certificate helper. -/
noncomputable def moves2Part3355 : MoveTable := (.node moves2Part3339 moves2Part3354)
/-- Generated certificate helper. -/
noncomputable def moves2Part3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3358 : MoveTable := (.node moves2Part3356 moves2Part3357)
/-- Generated certificate helper. -/
noncomputable def moves2Part3359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3361 : MoveTable := (.node moves2Part3359 moves2Part3360)
/-- Generated certificate helper. -/
noncomputable def moves2Part3362 : MoveTable := (.node moves2Part3358 moves2Part3361)
/-- Generated certificate helper. -/
noncomputable def moves2Part3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3364 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3365 : MoveTable := (.node moves2Part3363 moves2Part3364)
/-- Generated certificate helper. -/
noncomputable def moves2Part3366 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3368 : MoveTable := (.node moves2Part3366 moves2Part3367)
/-- Generated certificate helper. -/
noncomputable def moves2Part3369 : MoveTable := (.node moves2Part3365 moves2Part3368)
/-- Generated certificate helper. -/
noncomputable def moves2Part3370 : MoveTable := (.node moves2Part3362 moves2Part3369)
/-- Generated certificate helper. -/
noncomputable def moves2Part3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3373 : MoveTable := (.node moves2Part3371 moves2Part3372)
/-- Generated certificate helper. -/
noncomputable def moves2Part3374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3376 : MoveTable := (.node moves2Part3374 moves2Part3375)
/-- Generated certificate helper. -/
noncomputable def moves2Part3377 : MoveTable := (.node moves2Part3373 moves2Part3376)
/-- Generated certificate helper. -/
noncomputable def moves2Part3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3379 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3380 : MoveTable := (.node moves2Part3378 moves2Part3379)
/-- Generated certificate helper. -/
noncomputable def moves2Part3381 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3383 : MoveTable := (.node moves2Part3381 moves2Part3382)
/-- Generated certificate helper. -/
noncomputable def moves2Part3384 : MoveTable := (.node moves2Part3380 moves2Part3383)
/-- Generated certificate helper. -/
noncomputable def moves2Part3385 : MoveTable := (.node moves2Part3377 moves2Part3384)
/-- Generated certificate helper. -/
noncomputable def moves2Part3386 : MoveTable := (.node moves2Part3370 moves2Part3385)
/-- Generated certificate helper. -/
noncomputable def moves2Part3387 : MoveTable := (.node moves2Part3355 moves2Part3386)
/-- Generated certificate helper. -/
noncomputable def moves2Part3388 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3390 : MoveTable := (.node moves2Part3388 moves2Part3389)
/-- Generated certificate helper. -/
noncomputable def moves2Part3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3393 : MoveTable := (.node moves2Part3391 moves2Part3392)
/-- Generated certificate helper. -/
noncomputable def moves2Part3394 : MoveTable := (.node moves2Part3390 moves2Part3393)
/-- Generated certificate helper. -/
noncomputable def moves2Part3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3397 : MoveTable := (.node moves2Part3395 moves2Part3396)
/-- Generated certificate helper. -/
noncomputable def moves2Part3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3400 : MoveTable := (.node moves2Part3398 moves2Part3399)
/-- Generated certificate helper. -/
noncomputable def moves2Part3401 : MoveTable := (.node moves2Part3397 moves2Part3400)
/-- Generated certificate helper. -/
noncomputable def moves2Part3402 : MoveTable := (.node moves2Part3394 moves2Part3401)
/-- Generated certificate helper. -/
noncomputable def moves2Part3403 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3405 : MoveTable := (.node moves2Part3403 moves2Part3404)
/-- Generated certificate helper. -/
noncomputable def moves2Part3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3408 : MoveTable := (.node moves2Part3406 moves2Part3407)
/-- Generated certificate helper. -/
noncomputable def moves2Part3409 : MoveTable := (.node moves2Part3405 moves2Part3408)
/-- Generated certificate helper. -/
noncomputable def moves2Part3410 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3412 : MoveTable := (.node moves2Part3410 moves2Part3411)
/-- Generated certificate helper. -/
noncomputable def moves2Part3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3415 : MoveTable := (.node moves2Part3413 moves2Part3414)
/-- Generated certificate helper. -/
noncomputable def moves2Part3416 : MoveTable := (.node moves2Part3412 moves2Part3415)
/-- Generated certificate helper. -/
noncomputable def moves2Part3417 : MoveTable := (.node moves2Part3409 moves2Part3416)
/-- Generated certificate helper. -/
noncomputable def moves2Part3418 : MoveTable := (.node moves2Part3402 moves2Part3417)
/-- Generated certificate helper. -/
noncomputable def moves2Part3419 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3421 : MoveTable := (.node moves2Part3419 moves2Part3420)
/-- Generated certificate helper. -/
noncomputable def moves2Part3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3424 : MoveTable := (.node moves2Part3422 moves2Part3423)
/-- Generated certificate helper. -/
noncomputable def moves2Part3425 : MoveTable := (.node moves2Part3421 moves2Part3424)
/-- Generated certificate helper. -/
noncomputable def moves2Part3426 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3428 : MoveTable := (.node moves2Part3426 moves2Part3427)
/-- Generated certificate helper. -/
noncomputable def moves2Part3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3430 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3431 : MoveTable := (.node moves2Part3429 moves2Part3430)
/-- Generated certificate helper. -/
noncomputable def moves2Part3432 : MoveTable := (.node moves2Part3428 moves2Part3431)
/-- Generated certificate helper. -/
noncomputable def moves2Part3433 : MoveTable := (.node moves2Part3425 moves2Part3432)
/-- Generated certificate helper. -/
noncomputable def moves2Part3434 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3436 : MoveTable := (.node moves2Part3434 moves2Part3435)
/-- Generated certificate helper. -/
noncomputable def moves2Part3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3439 : MoveTable := (.node moves2Part3437 moves2Part3438)
/-- Generated certificate helper. -/
noncomputable def moves2Part3440 : MoveTable := (.node moves2Part3436 moves2Part3439)
/-- Generated certificate helper. -/
noncomputable def moves2Part3441 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3443 : MoveTable := (.node moves2Part3441 moves2Part3442)
/-- Generated certificate helper. -/
noncomputable def moves2Part3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3445 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3446 : MoveTable := (.node moves2Part3444 moves2Part3445)
/-- Generated certificate helper. -/
noncomputable def moves2Part3447 : MoveTable := (.node moves2Part3443 moves2Part3446)
/-- Generated certificate helper. -/
noncomputable def moves2Part3448 : MoveTable := (.node moves2Part3440 moves2Part3447)
/-- Generated certificate helper. -/
noncomputable def moves2Part3449 : MoveTable := (.node moves2Part3433 moves2Part3448)
/-- Generated certificate helper. -/
noncomputable def moves2Part3450 : MoveTable := (.node moves2Part3418 moves2Part3449)
/-- Generated certificate helper. -/
noncomputable def moves2Part3451 : MoveTable := (.node moves2Part3387 moves2Part3450)
/-- Generated certificate helper. -/
noncomputable def moves2Part3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3454 : MoveTable := (.node moves2Part3452 moves2Part3453)
/-- Generated certificate helper. -/
noncomputable def moves2Part3455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3457 : MoveTable := (.node moves2Part3455 moves2Part3456)
/-- Generated certificate helper. -/
noncomputable def moves2Part3458 : MoveTable := (.node moves2Part3454 moves2Part3457)
/-- Generated certificate helper. -/
noncomputable def moves2Part3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3460 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3461 : MoveTable := (.node moves2Part3459 moves2Part3460)
/-- Generated certificate helper. -/
noncomputable def moves2Part3462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3464 : MoveTable := (.node moves2Part3462 moves2Part3463)
/-- Generated certificate helper. -/
noncomputable def moves2Part3465 : MoveTable := (.node moves2Part3461 moves2Part3464)
/-- Generated certificate helper. -/
noncomputable def moves2Part3466 : MoveTable := (.node moves2Part3458 moves2Part3465)
/-- Generated certificate helper. -/
noncomputable def moves2Part3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3469 : MoveTable := (.node moves2Part3467 moves2Part3468)
/-- Generated certificate helper. -/
noncomputable def moves2Part3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3472 : MoveTable := (.node moves2Part3470 moves2Part3471)
/-- Generated certificate helper. -/
noncomputable def moves2Part3473 : MoveTable := (.node moves2Part3469 moves2Part3472)
/-- Generated certificate helper. -/
noncomputable def moves2Part3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3476 : MoveTable := (.node moves2Part3474 moves2Part3475)
/-- Generated certificate helper. -/
noncomputable def moves2Part3477 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3479 : MoveTable := (.node moves2Part3477 moves2Part3478)
/-- Generated certificate helper. -/
noncomputable def moves2Part3480 : MoveTable := (.node moves2Part3476 moves2Part3479)
/-- Generated certificate helper. -/
noncomputable def moves2Part3481 : MoveTable := (.node moves2Part3473 moves2Part3480)
/-- Generated certificate helper. -/
noncomputable def moves2Part3482 : MoveTable := (.node moves2Part3466 moves2Part3481)
/-- Generated certificate helper. -/
noncomputable def moves2Part3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3485 : MoveTable := (.node moves2Part3483 moves2Part3484)
/-- Generated certificate helper. -/
noncomputable def moves2Part3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3487 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3488 : MoveTable := (.node moves2Part3486 moves2Part3487)
/-- Generated certificate helper. -/
noncomputable def moves2Part3489 : MoveTable := (.node moves2Part3485 moves2Part3488)
/-- Generated certificate helper. -/
noncomputable def moves2Part3490 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3492 : MoveTable := (.node moves2Part3490 moves2Part3491)
/-- Generated certificate helper. -/
noncomputable def moves2Part3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3495 : MoveTable := (.node moves2Part3493 moves2Part3494)
/-- Generated certificate helper. -/
noncomputable def moves2Part3496 : MoveTable := (.node moves2Part3492 moves2Part3495)
/-- Generated certificate helper. -/
noncomputable def moves2Part3497 : MoveTable := (.node moves2Part3489 moves2Part3496)
/-- Generated certificate helper. -/
noncomputable def moves2Part3498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3500 : MoveTable := (.node moves2Part3498 moves2Part3499)
/-- Generated certificate helper. -/
noncomputable def moves2Part3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3502 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3503 : MoveTable := (.node moves2Part3501 moves2Part3502)
/-- Generated certificate helper. -/
noncomputable def moves2Part3504 : MoveTable := (.node moves2Part3500 moves2Part3503)
/-- Generated certificate helper. -/
noncomputable def moves2Part3505 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3507 : MoveTable := (.node moves2Part3505 moves2Part3506)
/-- Generated certificate helper. -/
noncomputable def moves2Part3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3510 : MoveTable := (.node moves2Part3508 moves2Part3509)
/-- Generated certificate helper. -/
noncomputable def moves2Part3511 : MoveTable := (.node moves2Part3507 moves2Part3510)
/-- Generated certificate helper. -/
noncomputable def moves2Part3512 : MoveTable := (.node moves2Part3504 moves2Part3511)
/-- Generated certificate helper. -/
noncomputable def moves2Part3513 : MoveTable := (.node moves2Part3497 moves2Part3512)
/-- Generated certificate helper. -/
noncomputable def moves2Part3514 : MoveTable := (.node moves2Part3482 moves2Part3513)
/-- Generated certificate helper. -/
noncomputable def moves2Part3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3516 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3517 : MoveTable := (.node moves2Part3515 moves2Part3516)
/-- Generated certificate helper. -/
noncomputable def moves2Part3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3520 : MoveTable := (.node moves2Part3518 moves2Part3519)
/-- Generated certificate helper. -/
noncomputable def moves2Part3521 : MoveTable := (.node moves2Part3517 moves2Part3520)
/-- Generated certificate helper. -/
noncomputable def moves2Part3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3523 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3524 : MoveTable := (.node moves2Part3522 moves2Part3523)
/-- Generated certificate helper. -/
noncomputable def moves2Part3525 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3527 : MoveTable := (.node moves2Part3525 moves2Part3526)
/-- Generated certificate helper. -/
noncomputable def moves2Part3528 : MoveTable := (.node moves2Part3524 moves2Part3527)
/-- Generated certificate helper. -/
noncomputable def moves2Part3529 : MoveTable := (.node moves2Part3521 moves2Part3528)
/-- Generated certificate helper. -/
noncomputable def moves2Part3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3532 : MoveTable := (.node moves2Part3530 moves2Part3531)
/-- Generated certificate helper. -/
noncomputable def moves2Part3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3535 : MoveTable := (.node moves2Part3533 moves2Part3534)
/-- Generated certificate helper. -/
noncomputable def moves2Part3536 : MoveTable := (.node moves2Part3532 moves2Part3535)
/-- Generated certificate helper. -/
noncomputable def moves2Part3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3538 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3539 : MoveTable := (.node moves2Part3537 moves2Part3538)
/-- Generated certificate helper. -/
noncomputable def moves2Part3540 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3542 : MoveTable := (.node moves2Part3540 moves2Part3541)
/-- Generated certificate helper. -/
noncomputable def moves2Part3543 : MoveTable := (.node moves2Part3539 moves2Part3542)
/-- Generated certificate helper. -/
noncomputable def moves2Part3544 : MoveTable := (.node moves2Part3536 moves2Part3543)
/-- Generated certificate helper. -/
noncomputable def moves2Part3545 : MoveTable := (.node moves2Part3529 moves2Part3544)
/-- Generated certificate helper. -/
noncomputable def moves2Part3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3547 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3548 : MoveTable := (.node moves2Part3546 moves2Part3547)
/-- Generated certificate helper. -/
noncomputable def moves2Part3549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3551 : MoveTable := (.node moves2Part3549 moves2Part3550)
/-- Generated certificate helper. -/
noncomputable def moves2Part3552 : MoveTable := (.node moves2Part3548 moves2Part3551)
/-- Generated certificate helper. -/
noncomputable def moves2Part3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3555 : MoveTable := (.node moves2Part3553 moves2Part3554)
/-- Generated certificate helper. -/
noncomputable def moves2Part3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3558 : MoveTable := (.node moves2Part3556 moves2Part3557)
/-- Generated certificate helper. -/
noncomputable def moves2Part3559 : MoveTable := (.node moves2Part3555 moves2Part3558)
/-- Generated certificate helper. -/
noncomputable def moves2Part3560 : MoveTable := (.node moves2Part3552 moves2Part3559)
/-- Generated certificate helper. -/
noncomputable def moves2Part3561 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3562 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3563 : MoveTable := (.node moves2Part3561 moves2Part3562)
/-- Generated certificate helper. -/
noncomputable def moves2Part3564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3566 : MoveTable := (.node moves2Part3564 moves2Part3565)
/-- Generated certificate helper. -/
noncomputable def moves2Part3567 : MoveTable := (.node moves2Part3563 moves2Part3566)
/-- Generated certificate helper. -/
noncomputable def moves2Part3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3570 : MoveTable := (.node moves2Part3568 moves2Part3569)
/-- Generated certificate helper. -/
noncomputable def moves2Part3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3573 : MoveTable := (.node moves2Part3571 moves2Part3572)
/-- Generated certificate helper. -/
noncomputable def moves2Part3574 : MoveTable := (.node moves2Part3570 moves2Part3573)
/-- Generated certificate helper. -/
noncomputable def moves2Part3575 : MoveTable := (.node moves2Part3567 moves2Part3574)
/-- Generated certificate helper. -/
noncomputable def moves2Part3576 : MoveTable := (.node moves2Part3560 moves2Part3575)
/-- Generated certificate helper. -/
noncomputable def moves2Part3577 : MoveTable := (.node moves2Part3545 moves2Part3576)
/-- Generated certificate helper. -/
noncomputable def moves2Part3578 : MoveTable := (.node moves2Part3514 moves2Part3577)
/-- Generated certificate helper. -/
noncomputable def moves2Part3579 : MoveTable := (.node moves2Part3451 moves2Part3578)
/-- Generated certificate helper. -/
noncomputable def moves2Part3580 : MoveTable := (.node moves2Part3324 moves2Part3579)
/-- Generated certificate helper. -/
noncomputable def moves2Part3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3583 : MoveTable := (.node moves2Part3581 moves2Part3582)
/-- Generated certificate helper. -/
noncomputable def moves2Part3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3586 : MoveTable := (.node moves2Part3584 moves2Part3585)
/-- Generated certificate helper. -/
noncomputable def moves2Part3587 : MoveTable := (.node moves2Part3583 moves2Part3586)
/-- Generated certificate helper. -/
noncomputable def moves2Part3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3590 : MoveTable := (.node moves2Part3588 moves2Part3589)
/-- Generated certificate helper. -/
noncomputable def moves2Part3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3593 : MoveTable := (.node moves2Part3591 moves2Part3592)
/-- Generated certificate helper. -/
noncomputable def moves2Part3594 : MoveTable := (.node moves2Part3590 moves2Part3593)
/-- Generated certificate helper. -/
noncomputable def moves2Part3595 : MoveTable := (.node moves2Part3587 moves2Part3594)
/-- Generated certificate helper. -/
noncomputable def moves2Part3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3598 : MoveTable := (.node moves2Part3596 moves2Part3597)
/-- Generated certificate helper. -/
noncomputable def moves2Part3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3600 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3601 : MoveTable := (.node moves2Part3599 moves2Part3600)
/-- Generated certificate helper. -/
noncomputable def moves2Part3602 : MoveTable := (.node moves2Part3598 moves2Part3601)
/-- Generated certificate helper. -/
noncomputable def moves2Part3603 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3605 : MoveTable := (.node moves2Part3603 moves2Part3604)
/-- Generated certificate helper. -/
noncomputable def moves2Part3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3608 : MoveTable := (.node moves2Part3606 moves2Part3607)
/-- Generated certificate helper. -/
noncomputable def moves2Part3609 : MoveTable := (.node moves2Part3605 moves2Part3608)
/-- Generated certificate helper. -/
noncomputable def moves2Part3610 : MoveTable := (.node moves2Part3602 moves2Part3609)
/-- Generated certificate helper. -/
noncomputable def moves2Part3611 : MoveTable := (.node moves2Part3595 moves2Part3610)
/-- Generated certificate helper. -/
noncomputable def moves2Part3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3614 : MoveTable := (.node moves2Part3612 moves2Part3613)
/-- Generated certificate helper. -/
noncomputable def moves2Part3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3617 : MoveTable := (.node moves2Part3615 moves2Part3616)
/-- Generated certificate helper. -/
noncomputable def moves2Part3618 : MoveTable := (.node moves2Part3614 moves2Part3617)
/-- Generated certificate helper. -/
noncomputable def moves2Part3619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3621 : MoveTable := (.node moves2Part3619 moves2Part3620)
/-- Generated certificate helper. -/
noncomputable def moves2Part3622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3624 : MoveTable := (.node moves2Part3622 moves2Part3623)
/-- Generated certificate helper. -/
noncomputable def moves2Part3625 : MoveTable := (.node moves2Part3621 moves2Part3624)
/-- Generated certificate helper. -/
noncomputable def moves2Part3626 : MoveTable := (.node moves2Part3618 moves2Part3625)
/-- Generated certificate helper. -/
noncomputable def moves2Part3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3629 : MoveTable := (.node moves2Part3627 moves2Part3628)
/-- Generated certificate helper. -/
noncomputable def moves2Part3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3631 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3632 : MoveTable := (.node moves2Part3630 moves2Part3631)
/-- Generated certificate helper. -/
noncomputable def moves2Part3633 : MoveTable := (.node moves2Part3629 moves2Part3632)
/-- Generated certificate helper. -/
noncomputable def moves2Part3634 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3636 : MoveTable := (.node moves2Part3634 moves2Part3635)
/-- Generated certificate helper. -/
noncomputable def moves2Part3637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3639 : MoveTable := (.node moves2Part3637 moves2Part3638)
/-- Generated certificate helper. -/
noncomputable def moves2Part3640 : MoveTable := (.node moves2Part3636 moves2Part3639)
/-- Generated certificate helper. -/
noncomputable def moves2Part3641 : MoveTable := (.node moves2Part3633 moves2Part3640)
/-- Generated certificate helper. -/
noncomputable def moves2Part3642 : MoveTable := (.node moves2Part3626 moves2Part3641)
/-- Generated certificate helper. -/
noncomputable def moves2Part3643 : MoveTable := (.node moves2Part3611 moves2Part3642)
/-- Generated certificate helper. -/
noncomputable def moves2Part3644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3646 : MoveTable := (.node moves2Part3644 moves2Part3645)
/-- Generated certificate helper. -/
noncomputable def moves2Part3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3649 : MoveTable := (.node moves2Part3647 moves2Part3648)
/-- Generated certificate helper. -/
noncomputable def moves2Part3650 : MoveTable := (.node moves2Part3646 moves2Part3649)
/-- Generated certificate helper. -/
noncomputable def moves2Part3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3652 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3653 : MoveTable := (.node moves2Part3651 moves2Part3652)
/-- Generated certificate helper. -/
noncomputable def moves2Part3654 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3656 : MoveTable := (.node moves2Part3654 moves2Part3655)
/-- Generated certificate helper. -/
noncomputable def moves2Part3657 : MoveTable := (.node moves2Part3653 moves2Part3656)
/-- Generated certificate helper. -/
noncomputable def moves2Part3658 : MoveTable := (.node moves2Part3650 moves2Part3657)
/-- Generated certificate helper. -/
noncomputable def moves2Part3659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3661 : MoveTable := (.node moves2Part3659 moves2Part3660)
/-- Generated certificate helper. -/
noncomputable def moves2Part3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3664 : MoveTable := (.node moves2Part3662 moves2Part3663)
/-- Generated certificate helper. -/
noncomputable def moves2Part3665 : MoveTable := (.node moves2Part3661 moves2Part3664)
/-- Generated certificate helper. -/
noncomputable def moves2Part3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3667 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3668 : MoveTable := (.node moves2Part3666 moves2Part3667)
/-- Generated certificate helper. -/
noncomputable def moves2Part3669 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3671 : MoveTable := (.node moves2Part3669 moves2Part3670)
/-- Generated certificate helper. -/
noncomputable def moves2Part3672 : MoveTable := (.node moves2Part3668 moves2Part3671)
/-- Generated certificate helper. -/
noncomputable def moves2Part3673 : MoveTable := (.node moves2Part3665 moves2Part3672)
/-- Generated certificate helper. -/
noncomputable def moves2Part3674 : MoveTable := (.node moves2Part3658 moves2Part3673)
/-- Generated certificate helper. -/
noncomputable def moves2Part3675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3677 : MoveTable := (.node moves2Part3675 moves2Part3676)
/-- Generated certificate helper. -/
noncomputable def moves2Part3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3680 : MoveTable := (.node moves2Part3678 moves2Part3679)
/-- Generated certificate helper. -/
noncomputable def moves2Part3681 : MoveTable := (.node moves2Part3677 moves2Part3680)
/-- Generated certificate helper. -/
noncomputable def moves2Part3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3684 : MoveTable := (.node moves2Part3682 moves2Part3683)
/-- Generated certificate helper. -/
noncomputable def moves2Part3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3686 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3687 : MoveTable := (.node moves2Part3685 moves2Part3686)
/-- Generated certificate helper. -/
noncomputable def moves2Part3688 : MoveTable := (.node moves2Part3684 moves2Part3687)
/-- Generated certificate helper. -/
noncomputable def moves2Part3689 : MoveTable := (.node moves2Part3681 moves2Part3688)
/-- Generated certificate helper. -/
noncomputable def moves2Part3690 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3692 : MoveTable := (.node moves2Part3690 moves2Part3691)
/-- Generated certificate helper. -/
noncomputable def moves2Part3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3695 : MoveTable := (.node moves2Part3693 moves2Part3694)
/-- Generated certificate helper. -/
noncomputable def moves2Part3696 : MoveTable := (.node moves2Part3692 moves2Part3695)
/-- Generated certificate helper. -/
noncomputable def moves2Part3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3699 : MoveTable := (.node moves2Part3697 moves2Part3698)
/-- Generated certificate helper. -/
noncomputable def moves2Part3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3701 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3702 : MoveTable := (.node moves2Part3700 moves2Part3701)
/-- Generated certificate helper. -/
noncomputable def moves2Part3703 : MoveTable := (.node moves2Part3699 moves2Part3702)
/-- Generated certificate helper. -/
noncomputable def moves2Part3704 : MoveTable := (.node moves2Part3696 moves2Part3703)
/-- Generated certificate helper. -/
noncomputable def moves2Part3705 : MoveTable := (.node moves2Part3689 moves2Part3704)
/-- Generated certificate helper. -/
noncomputable def moves2Part3706 : MoveTable := (.node moves2Part3674 moves2Part3705)
/-- Generated certificate helper. -/
noncomputable def moves2Part3707 : MoveTable := (.node moves2Part3643 moves2Part3706)
/-- Generated certificate helper. -/
noncomputable def moves2Part3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3709 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3710 : MoveTable := (.node moves2Part3708 moves2Part3709)
/-- Generated certificate helper. -/
noncomputable def moves2Part3711 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3713 : MoveTable := (.node moves2Part3711 moves2Part3712)
/-- Generated certificate helper. -/
noncomputable def moves2Part3714 : MoveTable := (.node moves2Part3710 moves2Part3713)
/-- Generated certificate helper. -/
noncomputable def moves2Part3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3717 : MoveTable := (.node moves2Part3715 moves2Part3716)
/-- Generated certificate helper. -/
noncomputable def moves2Part3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3720 : MoveTable := (.node moves2Part3718 moves2Part3719)
/-- Generated certificate helper. -/
noncomputable def moves2Part3721 : MoveTable := (.node moves2Part3717 moves2Part3720)
/-- Generated certificate helper. -/
noncomputable def moves2Part3722 : MoveTable := (.node moves2Part3714 moves2Part3721)
/-- Generated certificate helper. -/
noncomputable def moves2Part3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3724 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3725 : MoveTable := (.node moves2Part3723 moves2Part3724)
/-- Generated certificate helper. -/
noncomputable def moves2Part3726 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3728 : MoveTable := (.node moves2Part3726 moves2Part3727)
/-- Generated certificate helper. -/
noncomputable def moves2Part3729 : MoveTable := (.node moves2Part3725 moves2Part3728)
/-- Generated certificate helper. -/
noncomputable def moves2Part3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3732 : MoveTable := (.node moves2Part3730 moves2Part3731)
/-- Generated certificate helper. -/
noncomputable def moves2Part3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3735 : MoveTable := (.node moves2Part3733 moves2Part3734)
/-- Generated certificate helper. -/
noncomputable def moves2Part3736 : MoveTable := (.node moves2Part3732 moves2Part3735)
/-- Generated certificate helper. -/
noncomputable def moves2Part3737 : MoveTable := (.node moves2Part3729 moves2Part3736)
/-- Generated certificate helper. -/
noncomputable def moves2Part3738 : MoveTable := (.node moves2Part3722 moves2Part3737)
/-- Generated certificate helper. -/
noncomputable def moves2Part3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3741 : MoveTable := (.node moves2Part3739 moves2Part3740)
/-- Generated certificate helper. -/
noncomputable def moves2Part3742 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3744 : MoveTable := (.node moves2Part3742 moves2Part3743)
/-- Generated certificate helper. -/
noncomputable def moves2Part3745 : MoveTable := (.node moves2Part3741 moves2Part3744)
/-- Generated certificate helper. -/
noncomputable def moves2Part3746 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3748 : MoveTable := (.node moves2Part3746 moves2Part3747)
/-- Generated certificate helper. -/
noncomputable def moves2Part3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3751 : MoveTable := (.node moves2Part3749 moves2Part3750)
/-- Generated certificate helper. -/
noncomputable def moves2Part3752 : MoveTable := (.node moves2Part3748 moves2Part3751)
/-- Generated certificate helper. -/
noncomputable def moves2Part3753 : MoveTable := (.node moves2Part3745 moves2Part3752)
/-- Generated certificate helper. -/
noncomputable def moves2Part3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3756 : MoveTable := (.node moves2Part3754 moves2Part3755)
/-- Generated certificate helper. -/
noncomputable def moves2Part3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3759 : MoveTable := (.node moves2Part3757 moves2Part3758)
/-- Generated certificate helper. -/
noncomputable def moves2Part3760 : MoveTable := (.node moves2Part3756 moves2Part3759)
/-- Generated certificate helper. -/
noncomputable def moves2Part3761 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3763 : MoveTable := (.node moves2Part3761 moves2Part3762)
/-- Generated certificate helper. -/
noncomputable def moves2Part3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3766 : MoveTable := (.node moves2Part3764 moves2Part3765)
/-- Generated certificate helper. -/
noncomputable def moves2Part3767 : MoveTable := (.node moves2Part3763 moves2Part3766)
/-- Generated certificate helper. -/
noncomputable def moves2Part3768 : MoveTable := (.node moves2Part3760 moves2Part3767)
/-- Generated certificate helper. -/
noncomputable def moves2Part3769 : MoveTable := (.node moves2Part3753 moves2Part3768)
/-- Generated certificate helper. -/
noncomputable def moves2Part3770 : MoveTable := (.node moves2Part3738 moves2Part3769)
/-- Generated certificate helper. -/
noncomputable def moves2Part3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3773 : MoveTable := (.node moves2Part3771 moves2Part3772)
/-- Generated certificate helper. -/
noncomputable def moves2Part3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3776 : MoveTable := (.node moves2Part3774 moves2Part3775)
/-- Generated certificate helper. -/
noncomputable def moves2Part3777 : MoveTable := (.node moves2Part3773 moves2Part3776)
/-- Generated certificate helper. -/
noncomputable def moves2Part3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3779 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3780 : MoveTable := (.node moves2Part3778 moves2Part3779)
/-- Generated certificate helper. -/
noncomputable def moves2Part3781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3783 : MoveTable := (.node moves2Part3781 moves2Part3782)
/-- Generated certificate helper. -/
noncomputable def moves2Part3784 : MoveTable := (.node moves2Part3780 moves2Part3783)
/-- Generated certificate helper. -/
noncomputable def moves2Part3785 : MoveTable := (.node moves2Part3777 moves2Part3784)
/-- Generated certificate helper. -/
noncomputable def moves2Part3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3788 : MoveTable := (.node moves2Part3786 moves2Part3787)
/-- Generated certificate helper. -/
noncomputable def moves2Part3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3791 : MoveTable := (.node moves2Part3789 moves2Part3790)
/-- Generated certificate helper. -/
noncomputable def moves2Part3792 : MoveTable := (.node moves2Part3788 moves2Part3791)
/-- Generated certificate helper. -/
noncomputable def moves2Part3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3794 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3795 : MoveTable := (.node moves2Part3793 moves2Part3794)
/-- Generated certificate helper. -/
noncomputable def moves2Part3796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3798 : MoveTable := (.node moves2Part3796 moves2Part3797)
/-- Generated certificate helper. -/
noncomputable def moves2Part3799 : MoveTable := (.node moves2Part3795 moves2Part3798)
/-- Generated certificate helper. -/
noncomputable def moves2Part3800 : MoveTable := (.node moves2Part3792 moves2Part3799)
/-- Generated certificate helper. -/
noncomputable def moves2Part3801 : MoveTable := (.node moves2Part3785 moves2Part3800)
/-- Generated certificate helper. -/
noncomputable def moves2Part3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3804 : MoveTable := (.node moves2Part3802 moves2Part3803)
/-- Generated certificate helper. -/
noncomputable def moves2Part3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3807 : MoveTable := (.node moves2Part3805 moves2Part3806)
/-- Generated certificate helper. -/
noncomputable def moves2Part3808 : MoveTable := (.node moves2Part3804 moves2Part3807)
/-- Generated certificate helper. -/
noncomputable def moves2Part3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3810 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3811 : MoveTable := (.node moves2Part3809 moves2Part3810)
/-- Generated certificate helper. -/
noncomputable def moves2Part3812 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3814 : MoveTable := (.node moves2Part3812 moves2Part3813)
/-- Generated certificate helper. -/
noncomputable def moves2Part3815 : MoveTable := (.node moves2Part3811 moves2Part3814)
/-- Generated certificate helper. -/
noncomputable def moves2Part3816 : MoveTable := (.node moves2Part3808 moves2Part3815)
/-- Generated certificate helper. -/
noncomputable def moves2Part3817 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3819 : MoveTable := (.node moves2Part3817 moves2Part3818)
/-- Generated certificate helper. -/
noncomputable def moves2Part3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3822 : MoveTable := (.node moves2Part3820 moves2Part3821)
/-- Generated certificate helper. -/
noncomputable def moves2Part3823 : MoveTable := (.node moves2Part3819 moves2Part3822)
/-- Generated certificate helper. -/
noncomputable def moves2Part3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3825 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3826 : MoveTable := (.node moves2Part3824 moves2Part3825)
/-- Generated certificate helper. -/
noncomputable def moves2Part3827 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3829 : MoveTable := (.node moves2Part3827 moves2Part3828)
/-- Generated certificate helper. -/
noncomputable def moves2Part3830 : MoveTable := (.node moves2Part3826 moves2Part3829)
/-- Generated certificate helper. -/
noncomputable def moves2Part3831 : MoveTable := (.node moves2Part3823 moves2Part3830)
/-- Generated certificate helper. -/
noncomputable def moves2Part3832 : MoveTable := (.node moves2Part3816 moves2Part3831)
/-- Generated certificate helper. -/
noncomputable def moves2Part3833 : MoveTable := (.node moves2Part3801 moves2Part3832)
/-- Generated certificate helper. -/
noncomputable def moves2Part3834 : MoveTable := (.node moves2Part3770 moves2Part3833)
/-- Generated certificate helper. -/
noncomputable def moves2Part3835 : MoveTable := (.node moves2Part3707 moves2Part3834)
/-- Generated certificate helper. -/
noncomputable def moves2Part3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3837 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3838 : MoveTable := (.node moves2Part3836 moves2Part3837)
/-- Generated certificate helper. -/
noncomputable def moves2Part3839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3841 : MoveTable := (.node moves2Part3839 moves2Part3840)
/-- Generated certificate helper. -/
noncomputable def moves2Part3842 : MoveTable := (.node moves2Part3838 moves2Part3841)
/-- Generated certificate helper. -/
noncomputable def moves2Part3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3845 : MoveTable := (.node moves2Part3843 moves2Part3844)
/-- Generated certificate helper. -/
noncomputable def moves2Part3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3848 : MoveTable := (.node moves2Part3846 moves2Part3847)
/-- Generated certificate helper. -/
noncomputable def moves2Part3849 : MoveTable := (.node moves2Part3845 moves2Part3848)
/-- Generated certificate helper. -/
noncomputable def moves2Part3850 : MoveTable := (.node moves2Part3842 moves2Part3849)
/-- Generated certificate helper. -/
noncomputable def moves2Part3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3852 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3853 : MoveTable := (.node moves2Part3851 moves2Part3852)
/-- Generated certificate helper. -/
noncomputable def moves2Part3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3856 : MoveTable := (.node moves2Part3854 moves2Part3855)
/-- Generated certificate helper. -/
noncomputable def moves2Part3857 : MoveTable := (.node moves2Part3853 moves2Part3856)
/-- Generated certificate helper. -/
noncomputable def moves2Part3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3860 : MoveTable := (.node moves2Part3858 moves2Part3859)
/-- Generated certificate helper. -/
noncomputable def moves2Part3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3863 : MoveTable := (.node moves2Part3861 moves2Part3862)
/-- Generated certificate helper. -/
noncomputable def moves2Part3864 : MoveTable := (.node moves2Part3860 moves2Part3863)
/-- Generated certificate helper. -/
noncomputable def moves2Part3865 : MoveTable := (.node moves2Part3857 moves2Part3864)
/-- Generated certificate helper. -/
noncomputable def moves2Part3866 : MoveTable := (.node moves2Part3850 moves2Part3865)
/-- Generated certificate helper. -/
noncomputable def moves2Part3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3868 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3869 : MoveTable := (.node moves2Part3867 moves2Part3868)
/-- Generated certificate helper. -/
noncomputable def moves2Part3870 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3872 : MoveTable := (.node moves2Part3870 moves2Part3871)
/-- Generated certificate helper. -/
noncomputable def moves2Part3873 : MoveTable := (.node moves2Part3869 moves2Part3872)
/-- Generated certificate helper. -/
noncomputable def moves2Part3874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3876 : MoveTable := (.node moves2Part3874 moves2Part3875)
/-- Generated certificate helper. -/
noncomputable def moves2Part3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3879 : MoveTable := (.node moves2Part3877 moves2Part3878)
/-- Generated certificate helper. -/
noncomputable def moves2Part3880 : MoveTable := (.node moves2Part3876 moves2Part3879)
/-- Generated certificate helper. -/
noncomputable def moves2Part3881 : MoveTable := (.node moves2Part3873 moves2Part3880)
/-- Generated certificate helper. -/
noncomputable def moves2Part3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3883 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3884 : MoveTable := (.node moves2Part3882 moves2Part3883)
/-- Generated certificate helper. -/
noncomputable def moves2Part3885 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3887 : MoveTable := (.node moves2Part3885 moves2Part3886)
/-- Generated certificate helper. -/
noncomputable def moves2Part3888 : MoveTable := (.node moves2Part3884 moves2Part3887)
/-- Generated certificate helper. -/
noncomputable def moves2Part3889 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3891 : MoveTable := (.node moves2Part3889 moves2Part3890)
/-- Generated certificate helper. -/
noncomputable def moves2Part3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3894 : MoveTable := (.node moves2Part3892 moves2Part3893)
/-- Generated certificate helper. -/
noncomputable def moves2Part3895 : MoveTable := (.node moves2Part3891 moves2Part3894)
/-- Generated certificate helper. -/
noncomputable def moves2Part3896 : MoveTable := (.node moves2Part3888 moves2Part3895)
/-- Generated certificate helper. -/
noncomputable def moves2Part3897 : MoveTable := (.node moves2Part3881 moves2Part3896)
/-- Generated certificate helper. -/
noncomputable def moves2Part3898 : MoveTable := (.node moves2Part3866 moves2Part3897)
/-- Generated certificate helper. -/
noncomputable def moves2Part3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3901 : MoveTable := (.node moves2Part3899 moves2Part3900)
/-- Generated certificate helper. -/
noncomputable def moves2Part3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3904 : MoveTable := (.node moves2Part3902 moves2Part3903)
/-- Generated certificate helper. -/
noncomputable def moves2Part3905 : MoveTable := (.node moves2Part3901 moves2Part3904)
/-- Generated certificate helper. -/
noncomputable def moves2Part3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3908 : MoveTable := (.node moves2Part3906 moves2Part3907)
/-- Generated certificate helper. -/
noncomputable def moves2Part3909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3911 : MoveTable := (.node moves2Part3909 moves2Part3910)
/-- Generated certificate helper. -/
noncomputable def moves2Part3912 : MoveTable := (.node moves2Part3908 moves2Part3911)
/-- Generated certificate helper. -/
noncomputable def moves2Part3913 : MoveTable := (.node moves2Part3905 moves2Part3912)
/-- Generated certificate helper. -/
noncomputable def moves2Part3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3916 : MoveTable := (.node moves2Part3914 moves2Part3915)
/-- Generated certificate helper. -/
noncomputable def moves2Part3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3919 : MoveTable := (.node moves2Part3917 moves2Part3918)
/-- Generated certificate helper. -/
noncomputable def moves2Part3920 : MoveTable := (.node moves2Part3916 moves2Part3919)
/-- Generated certificate helper. -/
noncomputable def moves2Part3921 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3923 : MoveTable := (.node moves2Part3921 moves2Part3922)
/-- Generated certificate helper. -/
noncomputable def moves2Part3924 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3926 : MoveTable := (.node moves2Part3924 moves2Part3925)
/-- Generated certificate helper. -/
noncomputable def moves2Part3927 : MoveTable := (.node moves2Part3923 moves2Part3926)
/-- Generated certificate helper. -/
noncomputable def moves2Part3928 : MoveTable := (.node moves2Part3920 moves2Part3927)
/-- Generated certificate helper. -/
noncomputable def moves2Part3929 : MoveTable := (.node moves2Part3913 moves2Part3928)
/-- Generated certificate helper. -/
noncomputable def moves2Part3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3932 : MoveTable := (.node moves2Part3930 moves2Part3931)
/-- Generated certificate helper. -/
noncomputable def moves2Part3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3934 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3935 : MoveTable := (.node moves2Part3933 moves2Part3934)
/-- Generated certificate helper. -/
noncomputable def moves2Part3936 : MoveTable := (.node moves2Part3932 moves2Part3935)
/-- Generated certificate helper. -/
noncomputable def moves2Part3937 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3939 : MoveTable := (.node moves2Part3937 moves2Part3938)
/-- Generated certificate helper. -/
noncomputable def moves2Part3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3942 : MoveTable := (.node moves2Part3940 moves2Part3941)
/-- Generated certificate helper. -/
noncomputable def moves2Part3943 : MoveTable := (.node moves2Part3939 moves2Part3942)
/-- Generated certificate helper. -/
noncomputable def moves2Part3944 : MoveTable := (.node moves2Part3936 moves2Part3943)
/-- Generated certificate helper. -/
noncomputable def moves2Part3945 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3947 : MoveTable := (.node moves2Part3945 moves2Part3946)
/-- Generated certificate helper. -/
noncomputable def moves2Part3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3949 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3950 : MoveTable := (.node moves2Part3948 moves2Part3949)
/-- Generated certificate helper. -/
noncomputable def moves2Part3951 : MoveTable := (.node moves2Part3947 moves2Part3950)
/-- Generated certificate helper. -/
noncomputable def moves2Part3952 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3954 : MoveTable := (.node moves2Part3952 moves2Part3953)
/-- Generated certificate helper. -/
noncomputable def moves2Part3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3957 : MoveTable := (.node moves2Part3955 moves2Part3956)
/-- Generated certificate helper. -/
noncomputable def moves2Part3958 : MoveTable := (.node moves2Part3954 moves2Part3957)
/-- Generated certificate helper. -/
noncomputable def moves2Part3959 : MoveTable := (.node moves2Part3951 moves2Part3958)
/-- Generated certificate helper. -/
noncomputable def moves2Part3960 : MoveTable := (.node moves2Part3944 moves2Part3959)
/-- Generated certificate helper. -/
noncomputable def moves2Part3961 : MoveTable := (.node moves2Part3929 moves2Part3960)
/-- Generated certificate helper. -/
noncomputable def moves2Part3962 : MoveTable := (.node moves2Part3898 moves2Part3961)
/-- Generated certificate helper. -/
noncomputable def moves2Part3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3964 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3965 : MoveTable := (.node moves2Part3963 moves2Part3964)
/-- Generated certificate helper. -/
noncomputable def moves2Part3966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3968 : MoveTable := (.node moves2Part3966 moves2Part3967)
/-- Generated certificate helper. -/
noncomputable def moves2Part3969 : MoveTable := (.node moves2Part3965 moves2Part3968)
/-- Generated certificate helper. -/
noncomputable def moves2Part3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3971 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3972 : MoveTable := (.node moves2Part3970 moves2Part3971)
/-- Generated certificate helper. -/
noncomputable def moves2Part3973 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3975 : MoveTable := (.node moves2Part3973 moves2Part3974)
/-- Generated certificate helper. -/
noncomputable def moves2Part3976 : MoveTable := (.node moves2Part3972 moves2Part3975)
/-- Generated certificate helper. -/
noncomputable def moves2Part3977 : MoveTable := (.node moves2Part3969 moves2Part3976)
/-- Generated certificate helper. -/
noncomputable def moves2Part3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3980 : MoveTable := (.node moves2Part3978 moves2Part3979)
/-- Generated certificate helper. -/
noncomputable def moves2Part3981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3983 : MoveTable := (.node moves2Part3981 moves2Part3982)
/-- Generated certificate helper. -/
noncomputable def moves2Part3984 : MoveTable := (.node moves2Part3980 moves2Part3983)
/-- Generated certificate helper. -/
noncomputable def moves2Part3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3986 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3987 : MoveTable := (.node moves2Part3985 moves2Part3986)
/-- Generated certificate helper. -/
noncomputable def moves2Part3988 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3990 : MoveTable := (.node moves2Part3988 moves2Part3989)
/-- Generated certificate helper. -/
noncomputable def moves2Part3991 : MoveTable := (.node moves2Part3987 moves2Part3990)
/-- Generated certificate helper. -/
noncomputable def moves2Part3992 : MoveTable := (.node moves2Part3984 moves2Part3991)
/-- Generated certificate helper. -/
noncomputable def moves2Part3993 : MoveTable := (.node moves2Part3977 moves2Part3992)
/-- Generated certificate helper. -/
noncomputable def moves2Part3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3996 : MoveTable := (.node moves2Part3994 moves2Part3995)
/-- Generated certificate helper. -/
noncomputable def moves2Part3997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part3999 : MoveTable := (.node moves2Part3997 moves2Part3998)
/-- Generated certificate helper. -/
noncomputable def moves2Part4000 : MoveTable := (.node moves2Part3996 moves2Part3999)
/-- Generated certificate helper. -/
noncomputable def moves2Part4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4003 : MoveTable := (.node moves2Part4001 moves2Part4002)
/-- Generated certificate helper. -/
noncomputable def moves2Part4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4006 : MoveTable := (.node moves2Part4004 moves2Part4005)
/-- Generated certificate helper. -/
noncomputable def moves2Part4007 : MoveTable := (.node moves2Part4003 moves2Part4006)
/-- Generated certificate helper. -/
noncomputable def moves2Part4008 : MoveTable := (.node moves2Part4000 moves2Part4007)
/-- Generated certificate helper. -/
noncomputable def moves2Part4009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4011 : MoveTable := (.node moves2Part4009 moves2Part4010)
/-- Generated certificate helper. -/
noncomputable def moves2Part4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4014 : MoveTable := (.node moves2Part4012 moves2Part4013)
/-- Generated certificate helper. -/
noncomputable def moves2Part4015 : MoveTable := (.node moves2Part4011 moves2Part4014)
/-- Generated certificate helper. -/
noncomputable def moves2Part4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4018 : MoveTable := (.node moves2Part4016 moves2Part4017)
/-- Generated certificate helper. -/
noncomputable def moves2Part4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4021 : MoveTable := (.node moves2Part4019 moves2Part4020)
/-- Generated certificate helper. -/
noncomputable def moves2Part4022 : MoveTable := (.node moves2Part4018 moves2Part4021)
/-- Generated certificate helper. -/
noncomputable def moves2Part4023 : MoveTable := (.node moves2Part4015 moves2Part4022)
/-- Generated certificate helper. -/
noncomputable def moves2Part4024 : MoveTable := (.node moves2Part4008 moves2Part4023)
/-- Generated certificate helper. -/
noncomputable def moves2Part4025 : MoveTable := (.node moves2Part3993 moves2Part4024)
/-- Generated certificate helper. -/
noncomputable def moves2Part4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4027 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4028 : MoveTable := (.node moves2Part4026 moves2Part4027)
/-- Generated certificate helper. -/
noncomputable def moves2Part4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4031 : MoveTable := (.node moves2Part4029 moves2Part4030)
/-- Generated certificate helper. -/
noncomputable def moves2Part4032 : MoveTable := (.node moves2Part4028 moves2Part4031)
/-- Generated certificate helper. -/
noncomputable def moves2Part4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4035 : MoveTable := (.node moves2Part4033 moves2Part4034)
/-- Generated certificate helper. -/
noncomputable def moves2Part4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4038 : MoveTable := (.node moves2Part4036 moves2Part4037)
/-- Generated certificate helper. -/
noncomputable def moves2Part4039 : MoveTable := (.node moves2Part4035 moves2Part4038)
/-- Generated certificate helper. -/
noncomputable def moves2Part4040 : MoveTable := (.node moves2Part4032 moves2Part4039)
/-- Generated certificate helper. -/
noncomputable def moves2Part4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4042 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4043 : MoveTable := (.node moves2Part4041 moves2Part4042)
/-- Generated certificate helper. -/
noncomputable def moves2Part4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4046 : MoveTable := (.node moves2Part4044 moves2Part4045)
/-- Generated certificate helper. -/
noncomputable def moves2Part4047 : MoveTable := (.node moves2Part4043 moves2Part4046)
/-- Generated certificate helper. -/
noncomputable def moves2Part4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4050 : MoveTable := (.node moves2Part4048 moves2Part4049)
/-- Generated certificate helper. -/
noncomputable def moves2Part4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4053 : MoveTable := (.node moves2Part4051 moves2Part4052)
/-- Generated certificate helper. -/
noncomputable def moves2Part4054 : MoveTable := (.node moves2Part4050 moves2Part4053)
/-- Generated certificate helper. -/
noncomputable def moves2Part4055 : MoveTable := (.node moves2Part4047 moves2Part4054)
/-- Generated certificate helper. -/
noncomputable def moves2Part4056 : MoveTable := (.node moves2Part4040 moves2Part4055)
/-- Generated certificate helper. -/
noncomputable def moves2Part4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4059 : MoveTable := (.node moves2Part4057 moves2Part4058)
/-- Generated certificate helper. -/
noncomputable def moves2Part4060 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4062 : MoveTable := (.node moves2Part4060 moves2Part4061)
/-- Generated certificate helper. -/
noncomputable def moves2Part4063 : MoveTable := (.node moves2Part4059 moves2Part4062)
/-- Generated certificate helper. -/
noncomputable def moves2Part4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4066 : MoveTable := (.node moves2Part4064 moves2Part4065)
/-- Generated certificate helper. -/
noncomputable def moves2Part4067 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4069 : MoveTable := (.node moves2Part4067 moves2Part4068)
/-- Generated certificate helper. -/
noncomputable def moves2Part4070 : MoveTable := (.node moves2Part4066 moves2Part4069)
/-- Generated certificate helper. -/
noncomputable def moves2Part4071 : MoveTable := (.node moves2Part4063 moves2Part4070)
/-- Generated certificate helper. -/
noncomputable def moves2Part4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4074 : MoveTable := (.node moves2Part4072 moves2Part4073)
/-- Generated certificate helper. -/
noncomputable def moves2Part4075 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4077 : MoveTable := (.node moves2Part4075 moves2Part4076)
/-- Generated certificate helper. -/
noncomputable def moves2Part4078 : MoveTable := (.node moves2Part4074 moves2Part4077)
/-- Generated certificate helper. -/
noncomputable def moves2Part4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4081 : MoveTable := (.node moves2Part4079 moves2Part4080)
/-- Generated certificate helper. -/
noncomputable def moves2Part4082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves2Part4084 : MoveTable := (.node moves2Part4082 moves2Part4083)
/-- Generated certificate helper. -/
noncomputable def moves2Part4085 : MoveTable := (.node moves2Part4081 moves2Part4084)
/-- Generated certificate helper. -/
noncomputable def moves2Part4086 : MoveTable := (.node moves2Part4078 moves2Part4085)
/-- Generated certificate helper. -/
noncomputable def moves2Part4087 : MoveTable := (.node moves2Part4071 moves2Part4086)
/-- Generated certificate helper. -/
noncomputable def moves2Part4088 : MoveTable := (.node moves2Part4056 moves2Part4087)
/-- Generated certificate helper. -/
noncomputable def moves2Part4089 : MoveTable := (.node moves2Part4025 moves2Part4088)
/-- Generated certificate helper. -/
noncomputable def moves2Part4090 : MoveTable := (.node moves2Part3962 moves2Part4089)
/-- Generated certificate helper. -/
noncomputable def moves2Part4091 : MoveTable := (.node moves2Part3835 moves2Part4090)
/-- Generated certificate helper. -/
noncomputable def moves2Part4092 : MoveTable := (.node moves2Part3580 moves2Part4091)
/-- Generated certificate helper. -/
noncomputable def moves2Part4093 : MoveTable := (.node moves2Part3069 moves2Part4092)
/-- Generated certificate helper. -/
noncomputable def moves2Part4094 : MoveTable := (.node moves2Part2046 moves2Part4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves2Part4094
private theorem moves_x0 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 0 k l (moves.get 11 (0 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x1 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 1 k l (moves.get 11 (1 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x2 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 2 k l (moves.get 11 (2 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x3 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 3 k l (moves.get 11 (3 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x4 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 4 k l (moves.get 11 (4 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x5 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 5 k l (moves.get 11 (5 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x6 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 6 k l (moves.get 11 (6 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x7 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 7 k l (moves.get 11 (7 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x8 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 8 k l (moves.get 11 (8 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x9 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 9 k l (moves.get 11 (9 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x10 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 10 k l (moves.get 11 (10 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x11 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs23
  k).length).all (fun l => validMove 17 23 dirs17 dirs23 11 k l (moves.get 11 (11 * 128 + k * 32 +
  l)))) = true := by decide +kernel

theorem moves_ok : validMoveTable 17 23 dirs17 dirs23 moves = true := by
  unfold validMoveTable
  rw [List.all_eq_true]
  intro ix hix
  rw [List.mem_range] at hix
  have h12 : ix = 0 ∨ ix = 1 ∨ ix = 2 ∨ ix = 3 ∨ ix = 4 ∨ ix = 5 ∨ ix = 6 ∨ ix = 7 ∨ ix = 8 ∨ ix =
    9 ∨ ix = 10 ∨ ix = 11 := by omega
  rcases h12 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact moves_x0
  · exact moves_x1
  · exact moves_x2
  · exact moves_x3
  · exact moves_x4
  · exact moves_x5
  · exact moves_x6
  · exact moves_x7
  · exact moves_x8
  · exact moves_x9
  · exact moves_x10
  · exact moves_x11

end Sun273568.Quad.Prune2
