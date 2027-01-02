/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568Field19
public import LeanPool.SunFourSquareCubic.A273568Field23

/-! # Quad Moves5 -/

@[expose] public section

namespace Sun273568.Quad.Prune5
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Field



/-- The moves data for the quad moves5 construction. -/
noncomputable def moves5Part0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x98d45338e94458b6be0291001,
    0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x270d, 0x5b08231d129a54d73c31040a3, 0x8cc27b2eed022099098ea0c8532aaf⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0002 : MoveTable := (.node moves5Part0000 moves5Part0001)
/-- Generated certificate helper. -/
noncomputable def moves5Part0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1118b920e66a93319600885ee, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0),
    ((-1, -2, -2), (2, 1, -2), (2, -2, 1)), 0, 0x1b1a, 0x2a87349dc65b22808092141ed,
    0x5c27595b1359ee51114848624d593⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0005 : MoveTable := (.node moves5Part0003 moves5Part0004)
/-- Generated certificate helper. -/
noncomputable def moves5Part0006 : MoveTable := (.node moves5Part0002 moves5Part0005)
/-- Generated certificate helper. -/
noncomputable def moves5Part0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0009 : MoveTable := (.node moves5Part0007 moves5Part0008)
/-- Generated certificate helper. -/
noncomputable def moves5Part0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0012 : MoveTable := (.node moves5Part0010 moves5Part0011)
/-- Generated certificate helper. -/
noncomputable def moves5Part0013 : MoveTable := (.node moves5Part0009 moves5Part0012)
/-- Generated certificate helper. -/
noncomputable def moves5Part0014 : MoveTable := (.node moves5Part0006 moves5Part0013)
/-- Generated certificate helper. -/
noncomputable def moves5Part0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0017 : MoveTable := (.node moves5Part0015 moves5Part0016)
/-- Generated certificate helper. -/
noncomputable def moves5Part0018 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0020 : MoveTable := (.node moves5Part0018 moves5Part0019)
/-- Generated certificate helper. -/
noncomputable def moves5Part0021 : MoveTable := (.node moves5Part0017 moves5Part0020)
/-- Generated certificate helper. -/
noncomputable def moves5Part0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0024 : MoveTable := (.node moves5Part0022 moves5Part0023)
/-- Generated certificate helper. -/
noncomputable def moves5Part0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0027 : MoveTable := (.node moves5Part0025 moves5Part0026)
/-- Generated certificate helper. -/
noncomputable def moves5Part0028 : MoveTable := (.node moves5Part0024 moves5Part0027)
/-- Generated certificate helper. -/
noncomputable def moves5Part0029 : MoveTable := (.node moves5Part0021 moves5Part0028)
/-- Generated certificate helper. -/
noncomputable def moves5Part0030 : MoveTable := (.node moves5Part0014 moves5Part0029)
/-- Generated certificate helper. -/
noncomputable def moves5Part0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0033 : MoveTable := (.node moves5Part0031 moves5Part0032)
/-- Generated certificate helper. -/
noncomputable def moves5Part0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0035 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0036 : MoveTable := (.node moves5Part0034 moves5Part0035)
/-- Generated certificate helper. -/
noncomputable def moves5Part0037 : MoveTable := (.node moves5Part0033 moves5Part0036)
/-- Generated certificate helper. -/
noncomputable def moves5Part0038 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0040 : MoveTable := (.node moves5Part0038 moves5Part0039)
/-- Generated certificate helper. -/
noncomputable def moves5Part0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0043 : MoveTable := (.node moves5Part0041 moves5Part0042)
/-- Generated certificate helper. -/
noncomputable def moves5Part0044 : MoveTable := (.node moves5Part0040 moves5Part0043)
/-- Generated certificate helper. -/
noncomputable def moves5Part0045 : MoveTable := (.node moves5Part0037 moves5Part0044)
/-- Generated certificate helper. -/
noncomputable def moves5Part0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0048 : MoveTable := (.node moves5Part0046 moves5Part0047)
/-- Generated certificate helper. -/
noncomputable def moves5Part0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0050 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0051 : MoveTable := (.node moves5Part0049 moves5Part0050)
/-- Generated certificate helper. -/
noncomputable def moves5Part0052 : MoveTable := (.node moves5Part0048 moves5Part0051)
/-- Generated certificate helper. -/
noncomputable def moves5Part0053 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0055 : MoveTable := (.node moves5Part0053 moves5Part0054)
/-- Generated certificate helper. -/
noncomputable def moves5Part0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0058 : MoveTable := (.node moves5Part0056 moves5Part0057)
/-- Generated certificate helper. -/
noncomputable def moves5Part0059 : MoveTable := (.node moves5Part0055 moves5Part0058)
/-- Generated certificate helper. -/
noncomputable def moves5Part0060 : MoveTable := (.node moves5Part0052 moves5Part0059)
/-- Generated certificate helper. -/
noncomputable def moves5Part0061 : MoveTable := (.node moves5Part0045 moves5Part0060)
/-- Generated certificate helper. -/
noncomputable def moves5Part0062 : MoveTable := (.node moves5Part0030 moves5Part0061)
/-- Generated certificate helper. -/
noncomputable def moves5Part0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90, 0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x1152022c66706274324f6cd50,
    0x53a0d18a3535a893dd855bd019c880⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0065 : MoveTable := (.node moves5Part0063 moves5Part0064)
/-- Generated certificate helper. -/
noncomputable def moves5Part0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4, 0, 3)), 0x39, 0, 0x24a230d643c42e82a6d7c988, 0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0067 : MoveTable := (.leaf (⟨7, 2, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (4, 3, 0)), 0xd2, 0, 0x2046851ca201a4d8326f4add1,
    0x5d10361cd503e020ce2ab91366c9c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0068 : MoveTable := (.node moves5Part0066 moves5Part0067)
/-- Generated certificate helper. -/
noncomputable def moves5Part0069 : MoveTable := (.node moves5Part0065 moves5Part0068)
/-- Generated certificate helper. -/
noncomputable def moves5Part0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0, 0), (0,
    -4, 3), (0, 3, 4)), 0x4e, 0, 0x38c804292b639af9985191430, 0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0,
    0x52d09088a694e113b1a3239e0, 0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0072 : MoveTable := (.node moves5Part0070 moves5Part0071)
/-- Generated certificate helper. -/
noncomputable def moves5Part0073 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0075 : MoveTable := (.node moves5Part0073 moves5Part0074)
/-- Generated certificate helper. -/
noncomputable def moves5Part0076 : MoveTable := (.node moves5Part0072 moves5Part0075)
/-- Generated certificate helper. -/
noncomputable def moves5Part0077 : MoveTable := (.node moves5Part0069 moves5Part0076)
/-- Generated certificate helper. -/
noncomputable def moves5Part0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0080 : MoveTable := (.node moves5Part0078 moves5Part0079)
/-- Generated certificate helper. -/
noncomputable def moves5Part0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0083 : MoveTable := (.node moves5Part0081 moves5Part0082)
/-- Generated certificate helper. -/
noncomputable def moves5Part0084 : MoveTable := (.node moves5Part0080 moves5Part0083)
/-- Generated certificate helper. -/
noncomputable def moves5Part0085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0087 : MoveTable := (.node moves5Part0085 moves5Part0086)
/-- Generated certificate helper. -/
noncomputable def moves5Part0088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0090 : MoveTable := (.node moves5Part0088 moves5Part0089)
/-- Generated certificate helper. -/
noncomputable def moves5Part0091 : MoveTable := (.node moves5Part0087 moves5Part0090)
/-- Generated certificate helper. -/
noncomputable def moves5Part0092 : MoveTable := (.node moves5Part0084 moves5Part0091)
/-- Generated certificate helper. -/
noncomputable def moves5Part0093 : MoveTable := (.node moves5Part0077 moves5Part0092)
/-- Generated certificate helper. -/
noncomputable def moves5Part0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0096 : MoveTable := (.node moves5Part0094 moves5Part0095)
/-- Generated certificate helper. -/
noncomputable def moves5Part0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0099 : MoveTable := (.node moves5Part0097 moves5Part0098)
/-- Generated certificate helper. -/
noncomputable def moves5Part0100 : MoveTable := (.node moves5Part0096 moves5Part0099)
/-- Generated certificate helper. -/
noncomputable def moves5Part0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0103 : MoveTable := (.node moves5Part0101 moves5Part0102)
/-- Generated certificate helper. -/
noncomputable def moves5Part0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0106 : MoveTable := (.node moves5Part0104 moves5Part0105)
/-- Generated certificate helper. -/
noncomputable def moves5Part0107 : MoveTable := (.node moves5Part0103 moves5Part0106)
/-- Generated certificate helper. -/
noncomputable def moves5Part0108 : MoveTable := (.node moves5Part0100 moves5Part0107)
/-- Generated certificate helper. -/
noncomputable def moves5Part0109 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0111 : MoveTable := (.node moves5Part0109 moves5Part0110)
/-- Generated certificate helper. -/
noncomputable def moves5Part0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0114 : MoveTable := (.node moves5Part0112 moves5Part0113)
/-- Generated certificate helper. -/
noncomputable def moves5Part0115 : MoveTable := (.node moves5Part0111 moves5Part0114)
/-- Generated certificate helper. -/
noncomputable def moves5Part0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0118 : MoveTable := (.node moves5Part0116 moves5Part0117)
/-- Generated certificate helper. -/
noncomputable def moves5Part0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0121 : MoveTable := (.node moves5Part0119 moves5Part0120)
/-- Generated certificate helper. -/
noncomputable def moves5Part0122 : MoveTable := (.node moves5Part0118 moves5Part0121)
/-- Generated certificate helper. -/
noncomputable def moves5Part0123 : MoveTable := (.node moves5Part0115 moves5Part0122)
/-- Generated certificate helper. -/
noncomputable def moves5Part0124 : MoveTable := (.node moves5Part0108 moves5Part0123)
/-- Generated certificate helper. -/
noncomputable def moves5Part0125 : MoveTable := (.node moves5Part0093 moves5Part0124)
/-- Generated certificate helper. -/
noncomputable def moves5Part0126 : MoveTable := (.node moves5Part0062 moves5Part0125)
/-- Generated certificate helper. -/
noncomputable def moves5Part0127 : MoveTable := (.leaf (⟨3, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x8aa48bcce6a098072ead0d8837a4b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0128 : MoveTable := (.leaf (⟨0, 6, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6), (6,
    6, 17)), 0x4e, 0x4ad1, 0, 0x15d8a190d1939a879e6500614aaec9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0129 : MoveTable := (.node moves5Part0127 moves5Part0128)
/-- Generated certificate helper. -/
noncomputable def moves5Part0130 : MoveTable := (.leaf (⟨4, 7, (18, 0,
    0), ((-1, 6, 18), (-18, -6, 1), (-6, 17, -6)), 0x72, 0x5313, 0,
    0x64827a41554388b8cd25136efb00c3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0131 : MoveTable := (.leaf (⟨11, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0132 : MoveTable := (.node moves5Part0130 moves5Part0131)
/-- Generated certificate helper. -/
noncomputable def moves5Part0133 : MoveTable := (.node moves5Part0129 moves5Part0132)
/-- Generated certificate helper. -/
noncomputable def moves5Part0134 : MoveTable := (.leaf (⟨11, 7, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (6, 17, 6)), 0x27, 0x28711, 0,
    0x689f7058669c4a972164930e1852aa⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0135 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 6, 18), (18, -6,
    1), (6,
    17, -6)), 0x8d, 0x56a1, 0, 0xaaa143864c591c82a671198167dda2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0136 : MoveTable := (.node moves5Part0134 moves5Part0135)
/-- Generated certificate helper. -/
noncomputable def moves5Part0137 : MoveTable := (.leaf (⟨0, 1, (18, 0,
    0), ((-1, -18, 6), (18, 1, 6), (-6, 6, 17)), 0x4e, 0x1c445, 0,
    0xb04644be055b9b51500c545129dcc7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0138 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((-1, -18, -6), (18, 1,
    -6),
    (-6, 6, -17)), 0x1b, 0x2340d, 0, 0x31e7744951030546d56e8152f192c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0139 : MoveTable := (.node moves5Part0137 moves5Part0138)
/-- Generated certificate helper. -/
noncomputable def moves5Part0140 : MoveTable := (.node moves5Part0136 moves5Part0139)
/-- Generated certificate helper. -/
noncomputable def moves5Part0141 : MoveTable := (.node moves5Part0133 moves5Part0140)
/-- Generated certificate helper. -/
noncomputable def moves5Part0142 : MoveTable := (.leaf (⟨7, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0143 : MoveTable := (.leaf (⟨8, 8, (10, 0, 0), ((-17, 6, -6), (6, -1,
    -18),
    (6, 18, 1)), 0x4e, 0x1a868, 0, 0xbd6933acb14248a7d9ae3485000c2c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0144 : MoveTable := (.node moves5Part0142 moves5Part0143)
/-- Generated certificate helper. -/
noncomputable def moves5Part0145 : MoveTable := (.leaf (⟨8, 8, (9,
    0, 0), ((17, 6, -6), (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0,
    0x895679d2b751128736cf6046080a46⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0146 : MoveTable := (.leaf (⟨7, 11, (9, 0, 0), ((17, 6, 6), (6, 1,
    -18), (6,
    -18, 1)), 0x1b, 0x86ac, 0, 0xa86e521de68b1ae52d2394293402c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0147 : MoveTable := (.node moves5Part0145 moves5Part0146)
/-- Generated certificate helper. -/
noncomputable def moves5Part0148 : MoveTable := (.node moves5Part0144 moves5Part0147)
/-- Generated certificate helper. -/
noncomputable def moves5Part0149 : MoveTable := (.leaf (⟨5, 12,
    (5, 0, 0), ((-15, -10, -6), (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x6424f1d576a11b7898e14a80e98905⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0150 : MoveTable := (.leaf (⟨6, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x93, 0x11163, 0, 0x89d8b214084985690e740d5ed83aea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0151 : MoveTable := (.node moves5Part0149 moves5Part0150)
/-- Generated certificate helper. -/
noncomputable def moves5Part0152 : MoveTable := (.leaf (⟨6, 17,
    (14, 0, 0), ((15, -6, 10), (6, -10, -15), (10, 15, -6)), 0xc6, 0x11728, 0,
    0x400a45b0f1b08c9a4c7255dd06bea1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0153 : MoveTable := (.leaf (⟨5, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15),
    (6, 15, -10)), 0x1e, 0x1888d, 0, 0xb2ea37ca0cbb49409cd12a05370149⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0154 : MoveTable := (.node moves5Part0152 moves5Part0153)
/-- Generated certificate helper. -/
noncomputable def moves5Part0155 : MoveTable := (.node moves5Part0151 moves5Part0154)
/-- Generated certificate helper. -/
noncomputable def moves5Part0156 : MoveTable := (.node moves5Part0148 moves5Part0155)
/-- Generated certificate helper. -/
noncomputable def moves5Part0157 : MoveTable := (.node moves5Part0141 moves5Part0156)
/-- Generated certificate helper. -/
noncomputable def moves5Part0158 : MoveTable := (.leaf (⟨3, 19, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (-6, -15, -10)), 0x1e, 0x3a8c,
    0, 0x63d16a166e81ef19082b329241d40d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0159 : MoveTable := (.leaf (⟨2, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15,
    -6), (-6, -10, 15)), 0x36, 0x1832a, 0, 0x9ae8f6b05185ec035505228e172643⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0160 : MoveTable := (.node moves5Part0158 moves5Part0159)
/-- Generated certificate helper. -/
noncomputable def moves5Part0161 : MoveTable := (.leaf (⟨2,
    16, (14, 0, 0), ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0x8898d7d17305af02a2a61c92e09d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0162 : MoveTable := (.leaf (⟨3, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15),
    (6, -15, -10)), 0xb4, 0x3855, 0, 0x74cb4b21ec8dcf058452682a322546⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0163 : MoveTable := (.node moves5Part0161 moves5Part0162)
/-- Generated certificate helper. -/
noncomputable def moves5Part0164 : MoveTable := (.node moves5Part0160 moves5Part0163)
/-- Generated certificate helper. -/
noncomputable def moves5Part0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0167 : MoveTable := (.node moves5Part0165 moves5Part0166)
/-- Generated certificate helper. -/
noncomputable def moves5Part0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0169 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0170 : MoveTable := (.node moves5Part0168 moves5Part0169)
/-- Generated certificate helper. -/
noncomputable def moves5Part0171 : MoveTable := (.node moves5Part0167 moves5Part0170)
/-- Generated certificate helper. -/
noncomputable def moves5Part0172 : MoveTable := (.node moves5Part0164 moves5Part0171)
/-- Generated certificate helper. -/
noncomputable def moves5Part0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0175 : MoveTable := (.node moves5Part0173 moves5Part0174)
/-- Generated certificate helper. -/
noncomputable def moves5Part0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0178 : MoveTable := (.node moves5Part0176 moves5Part0177)
/-- Generated certificate helper. -/
noncomputable def moves5Part0179 : MoveTable := (.node moves5Part0175 moves5Part0178)
/-- Generated certificate helper. -/
noncomputable def moves5Part0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0181 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0182 : MoveTable := (.node moves5Part0180 moves5Part0181)
/-- Generated certificate helper. -/
noncomputable def moves5Part0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0185 : MoveTable := (.node moves5Part0183 moves5Part0184)
/-- Generated certificate helper. -/
noncomputable def moves5Part0186 : MoveTable := (.node moves5Part0182 moves5Part0185)
/-- Generated certificate helper. -/
noncomputable def moves5Part0187 : MoveTable := (.node moves5Part0179 moves5Part0186)
/-- Generated certificate helper. -/
noncomputable def moves5Part0188 : MoveTable := (.node moves5Part0172 moves5Part0187)
/-- Generated certificate helper. -/
noncomputable def moves5Part0189 : MoveTable := (.node moves5Part0157 moves5Part0188)
/-- Generated certificate helper. -/
noncomputable def moves5Part0190 : MoveTable := (.leaf (⟨8, 19, (8, 0, 0),
    ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0x688063a5f362e5020c31521c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0191 : MoveTable := (.leaf (⟨9, 0, (15, 0, 0), ((-3, 14, -18), (22,
    -3, -6), (6, 18, 13)), 0x4b, 0xca83,
    0xb5734b10453862019e5844f2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0192 : MoveTable := (.node moves5Part0190 moves5Part0191)
/-- Generated certificate helper. -/
noncomputable def moves5Part0193 : MoveTable := (.leaf (⟨11, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6,
    3), (-6, 13, -18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0194 : MoveTable := (.leaf (⟨10, 5, (8, 0,
    0), ((3, -6, 22), (18, -13, -6), (14, 18, 3)), 0x93, 0xc615, 0xc4e38198874dea582452092d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0195 : MoveTable := (.node moves5Part0193 moves5Part0194)
/-- Generated certificate helper. -/
noncomputable def moves5Part0196 : MoveTable := (.node moves5Part0192 moves5Part0195)
/-- Generated certificate helper. -/
noncomputable def moves5Part0197 : MoveTable := (.leaf (⟨10, 5, (15, 0, 0), ((-3, -6, 22), (-18,
    -13, -6), (-14, 18, 3)),
    0xc6, 0xca83, 0x19e21430d053e6e6a4442c80b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0198 : MoveTable := (.leaf (⟨11, 7, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (6, 13, -18)), 0x63, 0x1422b, 0x41a0e5a86f224ad9b00788642, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0199 : MoveTable := (.node moves5Part0197 moves5Part0198)
/-- Generated certificate helper. -/
noncomputable def moves5Part0200 : MoveTable := (.leaf (⟨9, 0,
    (8, 0, 0), ((3, 14, -18), (-22, -3, -6), (-6, 18, 13)), 0xe1, 0xc615,
    0x9ada12218910dca91e302bcc0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0201 : MoveTable := (.leaf (⟨8, 19, (15, 0, 0), ((-3, -22, -6), (-18,
    6, -13),
    (14, 3, -18)), 0x78, 0x15119, 0x3004d9bd278496c2b90a88464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0202 : MoveTable := (.node moves5Part0200 moves5Part0201)
/-- Generated certificate helper. -/
noncomputable def moves5Part0203 : MoveTable := (.node moves5Part0199 moves5Part0202)
/-- Generated certificate helper. -/
noncomputable def moves5Part0204 : MoveTable := (.node moves5Part0196 moves5Part0203)
/-- Generated certificate helper. -/
noncomputable def moves5Part0205 : MoveTable := (.leaf (⟨7, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0206 : MoveTable := (.leaf (⟨9, 8, (16, 0, 0), ((13, -6, 18), (-18, 3,
    14), (-6,
    -22, -3)), 0x27, 0x2909c, 0x9c605588814b548349c038dec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0207 : MoveTable := (.node moves5Part0205 moves5Part0206)
/-- Generated certificate helper. -/
noncomputable def moves5Part0208 : MoveTable := (.leaf (⟨9, 8, (7, 0, 0),
    ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0209 : MoveTable := (.leaf (⟨7, 10, (16, 0, 0), ((13, 18, 6), (6, 3,
    -22), (-18, 14, -3)), 0x27, 0x2b10a,
    0x944303a4465a14c1bda574c04, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0210 : MoveTable := (.node moves5Part0208 moves5Part0209)
/-- Generated certificate helper. -/
noncomputable def moves5Part0211 : MoveTable := (.node moves5Part0207 moves5Part0210)
/-- Generated certificate helper. -/
noncomputable def moves5Part0212 : MoveTable := (.leaf (⟨10, 9, (16, 0, 0), ((13, 6, 18),
    (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0x50025946664256f7348760c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0213 : MoveTable := (.leaf (⟨0, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0214 : MoveTable := (.node moves5Part0212 moves5Part0213)
/-- Generated certificate helper. -/
noncomputable def moves5Part0215 : MoveTable := (.leaf (⟨0, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14,
    3), (-6, 3, 22)), 0xb1, 0x14741, 0x281437918d4c5681066e81cd2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0216 : MoveTable := (.leaf (⟨10, 9, (7, 0, 0),
    ((-13, 6, 18), (6, 22, -3), (-18, 3, -14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0217 : MoveTable := (.node moves5Part0215 moves5Part0216)
/-- Generated certificate helper. -/
noncomputable def moves5Part0218 : MoveTable := (.node moves5Part0214 moves5Part0217)
/-- Generated certificate helper. -/
noncomputable def moves5Part0219 : MoveTable := (.node moves5Part0211 moves5Part0218)
/-- Generated certificate helper. -/
noncomputable def moves5Part0220 : MoveTable := (.node moves5Part0204 moves5Part0219)
/-- Generated certificate helper. -/
noncomputable def moves5Part0221 : MoveTable := (.leaf (⟨4, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13),
    (-22, -3, 6)), 0x78, 0x284cc, 0x5222122e0e301332bdac91c43, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0222 : MoveTable := (.leaf (⟨9, 20, (8, 0, 0),
    ((3, 22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0223 : MoveTable := (.node moves5Part0221 moves5Part0222)
/-- Generated certificate helper. -/
noncomputable def moves5Part0224 : MoveTable := (.leaf (⟨10, 1, (15, 0, 0), ((-3, -6, -22), (14,
    -18, 3), (-18, -13, 6)), 0x9c,
    0x23a42, 0x938aa10e006adf1430e698524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0225 : MoveTable := (.leaf (⟨4, 3, (15, 0, 0), ((-3, -18, 14), (6, 13,
    18), (-22, 6, 3)), 0xc6, 0x2074a, 0x6ac097964a41d8174464140d3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0226 : MoveTable := (.node moves5Part0224 moves5Part0225)
/-- Generated certificate helper. -/
noncomputable def moves5Part0227 : MoveTable := (.node moves5Part0223 moves5Part0226)
/-- Generated certificate helper. -/
noncomputable def moves5Part0228 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((3, -18, 14), (-6, 13,
    18), (22, 6, 3)), 0x93, 0x2046b,
    0x4816d548af0b0e899a0220e2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0229 : MoveTable := (.leaf (⟨10, 1, (8, 0, 0), ((3, -6, -22), (-14,
    -18, 3),
    (18, -13, 6)), 0x36, 0x2340d, 0x515d2040628bd6d2243331d88, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0230 : MoveTable := (.node moves5Part0228 moves5Part0229)
/-- Generated certificate helper. -/
noncomputable def moves5Part0231 : MoveTable := (.leaf (⟨9, 20, (15,
    0, 0), ((-3, 22, -6), (18, 6, 13), (-14, 3, 18)), 0x78, 0x29503, 0x82980094ee43e7120e465a44d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0232 : MoveTable := (.leaf (⟨4, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a,
    0xc50a741649a406188f2635e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0233 : MoveTable := (.node moves5Part0231 moves5Part0232)
/-- Generated certificate helper. -/
noncomputable def moves5Part0234 : MoveTable := (.node moves5Part0230 moves5Part0233)
/-- Generated certificate helper. -/
noncomputable def moves5Part0235 : MoveTable := (.node moves5Part0227 moves5Part0234)
/-- Generated certificate helper. -/
noncomputable def moves5Part0236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0237 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0238 : MoveTable := (.node moves5Part0236 moves5Part0237)
/-- Generated certificate helper. -/
noncomputable def moves5Part0239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0240 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0241 : MoveTable := (.node moves5Part0239 moves5Part0240)
/-- Generated certificate helper. -/
noncomputable def moves5Part0242 : MoveTable := (.node moves5Part0238 moves5Part0241)
/-- Generated certificate helper. -/
noncomputable def moves5Part0243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0244 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0245 : MoveTable := (.node moves5Part0243 moves5Part0244)
/-- Generated certificate helper. -/
noncomputable def moves5Part0246 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0248 : MoveTable := (.node moves5Part0246 moves5Part0247)
/-- Generated certificate helper. -/
noncomputable def moves5Part0249 : MoveTable := (.node moves5Part0245 moves5Part0248)
/-- Generated certificate helper. -/
noncomputable def moves5Part0250 : MoveTable := (.node moves5Part0242 moves5Part0249)
/-- Generated certificate helper. -/
noncomputable def moves5Part0251 : MoveTable := (.node moves5Part0235 moves5Part0250)
/-- Generated certificate helper. -/
noncomputable def moves5Part0252 : MoveTable := (.node moves5Part0220 moves5Part0251)
/-- Generated certificate helper. -/
noncomputable def moves5Part0253 : MoveTable := (.node moves5Part0189 moves5Part0252)
/-- Generated certificate helper. -/
noncomputable def moves5Part0254 : MoveTable := (.node moves5Part0126 moves5Part0253)
/-- Generated certificate helper. -/
noncomputable def moves5Part0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x68540240495be489c5c7618a3, 0x22aefad0b24ac730b22d320ee85802⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0256 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0),
    ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x5b08231d129a54d73c31040a3,
    0x8cc27b2eed022099098ea0c8532aaf⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0257 : MoveTable := (.node moves5Part0255 moves5Part0256)
/-- Generated certificate helper. -/
noncomputable def moves5Part0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0, 0x28de88ac017255020a679198d, 0x7411101a9655d676bcb56492110c93⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0260 : MoveTable := (.node moves5Part0258 moves5Part0259)
/-- Generated certificate helper. -/
noncomputable def moves5Part0261 : MoveTable := (.node moves5Part0257 moves5Part0260)
/-- Generated certificate helper. -/
noncomputable def moves5Part0262 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0264 : MoveTable := (.node moves5Part0262 moves5Part0263)
/-- Generated certificate helper. -/
noncomputable def moves5Part0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0267 : MoveTable := (.node moves5Part0265 moves5Part0266)
/-- Generated certificate helper. -/
noncomputable def moves5Part0268 : MoveTable := (.node moves5Part0264 moves5Part0267)
/-- Generated certificate helper. -/
noncomputable def moves5Part0269 : MoveTable := (.node moves5Part0261 moves5Part0268)
/-- Generated certificate helper. -/
noncomputable def moves5Part0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0272 : MoveTable := (.node moves5Part0270 moves5Part0271)
/-- Generated certificate helper. -/
noncomputable def moves5Part0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0274 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0275 : MoveTable := (.node moves5Part0273 moves5Part0274)
/-- Generated certificate helper. -/
noncomputable def moves5Part0276 : MoveTable := (.node moves5Part0272 moves5Part0275)
/-- Generated certificate helper. -/
noncomputable def moves5Part0277 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0279 : MoveTable := (.node moves5Part0277 moves5Part0278)
/-- Generated certificate helper. -/
noncomputable def moves5Part0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0282 : MoveTable := (.node moves5Part0280 moves5Part0281)
/-- Generated certificate helper. -/
noncomputable def moves5Part0283 : MoveTable := (.node moves5Part0279 moves5Part0282)
/-- Generated certificate helper. -/
noncomputable def moves5Part0284 : MoveTable := (.node moves5Part0276 moves5Part0283)
/-- Generated certificate helper. -/
noncomputable def moves5Part0285 : MoveTable := (.node moves5Part0269 moves5Part0284)
/-- Generated certificate helper. -/
noncomputable def moves5Part0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0288 : MoveTable := (.node moves5Part0286 moves5Part0287)
/-- Generated certificate helper. -/
noncomputable def moves5Part0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0291 : MoveTable := (.node moves5Part0289 moves5Part0290)
/-- Generated certificate helper. -/
noncomputable def moves5Part0292 : MoveTable := (.node moves5Part0288 moves5Part0291)
/-- Generated certificate helper. -/
noncomputable def moves5Part0293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0294 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0295 : MoveTable := (.node moves5Part0293 moves5Part0294)
/-- Generated certificate helper. -/
noncomputable def moves5Part0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0298 : MoveTable := (.node moves5Part0296 moves5Part0297)
/-- Generated certificate helper. -/
noncomputable def moves5Part0299 : MoveTable := (.node moves5Part0295 moves5Part0298)
/-- Generated certificate helper. -/
noncomputable def moves5Part0300 : MoveTable := (.node moves5Part0292 moves5Part0299)
/-- Generated certificate helper. -/
noncomputable def moves5Part0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0303 : MoveTable := (.node moves5Part0301 moves5Part0302)
/-- Generated certificate helper. -/
noncomputable def moves5Part0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0305 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0306 : MoveTable := (.node moves5Part0304 moves5Part0305)
/-- Generated certificate helper. -/
noncomputable def moves5Part0307 : MoveTable := (.node moves5Part0303 moves5Part0306)
/-- Generated certificate helper. -/
noncomputable def moves5Part0308 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0309 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0310 : MoveTable := (.node moves5Part0308 moves5Part0309)
/-- Generated certificate helper. -/
noncomputable def moves5Part0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0313 : MoveTable := (.node moves5Part0311 moves5Part0312)
/-- Generated certificate helper. -/
noncomputable def moves5Part0314 : MoveTable := (.node moves5Part0310 moves5Part0313)
/-- Generated certificate helper. -/
noncomputable def moves5Part0315 : MoveTable := (.node moves5Part0307 moves5Part0314)
/-- Generated certificate helper. -/
noncomputable def moves5Part0316 : MoveTable := (.node moves5Part0300 moves5Part0315)
/-- Generated certificate helper. -/
noncomputable def moves5Part0317 : MoveTable := (.node moves5Part0285 moves5Part0316)
/-- Generated certificate helper. -/
noncomputable def moves5Part0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0),
    ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2,
    0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5,
    0)), 0xc9, 0, 0x9963028e2616644b60e7c911, 0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0320 : MoveTable := (.node moves5Part0318 moves5Part0319)
/-- Generated certificate helper. -/
noncomputable def moves5Part0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0, 0x1acc111d4024cac8a24f741a9,
    0xb54277cd885c24233684182372a5ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0322 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0,
    5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0, 0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0323 : MoveTable := (.node moves5Part0321 moves5Part0322)
/-- Generated certificate helper. -/
noncomputable def moves5Part0324 : MoveTable := (.node moves5Part0320 moves5Part0323)
/-- Generated certificate helper. -/
noncomputable def moves5Part0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0, 0), (0, -3,
    -4), (0, 4, -3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0),
    ((-5, 0, 0), (0, -4, -3), (0, -3, 4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0,
    0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0327 : MoveTable := (.node moves5Part0325 moves5Part0326)
/-- Generated certificate helper. -/
noncomputable def moves5Part0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0330 : MoveTable := (.node moves5Part0328 moves5Part0329)
/-- Generated certificate helper. -/
noncomputable def moves5Part0331 : MoveTable := (.node moves5Part0327 moves5Part0330)
/-- Generated certificate helper. -/
noncomputable def moves5Part0332 : MoveTable := (.node moves5Part0324 moves5Part0331)
/-- Generated certificate helper. -/
noncomputable def moves5Part0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0335 : MoveTable := (.node moves5Part0333 moves5Part0334)
/-- Generated certificate helper. -/
noncomputable def moves5Part0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0338 : MoveTable := (.node moves5Part0336 moves5Part0337)
/-- Generated certificate helper. -/
noncomputable def moves5Part0339 : MoveTable := (.node moves5Part0335 moves5Part0338)
/-- Generated certificate helper. -/
noncomputable def moves5Part0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0342 : MoveTable := (.node moves5Part0340 moves5Part0341)
/-- Generated certificate helper. -/
noncomputable def moves5Part0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0345 : MoveTable := (.node moves5Part0343 moves5Part0344)
/-- Generated certificate helper. -/
noncomputable def moves5Part0346 : MoveTable := (.node moves5Part0342 moves5Part0345)
/-- Generated certificate helper. -/
noncomputable def moves5Part0347 : MoveTable := (.node moves5Part0339 moves5Part0346)
/-- Generated certificate helper. -/
noncomputable def moves5Part0348 : MoveTable := (.node moves5Part0332 moves5Part0347)
/-- Generated certificate helper. -/
noncomputable def moves5Part0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0351 : MoveTable := (.node moves5Part0349 moves5Part0350)
/-- Generated certificate helper. -/
noncomputable def moves5Part0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0354 : MoveTable := (.node moves5Part0352 moves5Part0353)
/-- Generated certificate helper. -/
noncomputable def moves5Part0355 : MoveTable := (.node moves5Part0351 moves5Part0354)
/-- Generated certificate helper. -/
noncomputable def moves5Part0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0358 : MoveTable := (.node moves5Part0356 moves5Part0357)
/-- Generated certificate helper. -/
noncomputable def moves5Part0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0361 : MoveTable := (.node moves5Part0359 moves5Part0360)
/-- Generated certificate helper. -/
noncomputable def moves5Part0362 : MoveTable := (.node moves5Part0358 moves5Part0361)
/-- Generated certificate helper. -/
noncomputable def moves5Part0363 : MoveTable := (.node moves5Part0355 moves5Part0362)
/-- Generated certificate helper. -/
noncomputable def moves5Part0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0366 : MoveTable := (.node moves5Part0364 moves5Part0365)
/-- Generated certificate helper. -/
noncomputable def moves5Part0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0369 : MoveTable := (.node moves5Part0367 moves5Part0368)
/-- Generated certificate helper. -/
noncomputable def moves5Part0370 : MoveTable := (.node moves5Part0366 moves5Part0369)
/-- Generated certificate helper. -/
noncomputable def moves5Part0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0373 : MoveTable := (.node moves5Part0371 moves5Part0372)
/-- Generated certificate helper. -/
noncomputable def moves5Part0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0376 : MoveTable := (.node moves5Part0374 moves5Part0375)
/-- Generated certificate helper. -/
noncomputable def moves5Part0377 : MoveTable := (.node moves5Part0373 moves5Part0376)
/-- Generated certificate helper. -/
noncomputable def moves5Part0378 : MoveTable := (.node moves5Part0370 moves5Part0377)
/-- Generated certificate helper. -/
noncomputable def moves5Part0379 : MoveTable := (.node moves5Part0363 moves5Part0378)
/-- Generated certificate helper. -/
noncomputable def moves5Part0380 : MoveTable := (.node moves5Part0348 moves5Part0379)
/-- Generated certificate helper. -/
noncomputable def moves5Part0381 : MoveTable := (.node moves5Part0317 moves5Part0380)
/-- Generated certificate helper. -/
noncomputable def moves5Part0382 : MoveTable := (.leaf (⟨2, 3, (18,
    0, 0), ((-1, 18, 6), (6, 6, -17), (-18, 1, -6)), 0x27, 0x298d0, 0,
    0x2340c29ab30c1124bceaa0e365bae2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0383 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6),
    (-6, -6, -17)), 0x4e, 0x4ad1, 0, 0x15d8a190d1939a879e6500614aaec9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0384 : MoveTable := (.node moves5Part0382 moves5Part0383)
/-- Generated certificate helper. -/
noncomputable def moves5Part0385 : MoveTable := (.leaf (⟨2, 3,
    (18, 0, 0), ((-1, 6, 18), (6, -17, 6), (-18, -6, 1)), 0x1b, 0xd702, 0,
    0x75843bd17153ce9941013326da90a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0386 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (6, -17, -6)), 0x8d, 0x2046b, 0, 0x854160a68b7cce5935c860c46bc544⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0387 : MoveTable := (.node moves5Part0385 moves5Part0386)
/-- Generated certificate helper. -/
noncomputable def moves5Part0388 : MoveTable := (.node moves5Part0384 moves5Part0387)
/-- Generated certificate helper. -/
noncomputable def moves5Part0389 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (-6, -17, -6)), 0x72, 0x2074a, 0,
    0x5d121b02b029e6f439b222a373086c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0390 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 6, 18), (-6, -17,
    6), (18,
    -6, 1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0391 : MoveTable := (.node moves5Part0389 moves5Part0390)
/-- Generated certificate helper. -/
noncomputable def moves5Part0392 : MoveTable := (.leaf (⟨10, 6, (18, 0,
    0), ((-1, -18, 6), (-18, -1, -6), (6, -6, -17)), 0xb1, 0x429d, 0,
    0x89883532e2435d22ccef4d975a4020⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0393 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18,
    1, -6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0394 : MoveTable := (.node moves5Part0392 moves5Part0393)
/-- Generated certificate helper. -/
noncomputable def moves5Part0395 : MoveTable := (.node moves5Part0391 moves5Part0394)
/-- Generated certificate helper. -/
noncomputable def moves5Part0396 : MoveTable := (.node moves5Part0388 moves5Part0395)
/-- Generated certificate helper. -/
noncomputable def moves5Part0397 : MoveTable := (.leaf (⟨11, 11, (9, 0, 0), ((17, -6, -6), (6, 18,
    -1), (6, -1, 18)), 0xd8, 0x1b1a, 0,
    0xa225680a60525638b58eb92af098a7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0398 : MoveTable := (.leaf (⟨1, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (-6,
    1, 18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0399 : MoveTable := (.node moves5Part0397 moves5Part0398)
/-- Generated certificate helper. -/
noncomputable def moves5Part0400 : MoveTable := (.leaf (⟨1, 10, (10, 0,
    0), ((-17, -6, 6), (-6, 18, 1), (6, 1, 18)), 0xd8, 0x1035c, 0,
    0x9052385e3359d0a7b2ad70804a1ac5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0401 : MoveTable := (.leaf (⟨11, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (-6, -1, 18)), 0x27, 0x14e5, 0, 0x4c50b49141ad2a731b1394c17d497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0402 : MoveTable := (.node moves5Part0400 moves5Part0401)
/-- Generated certificate helper. -/
noncomputable def moves5Part0403 : MoveTable := (.node moves5Part0399 moves5Part0402)
/-- Generated certificate helper. -/
noncomputable def moves5Part0404 : MoveTable := (.leaf (⟨7,
    14, (5, 0, 0), ((-15, -10, -6), (6, -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4, 0,
    0x752cd04535b9d939146242c8f81941⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0405 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, -6, 10), (10,
    -15, 6),
    (-6, -10, -15)), 0xc9, 0x3362, 0, 0x90dc93848a414d5b0217145aca3e6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0406 : MoveTable := (.node moves5Part0404 moves5Part0405)
/-- Generated certificate helper. -/
noncomputable def moves5Part0407 : MoveTable := (.leaf (⟨4, 16,
    (14, 0, 0), ((15, -6, 10), (-10, -15, 6), (6, -10, -15)), 0x63, 0x3529, 0,
    0x510274b872a98a8bc0165cdf463622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0408 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -10, -6), (-6,
    -15, 10),
    (10, 6, 15)), 0x87, 0x1181d, 0, 0xaa6206da8e9b0f710cb20a8d079168⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0409 : MoveTable := (.node moves5Part0407 moves5Part0408)
/-- Generated certificate helper. -/
noncomputable def moves5Part0410 : MoveTable := (.node moves5Part0406 moves5Part0409)
/-- Generated certificate helper. -/
noncomputable def moves5Part0411 : MoveTable := (.node moves5Part0403 moves5Part0410)
/-- Generated certificate helper. -/
noncomputable def moves5Part0412 : MoveTable := (.node moves5Part0396 moves5Part0411)
/-- Generated certificate helper. -/
noncomputable def moves5Part0413 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15), (-6, -15, -10)), 0xe1,
    0x18a54, 0, 0x7b17198a8db8216a94c80a543248ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0414 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -6, -10),
    (6, 10, -15), (-10, 15, 6)), 0xc6, 0xa760, 0, 0x33c2b522041147299d978b6b44b816⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0415 : MoveTable := (.node moves5Part0413 moves5Part0414)
/-- Generated certificate helper. -/
noncomputable def moves5Part0416 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -6, -10), (-6,
    10, -15), (10, 15, 6)), 0x93, 0xa12b, 0,
    0x2410a585e690ca2bb0f3b01c9a55b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0417 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (6, -15, -10)), 0x4b, 0x1888d, 0, 0x6d0538ad8fb4017418b571e441a921⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0418 : MoveTable := (.node moves5Part0416 moves5Part0417)
/-- Generated certificate helper. -/
noncomputable def moves5Part0419 : MoveTable := (.node moves5Part0415 moves5Part0418)
/-- Generated certificate helper. -/
noncomputable def moves5Part0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0422 : MoveTable := (.node moves5Part0420 moves5Part0421)
/-- Generated certificate helper. -/
noncomputable def moves5Part0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0424 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0425 : MoveTable := (.node moves5Part0423 moves5Part0424)
/-- Generated certificate helper. -/
noncomputable def moves5Part0426 : MoveTable := (.node moves5Part0422 moves5Part0425)
/-- Generated certificate helper. -/
noncomputable def moves5Part0427 : MoveTable := (.node moves5Part0419 moves5Part0426)
/-- Generated certificate helper. -/
noncomputable def moves5Part0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0430 : MoveTable := (.node moves5Part0428 moves5Part0429)
/-- Generated certificate helper. -/
noncomputable def moves5Part0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0433 : MoveTable := (.node moves5Part0431 moves5Part0432)
/-- Generated certificate helper. -/
noncomputable def moves5Part0434 : MoveTable := (.node moves5Part0430 moves5Part0433)
/-- Generated certificate helper. -/
noncomputable def moves5Part0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0436 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0437 : MoveTable := (.node moves5Part0435 moves5Part0436)
/-- Generated certificate helper. -/
noncomputable def moves5Part0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0440 : MoveTable := (.node moves5Part0438 moves5Part0439)
/-- Generated certificate helper. -/
noncomputable def moves5Part0441 : MoveTable := (.node moves5Part0437 moves5Part0440)
/-- Generated certificate helper. -/
noncomputable def moves5Part0442 : MoveTable := (.node moves5Part0434 moves5Part0441)
/-- Generated certificate helper. -/
noncomputable def moves5Part0443 : MoveTable := (.node moves5Part0427 moves5Part0442)
/-- Generated certificate helper. -/
noncomputable def moves5Part0444 : MoveTable := (.node moves5Part0412 moves5Part0443)
/-- Generated certificate helper. -/
noncomputable def moves5Part0445 : MoveTable := (.leaf (⟨5, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0446 : MoveTable := (.leaf (⟨11, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a,
    0x13131439475bc06215a194073, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0447 : MoveTable := (.node moves5Part0445 moves5Part0446)
/-- Generated certificate helper. -/
noncomputable def moves5Part0448 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (-6, 13, -18)), 0x9c, 0xd702, 0x93ce98096a891051b80d3066c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0449 : MoveTable := (.leaf (⟨4, 20, (15, 0,
    0), ((-3, 6, -22), (18, -13, -6), (-14, -18, -3)), 0x39, 0xd0d4, 0x3b8256020a8be68499a311172,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0450 : MoveTable := (.node moves5Part0448 moves5Part0449)
/-- Generated certificate helper. -/
noncomputable def moves5Part0451 : MoveTable := (.node moves5Part0447 moves5Part0450)
/-- Generated certificate helper. -/
noncomputable def moves5Part0452 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0), ((3, 6, -22), (-18,
    -13, -6), (14, -18, -3)),
    0x6c, 0xd898, 0x285c75400c44df192c821b4c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0453 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -18, -14),
    (-22, 6, -3), (6, 13, -18)), 0x36, 0xd423, 0x49df252c502a09164c26681c3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0454 : MoveTable := (.node moves5Part0452 moves5Part0453)
/-- Generated certificate helper. -/
noncomputable def moves5Part0455 : MoveTable := (.leaf (⟨11, 4, (15, 0, 0), ((-3, -14, 18), (-6,
    18, 13), (22, 3, 6)), 0x78, 0x1c445,
    0x8a5823a9c8301eb98e120b4a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0456 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14,
    -3, 18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0457 : MoveTable := (.node moves5Part0455 moves5Part0456)
/-- Generated certificate helper. -/
noncomputable def moves5Part0458 : MoveTable := (.node moves5Part0454 moves5Part0457)
/-- Generated certificate helper. -/
noncomputable def moves5Part0459 : MoveTable := (.node moves5Part0451 moves5Part0458)
/-- Generated certificate helper. -/
noncomputable def moves5Part0460 : MoveTable := (.leaf (⟨6,
    13, (16, 0, 0), ((13, -18, -6), (18, 14, -3), (-6, 3, -22)), 0x1b, 0x210ea,
    0x70dec21d2292968315b004e21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0461 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, -6, 18), (6, 22,
    3), (-18,
    3, 14)), 0xb1, 0x2b214, 0x8c241498e24316a2cde4181ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0462 : MoveTable := (.node moves5Part0460 moves5Part0461)
/-- Generated certificate helper. -/
noncomputable def moves5Part0463 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0),
    ((-13, -6, 18), (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0464 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558,
    0x63c6e124e442d520c660834a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0465 : MoveTable := (.node moves5Part0463 moves5Part0464)
/-- Generated certificate helper. -/
noncomputable def moves5Part0466 : MoveTable := (.node moves5Part0462 moves5Part0465)
/-- Generated certificate helper. -/
noncomputable def moves5Part0467 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -6, -18),
    (-18, -3, 14), (6, -22, 3)), 0xd8, 0xca83, 0x488877b1c3429729c0258980d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0468 : MoveTable := (.leaf (⟨9, 10,
    (16, 0, 0), ((13, 18, -6), (6, 3, 22), (-18, 14, 3)), 0x8d, 0x1d062,
    0x324478443242d8a78cad9b880, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0469 : MoveTable := (.node moves5Part0467 moves5Part0468)
/-- Generated certificate helper. -/
noncomputable def moves5Part0470 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (18, 14, 3)), 0x72, 0x1d508, 0x389269063053168011d36946f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0471 : MoveTable := (.leaf (⟨6, 13, (16, 0,
    0), ((13, -6, -18), (18, -3, 14), (-6, -22, 3)), 0x27, 0xc615, 0x390491b98f92d48680d128613,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0472 : MoveTable := (.node moves5Part0470 moves5Part0471)
/-- Generated certificate helper. -/
noncomputable def moves5Part0473 : MoveTable := (.node moves5Part0469 moves5Part0472)
/-- Generated certificate helper. -/
noncomputable def moves5Part0474 : MoveTable := (.node moves5Part0466 moves5Part0473)
/-- Generated certificate helper. -/
noncomputable def moves5Part0475 : MoveTable := (.node moves5Part0459 moves5Part0474)
/-- Generated certificate helper. -/
noncomputable def moves5Part0476 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -14, -18), (-22,
    -3,
    6), (6, -18, 13)), 0x1e, 0x2909c, 0x5aa023a64f291110b58e98cc0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0477 : MoveTable := (.leaf (⟨4, 20, (15, 0,
    0), ((-3, -22, 6), (18, -6, -13), (-14, -3, -18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0478 : MoveTable := (.node moves5Part0476 moves5Part0477)
/-- Generated certificate helper. -/
noncomputable def moves5Part0479 : MoveTable := (.leaf (⟨5, 23, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (-18, -13, 6)), 0xc9,
    0x2b881, 0x7488b189e18aa0d4ccc760105, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0480 : MoveTable := (.leaf (⟨11, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6,
    3), (6, 13, 18)), 0x36, 0x2a318, 0x9a0a98818a58a4383c263b88d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0481 : MoveTable := (.node moves5Part0479 moves5Part0480)
/-- Generated certificate helper. -/
noncomputable def moves5Part0482 : MoveTable := (.node moves5Part0478 moves5Part0481)
/-- Generated certificate helper. -/
noncomputable def moves5Part0483 : MoveTable := (.leaf (⟨11, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0x49513530111c84b691c7305f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0484 : MoveTable := (.leaf (⟨5, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18,
    -13, 6)), 0x63, 0x2b214, 0x5924e0bc436c1512a00c39a69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0485 : MoveTable := (.node moves5Part0483 moves5Part0484)
/-- Generated certificate helper. -/
noncomputable def moves5Part0486 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0),
    ((3, -22, 6), (-18, -6, -13), (14, -3, -18)), 0x78, 0x29503, 0x82980094ee43e7120e465a44d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0487 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -14, -18), (22,
    -3, 6), (-6, -18, 13)), 0xb4, 0x298d0,
    0x1414b7c9278a08501873731a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0488 : MoveTable := (.node moves5Part0486 moves5Part0487)
/-- Generated certificate helper. -/
noncomputable def moves5Part0489 : MoveTable := (.node moves5Part0485 moves5Part0488)
/-- Generated certificate helper. -/
noncomputable def moves5Part0490 : MoveTable := (.node moves5Part0482 moves5Part0489)
/-- Generated certificate helper. -/
noncomputable def moves5Part0491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0492 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0493 : MoveTable := (.node moves5Part0491 moves5Part0492)
/-- Generated certificate helper. -/
noncomputable def moves5Part0494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0495 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0496 : MoveTable := (.node moves5Part0494 moves5Part0495)
/-- Generated certificate helper. -/
noncomputable def moves5Part0497 : MoveTable := (.node moves5Part0493 moves5Part0496)
/-- Generated certificate helper. -/
noncomputable def moves5Part0498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0499 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0500 : MoveTable := (.node moves5Part0498 moves5Part0499)
/-- Generated certificate helper. -/
noncomputable def moves5Part0501 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0503 : MoveTable := (.node moves5Part0501 moves5Part0502)
/-- Generated certificate helper. -/
noncomputable def moves5Part0504 : MoveTable := (.node moves5Part0500 moves5Part0503)
/-- Generated certificate helper. -/
noncomputable def moves5Part0505 : MoveTable := (.node moves5Part0497 moves5Part0504)
/-- Generated certificate helper. -/
noncomputable def moves5Part0506 : MoveTable := (.node moves5Part0490 moves5Part0505)
/-- Generated certificate helper. -/
noncomputable def moves5Part0507 : MoveTable := (.node moves5Part0475 moves5Part0506)
/-- Generated certificate helper. -/
noncomputable def moves5Part0508 : MoveTable := (.node moves5Part0444 moves5Part0507)
/-- Generated certificate helper. -/
noncomputable def moves5Part0509 : MoveTable := (.node moves5Part0381 moves5Part0508)
/-- Generated certificate helper. -/
noncomputable def moves5Part0510 : MoveTable := (.node moves5Part0254 moves5Part0509)
/-- Generated certificate helper. -/
noncomputable def moves5Part0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0512 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x4c0440054d7ad128ccee33065,
    0xa163b8c88b42c1cd2b2cab4bbc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0513 : MoveTable := (.node moves5Part0511 moves5Part0512)
/-- Generated certificate helper. -/
noncomputable def moves5Part0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2),
    (-2, 2, 1)), 0, 0x8ae2, 0x31dc99a86562d1100644809af, 0x64d3518a12451447b8d66c56509c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0515 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0516 : MoveTable := (.node moves5Part0514 moves5Part0515)
/-- Generated certificate helper. -/
noncomputable def moves5Part0517 : MoveTable := (.node moves5Part0513 moves5Part0516)
/-- Generated certificate helper. -/
noncomputable def moves5Part0518 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0520 : MoveTable := (.node moves5Part0518 moves5Part0519)
/-- Generated certificate helper. -/
noncomputable def moves5Part0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0523 : MoveTable := (.node moves5Part0521 moves5Part0522)
/-- Generated certificate helper. -/
noncomputable def moves5Part0524 : MoveTable := (.node moves5Part0520 moves5Part0523)
/-- Generated certificate helper. -/
noncomputable def moves5Part0525 : MoveTable := (.node moves5Part0517 moves5Part0524)
/-- Generated certificate helper. -/
noncomputable def moves5Part0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0528 : MoveTable := (.node moves5Part0526 moves5Part0527)
/-- Generated certificate helper. -/
noncomputable def moves5Part0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0530 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0531 : MoveTable := (.node moves5Part0529 moves5Part0530)
/-- Generated certificate helper. -/
noncomputable def moves5Part0532 : MoveTable := (.node moves5Part0528 moves5Part0531)
/-- Generated certificate helper. -/
noncomputable def moves5Part0533 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0535 : MoveTable := (.node moves5Part0533 moves5Part0534)
/-- Generated certificate helper. -/
noncomputable def moves5Part0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0538 : MoveTable := (.node moves5Part0536 moves5Part0537)
/-- Generated certificate helper. -/
noncomputable def moves5Part0539 : MoveTable := (.node moves5Part0535 moves5Part0538)
/-- Generated certificate helper. -/
noncomputable def moves5Part0540 : MoveTable := (.node moves5Part0532 moves5Part0539)
/-- Generated certificate helper. -/
noncomputable def moves5Part0541 : MoveTable := (.node moves5Part0525 moves5Part0540)
/-- Generated certificate helper. -/
noncomputable def moves5Part0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0544 : MoveTable := (.node moves5Part0542 moves5Part0543)
/-- Generated certificate helper. -/
noncomputable def moves5Part0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0547 : MoveTable := (.node moves5Part0545 moves5Part0546)
/-- Generated certificate helper. -/
noncomputable def moves5Part0548 : MoveTable := (.node moves5Part0544 moves5Part0547)
/-- Generated certificate helper. -/
noncomputable def moves5Part0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0550 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0551 : MoveTable := (.node moves5Part0549 moves5Part0550)
/-- Generated certificate helper. -/
noncomputable def moves5Part0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0554 : MoveTable := (.node moves5Part0552 moves5Part0553)
/-- Generated certificate helper. -/
noncomputable def moves5Part0555 : MoveTable := (.node moves5Part0551 moves5Part0554)
/-- Generated certificate helper. -/
noncomputable def moves5Part0556 : MoveTable := (.node moves5Part0548 moves5Part0555)
/-- Generated certificate helper. -/
noncomputable def moves5Part0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0559 : MoveTable := (.node moves5Part0557 moves5Part0558)
/-- Generated certificate helper. -/
noncomputable def moves5Part0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0562 : MoveTable := (.node moves5Part0560 moves5Part0561)
/-- Generated certificate helper. -/
noncomputable def moves5Part0563 : MoveTable := (.node moves5Part0559 moves5Part0562)
/-- Generated certificate helper. -/
noncomputable def moves5Part0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0565 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0566 : MoveTable := (.node moves5Part0564 moves5Part0565)
/-- Generated certificate helper. -/
noncomputable def moves5Part0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0569 : MoveTable := (.node moves5Part0567 moves5Part0568)
/-- Generated certificate helper. -/
noncomputable def moves5Part0570 : MoveTable := (.node moves5Part0566 moves5Part0569)
/-- Generated certificate helper. -/
noncomputable def moves5Part0571 : MoveTable := (.node moves5Part0563 moves5Part0570)
/-- Generated certificate helper. -/
noncomputable def moves5Part0572 : MoveTable := (.node moves5Part0556 moves5Part0571)
/-- Generated certificate helper. -/
noncomputable def moves5Part0573 : MoveTable := (.node moves5Part0541 moves5Part0572)
/-- Generated certificate helper. -/
noncomputable def moves5Part0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0,
    3)), 0x39, 0, 0x191012a847901a64cdd08b16f, 0x620cbad0e38004f885536a5d729256⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0576 : MoveTable := (.node moves5Part0574 moves5Part0575)
/-- Generated certificate helper. -/
noncomputable def moves5Part0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0, 0x24a230d643c42e82a6d7c988,
    0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0578 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (4, 3,
    0)), 0x2d, 0, 0x1988b480453862e9be0c521b2, 0x44d64780323b2e5352c980d51755a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0579 : MoveTable := (.node moves5Part0577 moves5Part0578)
/-- Generated certificate helper. -/
noncomputable def moves5Part0580 : MoveTable := (.node moves5Part0576 moves5Part0579)
/-- Generated certificate helper. -/
noncomputable def moves5Part0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x21c034a16a6b1ee90833818b1, 0xbad53a25106b1eeb56511100609c65⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0),
    ((5, 0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x4ad0a200e37b9ac2c6060ce42,
    0x208c0384a3ada32635cf5de6a4d208⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0583 : MoveTable := (.node moves5Part0581 moves5Part0582)
/-- Generated certificate helper. -/
noncomputable def moves5Part0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0586 : MoveTable := (.node moves5Part0584 moves5Part0585)
/-- Generated certificate helper. -/
noncomputable def moves5Part0587 : MoveTable := (.node moves5Part0583 moves5Part0586)
/-- Generated certificate helper. -/
noncomputable def moves5Part0588 : MoveTable := (.node moves5Part0580 moves5Part0587)
/-- Generated certificate helper. -/
noncomputable def moves5Part0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0591 : MoveTable := (.node moves5Part0589 moves5Part0590)
/-- Generated certificate helper. -/
noncomputable def moves5Part0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0594 : MoveTable := (.node moves5Part0592 moves5Part0593)
/-- Generated certificate helper. -/
noncomputable def moves5Part0595 : MoveTable := (.node moves5Part0591 moves5Part0594)
/-- Generated certificate helper. -/
noncomputable def moves5Part0596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0598 : MoveTable := (.node moves5Part0596 moves5Part0597)
/-- Generated certificate helper. -/
noncomputable def moves5Part0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0601 : MoveTable := (.node moves5Part0599 moves5Part0600)
/-- Generated certificate helper. -/
noncomputable def moves5Part0602 : MoveTable := (.node moves5Part0598 moves5Part0601)
/-- Generated certificate helper. -/
noncomputable def moves5Part0603 : MoveTable := (.node moves5Part0595 moves5Part0602)
/-- Generated certificate helper. -/
noncomputable def moves5Part0604 : MoveTable := (.node moves5Part0588 moves5Part0603)
/-- Generated certificate helper. -/
noncomputable def moves5Part0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0607 : MoveTable := (.node moves5Part0605 moves5Part0606)
/-- Generated certificate helper. -/
noncomputable def moves5Part0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0610 : MoveTable := (.node moves5Part0608 moves5Part0609)
/-- Generated certificate helper. -/
noncomputable def moves5Part0611 : MoveTable := (.node moves5Part0607 moves5Part0610)
/-- Generated certificate helper. -/
noncomputable def moves5Part0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0613 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0614 : MoveTable := (.node moves5Part0612 moves5Part0613)
/-- Generated certificate helper. -/
noncomputable def moves5Part0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0617 : MoveTable := (.node moves5Part0615 moves5Part0616)
/-- Generated certificate helper. -/
noncomputable def moves5Part0618 : MoveTable := (.node moves5Part0614 moves5Part0617)
/-- Generated certificate helper. -/
noncomputable def moves5Part0619 : MoveTable := (.node moves5Part0611 moves5Part0618)
/-- Generated certificate helper. -/
noncomputable def moves5Part0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0622 : MoveTable := (.node moves5Part0620 moves5Part0621)
/-- Generated certificate helper. -/
noncomputable def moves5Part0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0625 : MoveTable := (.node moves5Part0623 moves5Part0624)
/-- Generated certificate helper. -/
noncomputable def moves5Part0626 : MoveTable := (.node moves5Part0622 moves5Part0625)
/-- Generated certificate helper. -/
noncomputable def moves5Part0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0628 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0629 : MoveTable := (.node moves5Part0627 moves5Part0628)
/-- Generated certificate helper. -/
noncomputable def moves5Part0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0632 : MoveTable := (.node moves5Part0630 moves5Part0631)
/-- Generated certificate helper. -/
noncomputable def moves5Part0633 : MoveTable := (.node moves5Part0629 moves5Part0632)
/-- Generated certificate helper. -/
noncomputable def moves5Part0634 : MoveTable := (.node moves5Part0626 moves5Part0633)
/-- Generated certificate helper. -/
noncomputable def moves5Part0635 : MoveTable := (.node moves5Part0619 moves5Part0634)
/-- Generated certificate helper. -/
noncomputable def moves5Part0636 : MoveTable := (.node moves5Part0604 moves5Part0635)
/-- Generated certificate helper. -/
noncomputable def moves5Part0637 : MoveTable := (.node moves5Part0573 moves5Part0636)
/-- Generated certificate helper. -/
noncomputable def moves5Part0638 : MoveTable := (.leaf (⟨4, 1, (1,
    0, 0), ((1, -18, -6), (-18, 1, -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x8aa48bcce6a098072ead0d8837a4b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0639 : MoveTable := (.leaf (⟨2, 7, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (6,
    6, 17)), 0x1b, 0x58ca, 0, 0xa054caca072216e4c4b3b5cc21b40f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0640 : MoveTable := (.node moves5Part0638 moves5Part0639)
/-- Generated certificate helper. -/
noncomputable def moves5Part0641 : MoveTable := (.leaf (⟨7, 4, (1, 0,
    0), ((1, -6, -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0x6c4a484d164b00aadd660be8e90c47⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0642 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6,
    -17, -6)), 0x27, 0x2b460, 0, 0x9227830ae50ad41a16d4ca77301f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0643 : MoveTable := (.node moves5Part0641 moves5Part0642)
/-- Generated certificate helper. -/
noncomputable def moves5Part0644 : MoveTable := (.node moves5Part0640 moves5Part0643)
/-- Generated certificate helper. -/
noncomputable def moves5Part0645 : MoveTable := (.leaf (⟨7, 4,
    (1, 0, 0), ((1, 6, -18), (6, 17, 6), (-18, 6, 1)), 0x4e, 0x2a318, 0,
    0x785d41c8e2bd4cb625408b4859c2c8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0646 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0), ((-1, -6, -18), (18,
    -6, 1),
    (6, 17, -6)), 0x72, 0x1d062, 0, 0x926f301aaf40dab12a96204f1641c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0647 : MoveTable := (.node moves5Part0645 moves5Part0646)
/-- Generated certificate helper. -/
noncomputable def moves5Part0648 : MoveTable := (.leaf (⟨4, 1, (1,
    0, 0), ((1, 18, -6), (-18, -1, -6), (6, -6, -17)), 0x4e, 0x1c445, 0,
    0xb04644be055b9b51500c545129dcc7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0649 : MoveTable := (.leaf (⟨2, 1, (1, 0, 0), ((1, 18, 6), (-18, -1,
    6), (6,
    -6, 17)), 0x1b, 0x2340d, 0, 0x31e7744951030546d56e8152f192c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0650 : MoveTable := (.node moves5Part0648 moves5Part0649)
/-- Generated certificate helper. -/
noncomputable def moves5Part0651 : MoveTable := (.node moves5Part0647 moves5Part0650)
/-- Generated certificate helper. -/
noncomputable def moves5Part0652 : MoveTable := (.node moves5Part0644 moves5Part0651)
/-- Generated certificate helper. -/
noncomputable def moves5Part0653 : MoveTable := (.leaf (⟨9, 9, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (6, -1, 18)), 0x72, 0x19942, 0,
    0x2b4670cc517b1d20212b3548a85e96⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0654 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6,
    -1, -18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0655 : MoveTable := (.node moves5Part0653 moves5Part0654)
/-- Generated certificate helper. -/
noncomputable def moves5Part0656 : MoveTable := (.leaf (⟨9, 9, (9, 0,
    0), ((17, 6, -6), (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0,
    0xa9944bc2d44016963e4e694e398622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0657 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, 6, 6), (-6, 18,
    -1), (6,
    1, -18)), 0x8d, 0x1942c, 0, 0x88a6138da59398f5a500b52f0512a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0658 : MoveTable := (.node moves5Part0656 moves5Part0657)
/-- Generated certificate helper. -/
noncomputable def moves5Part0659 : MoveTable := (.node moves5Part0655 moves5Part0658)
/-- Generated certificate helper. -/
noncomputable def moves5Part0660 : MoveTable := (.leaf (⟨0,
    18, (14, 0, 0), ((15, 10, 6), (-6, 15, -10), (-10, 6, 15)), 0x87, 0xa8c5, 0,
    0x4080bb1de30c54524eb47364934197⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0661 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, 6, -10), (-10,
    15, -6),
    (6, 10, 15)), 0xc9, 0x3362, 0, 0x90dc93848a414d5b0217145aca3e6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0662 : MoveTable := (.node moves5Part0660 moves5Part0661)
/-- Generated certificate helper. -/
noncomputable def moves5Part0663 : MoveTable := (.leaf (⟨9, 19, (5,
    0, 0), ((-15, 6, -10), (-10, -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0,
    0x48cc0534959044b85cf1451937bac5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0664 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0665 : MoveTable := (.node moves5Part0663 moves5Part0664)
/-- Generated certificate helper. -/
noncomputable def moves5Part0666 : MoveTable := (.node moves5Part0662 moves5Part0665)
/-- Generated certificate helper. -/
noncomputable def moves5Part0667 : MoveTable := (.node moves5Part0659 moves5Part0666)
/-- Generated certificate helper. -/
noncomputable def moves5Part0668 : MoveTable := (.node moves5Part0652 moves5Part0667)
/-- Generated certificate helper. -/
noncomputable def moves5Part0669 : MoveTable := (.leaf (⟨0, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10, -6, 15)), 0x87,
    0xaa1c, 0, 0x73555b860fa0e72b18492ad070448c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0670 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0), ((-15, -6, -10),
    (-10, 15, 6), (6, 10, -15)), 0xc9, 0x3529, 0, 0xa226c73cb6bc2270c9621a4066aaa4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0671 : MoveTable := (.node moves5Part0669 moves5Part0670)
/-- Generated certificate helper. -/
noncomputable def moves5Part0672 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0x8898d7d17305af02a2a61c92e09d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0673 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (-6, 15, 10)), 0x1e, 0x18a54, 0, 0x58a853b54901ac17426344492ab1f7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0674 : MoveTable := (.node moves5Part0672 moves5Part0673)
/-- Generated certificate helper. -/
noncomputable def moves5Part0675 : MoveTable := (.node moves5Part0671 moves5Part0674)
/-- Generated certificate helper. -/
noncomputable def moves5Part0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0678 : MoveTable := (.node moves5Part0676 moves5Part0677)
/-- Generated certificate helper. -/
noncomputable def moves5Part0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0680 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0681 : MoveTable := (.node moves5Part0679 moves5Part0680)
/-- Generated certificate helper. -/
noncomputable def moves5Part0682 : MoveTable := (.node moves5Part0678 moves5Part0681)
/-- Generated certificate helper. -/
noncomputable def moves5Part0683 : MoveTable := (.node moves5Part0675 moves5Part0682)
/-- Generated certificate helper. -/
noncomputable def moves5Part0684 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0686 : MoveTable := (.node moves5Part0684 moves5Part0685)
/-- Generated certificate helper. -/
noncomputable def moves5Part0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0689 : MoveTable := (.node moves5Part0687 moves5Part0688)
/-- Generated certificate helper. -/
noncomputable def moves5Part0690 : MoveTable := (.node moves5Part0686 moves5Part0689)
/-- Generated certificate helper. -/
noncomputable def moves5Part0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0692 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0693 : MoveTable := (.node moves5Part0691 moves5Part0692)
/-- Generated certificate helper. -/
noncomputable def moves5Part0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0696 : MoveTable := (.node moves5Part0694 moves5Part0695)
/-- Generated certificate helper. -/
noncomputable def moves5Part0697 : MoveTable := (.node moves5Part0693 moves5Part0696)
/-- Generated certificate helper. -/
noncomputable def moves5Part0698 : MoveTable := (.node moves5Part0690 moves5Part0697)
/-- Generated certificate helper. -/
noncomputable def moves5Part0699 : MoveTable := (.node moves5Part0683 moves5Part0698)
/-- Generated certificate helper. -/
noncomputable def moves5Part0700 : MoveTable := (.node moves5Part0668 moves5Part0699)
/-- Generated certificate helper. -/
noncomputable def moves5Part0701 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0702 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0703 : MoveTable := (.node moves5Part0701 moves5Part0702)
/-- Generated certificate helper. -/
noncomputable def moves5Part0704 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (6, -13, 18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0705 : MoveTable := (.leaf (⟨6, 5, (8, 0, 0),
    ((3, -6, 22), (18, -13, -6), (14, 18, 3)), 0x93, 0xc615, 0xc4e38198874dea582452092d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0706 : MoveTable := (.node moves5Part0704 moves5Part0705)
/-- Generated certificate helper. -/
noncomputable def moves5Part0707 : MoveTable := (.node moves5Part0703 moves5Part0706)
/-- Generated certificate helper. -/
noncomputable def moves5Part0708 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (14, -18, -3)), 0xc6,
    0xca83, 0x19e21430d053e6e6a4442c80b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0709 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, 18, 14), (-22, 6,
    -3), (-6, -13, 18)), 0x9c, 0xc4e8, 0x5866d4248c1a84e83ce091a25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0710 : MoveTable := (.node moves5Part0708 moves5Part0709)
/-- Generated certificate helper. -/
noncomputable def moves5Part0711 : MoveTable := (.leaf (⟨8, 4,
    (8, 0, 0), ((3, 14, -18), (6, -18, -13), (-22, -3, -6)), 0x78, 0x1c445,
    0x8a5823a9c8301eb98e120b4a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0712 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13),
    (14, 3, -18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0713 : MoveTable := (.node moves5Part0711 moves5Part0712)
/-- Generated certificate helper. -/
noncomputable def moves5Part0714 : MoveTable := (.node moves5Part0710 moves5Part0713)
/-- Generated certificate helper. -/
noncomputable def moves5Part0715 : MoveTable := (.node moves5Part0707 moves5Part0714)
/-- Generated certificate helper. -/
noncomputable def moves5Part0716 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)), 0x4e, 0x2a0e1,
    0x90a132990372d493922f0b1a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0717 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13, -6, 18), (-18,
    3, 14), (6,
    22, 3)), 0x72, 0x2205d, 0x635e450ca0445693ba4130a13, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0718 : MoveTable := (.node moves5Part0716 moves5Part0717)
/-- Generated certificate helper. -/
noncomputable def moves5Part0719 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0),
    ((13, 6, -18), (-6, 22, 3), (18, 3, 14)), 0xb1, 0x2885a, 0x346722802a4a1eb6b8e41b202, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0720 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, -18, -6), (18,
    -14, 3), (-6, -3, 22)), 0x1b, 0x22343,
    0x7b08d2a8035a13134a079b841, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0721 : MoveTable := (.node moves5Part0719 moves5Part0720)
/-- Generated certificate helper. -/
noncomputable def moves5Part0722 : MoveTable := (.node moves5Part0718 moves5Part0721)
/-- Generated certificate helper. -/
noncomputable def moves5Part0723 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13, 6, 18),
    (-18, -3, 14), (6, -22, 3)), 0x27, 0x14a58, 0x5146063da45a51184cc2904ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0724 : MoveTable := (.leaf (⟨10, 11,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (-6, -3, -22)), 0xe4, 0x152e0,
    0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0725 : MoveTable := (.node moves5Part0723 moves5Part0724)
/-- Generated certificate helper. -/
noncomputable def moves5Part0726 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14,
    3), (-6, 3, 22)), 0xb1, 0x14741, 0x281437918d4c5681066e81cd2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0727 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0),
    ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0728 : MoveTable := (.node moves5Part0726 moves5Part0727)
/-- Generated certificate helper. -/
noncomputable def moves5Part0729 : MoveTable := (.node moves5Part0725 moves5Part0728)
/-- Generated certificate helper. -/
noncomputable def moves5Part0730 : MoveTable := (.node moves5Part0722 moves5Part0729)
/-- Generated certificate helper. -/
noncomputable def moves5Part0731 : MoveTable := (.node moves5Part0715 moves5Part0730)
/-- Generated certificate helper. -/
noncomputable def moves5Part0732 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, 14, 18), (6, -18,
    13),
    (22, 3, -6)), 0x87, 0x2b214, 0x4ae461a26d09d50131cf880a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0733 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0),
    ((-3, -22, 6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0xcd6f918806b20988d0a3b845, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0734 : MoveTable := (.node moves5Part0732 moves5Part0733)
/-- Generated certificate helper. -/
noncomputable def moves5Part0735 : MoveTable := (.leaf (⟨6, 20, (8, 0, 0), ((3, 6, 22), (-18, -13,
    6), (14, -18, 3)), 0x93, 0x298d0,
    0x6400a385c59a22f5c84468d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0736 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6,
    13, 18)), 0x9c, 0x22343, 0x7a86b71a08491a564ce00c452, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0737 : MoveTable := (.node moves5Part0735 moves5Part0736)
/-- Generated certificate helper. -/
noncomputable def moves5Part0738 : MoveTable := (.node moves5Part0734 moves5Part0737)
/-- Generated certificate helper. -/
noncomputable def moves5Part0739 : MoveTable := (.leaf (⟨3, 0, (8,
    0, 0), ((3, -18, 14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea,
    0x4112c5cc2d1386a896463820f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0740 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14,
    18, -3)), 0x6c, 0x21685, 0x419901c4e19b94f02cb2111a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0741 : MoveTable := (.node moves5Part0739 moves5Part0740)
/-- Generated certificate helper. -/
noncomputable def moves5Part0742 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0),
    ((-3, 22, -6), (18, 6, 13), (14, -3, -18)), 0x2d, 0x22343, 0x7ae61010d24c18d289c752071, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0743 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42,
    0x3b9488b1227acc02902d84a63, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0744 : MoveTable := (.node moves5Part0742 moves5Part0743)
/-- Generated certificate helper. -/
noncomputable def moves5Part0745 : MoveTable := (.node moves5Part0741 moves5Part0744)
/-- Generated certificate helper. -/
noncomputable def moves5Part0746 : MoveTable := (.node moves5Part0738 moves5Part0745)
/-- Generated certificate helper. -/
noncomputable def moves5Part0747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0748 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0749 : MoveTable := (.node moves5Part0747 moves5Part0748)
/-- Generated certificate helper. -/
noncomputable def moves5Part0750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0751 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0752 : MoveTable := (.node moves5Part0750 moves5Part0751)
/-- Generated certificate helper. -/
noncomputable def moves5Part0753 : MoveTable := (.node moves5Part0749 moves5Part0752)
/-- Generated certificate helper. -/
noncomputable def moves5Part0754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0755 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0756 : MoveTable := (.node moves5Part0754 moves5Part0755)
/-- Generated certificate helper. -/
noncomputable def moves5Part0757 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0759 : MoveTable := (.node moves5Part0757 moves5Part0758)
/-- Generated certificate helper. -/
noncomputable def moves5Part0760 : MoveTable := (.node moves5Part0756 moves5Part0759)
/-- Generated certificate helper. -/
noncomputable def moves5Part0761 : MoveTable := (.node moves5Part0753 moves5Part0760)
/-- Generated certificate helper. -/
noncomputable def moves5Part0762 : MoveTable := (.node moves5Part0746 moves5Part0761)
/-- Generated certificate helper. -/
noncomputable def moves5Part0763 : MoveTable := (.node moves5Part0731 moves5Part0762)
/-- Generated certificate helper. -/
noncomputable def moves5Part0764 : MoveTable := (.node moves5Part0700 moves5Part0763)
/-- Generated certificate helper. -/
noncomputable def moves5Part0765 : MoveTable := (.node moves5Part0637 moves5Part0764)
/-- Generated certificate helper. -/
noncomputable def moves5Part0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0x811220b40a5c9e87326588ce6, 0xb384801a076b2219ac69a3e4a292b7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0),
    ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0768 : MoveTable := (.node moves5Part0766 moves5Part0767)
/-- Generated certificate helper. -/
noncomputable def moves5Part0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0, 0x28de88ac017255020a679198d, 0x7411101a9655d676bcb56492110c93⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0770 : MoveTable := (.leaf (⟨7, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0771 : MoveTable := (.node moves5Part0769 moves5Part0770)
/-- Generated certificate helper. -/
noncomputable def moves5Part0772 : MoveTable := (.node moves5Part0768 moves5Part0771)
/-- Generated certificate helper. -/
noncomputable def moves5Part0773 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0775 : MoveTable := (.node moves5Part0773 moves5Part0774)
/-- Generated certificate helper. -/
noncomputable def moves5Part0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0778 : MoveTable := (.node moves5Part0776 moves5Part0777)
/-- Generated certificate helper. -/
noncomputable def moves5Part0779 : MoveTable := (.node moves5Part0775 moves5Part0778)
/-- Generated certificate helper. -/
noncomputable def moves5Part0780 : MoveTable := (.node moves5Part0772 moves5Part0779)
/-- Generated certificate helper. -/
noncomputable def moves5Part0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0783 : MoveTable := (.node moves5Part0781 moves5Part0782)
/-- Generated certificate helper. -/
noncomputable def moves5Part0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0785 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0786 : MoveTable := (.node moves5Part0784 moves5Part0785)
/-- Generated certificate helper. -/
noncomputable def moves5Part0787 : MoveTable := (.node moves5Part0783 moves5Part0786)
/-- Generated certificate helper. -/
noncomputable def moves5Part0788 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0790 : MoveTable := (.node moves5Part0788 moves5Part0789)
/-- Generated certificate helper. -/
noncomputable def moves5Part0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0793 : MoveTable := (.node moves5Part0791 moves5Part0792)
/-- Generated certificate helper. -/
noncomputable def moves5Part0794 : MoveTable := (.node moves5Part0790 moves5Part0793)
/-- Generated certificate helper. -/
noncomputable def moves5Part0795 : MoveTable := (.node moves5Part0787 moves5Part0794)
/-- Generated certificate helper. -/
noncomputable def moves5Part0796 : MoveTable := (.node moves5Part0780 moves5Part0795)
/-- Generated certificate helper. -/
noncomputable def moves5Part0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0799 : MoveTable := (.node moves5Part0797 moves5Part0798)
/-- Generated certificate helper. -/
noncomputable def moves5Part0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0802 : MoveTable := (.node moves5Part0800 moves5Part0801)
/-- Generated certificate helper. -/
noncomputable def moves5Part0803 : MoveTable := (.node moves5Part0799 moves5Part0802)
/-- Generated certificate helper. -/
noncomputable def moves5Part0804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0805 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0806 : MoveTable := (.node moves5Part0804 moves5Part0805)
/-- Generated certificate helper. -/
noncomputable def moves5Part0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0809 : MoveTable := (.node moves5Part0807 moves5Part0808)
/-- Generated certificate helper. -/
noncomputable def moves5Part0810 : MoveTable := (.node moves5Part0806 moves5Part0809)
/-- Generated certificate helper. -/
noncomputable def moves5Part0811 : MoveTable := (.node moves5Part0803 moves5Part0810)
/-- Generated certificate helper. -/
noncomputable def moves5Part0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0814 : MoveTable := (.node moves5Part0812 moves5Part0813)
/-- Generated certificate helper. -/
noncomputable def moves5Part0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0816 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0817 : MoveTable := (.node moves5Part0815 moves5Part0816)
/-- Generated certificate helper. -/
noncomputable def moves5Part0818 : MoveTable := (.node moves5Part0814 moves5Part0817)
/-- Generated certificate helper. -/
noncomputable def moves5Part0819 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0820 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0821 : MoveTable := (.node moves5Part0819 moves5Part0820)
/-- Generated certificate helper. -/
noncomputable def moves5Part0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0824 : MoveTable := (.node moves5Part0822 moves5Part0823)
/-- Generated certificate helper. -/
noncomputable def moves5Part0825 : MoveTable := (.node moves5Part0821 moves5Part0824)
/-- Generated certificate helper. -/
noncomputable def moves5Part0826 : MoveTable := (.node moves5Part0818 moves5Part0825)
/-- Generated certificate helper. -/
noncomputable def moves5Part0827 : MoveTable := (.node moves5Part0811 moves5Part0826)
/-- Generated certificate helper. -/
noncomputable def moves5Part0828 : MoveTable := (.node moves5Part0796 moves5Part0827)
/-- Generated certificate helper. -/
noncomputable def moves5Part0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0,
    -3)), 0x39, 0, 0x191012a847901a64cdd08b16f, 0x620cbad0e38004f885536a5d729256⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0831 : MoveTable := (.node moves5Part0829 moves5Part0830)
/-- Generated certificate helper. -/
noncomputable def moves5Part0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0, 0x128e0199612b0936a5d093e28,
    0xef14954e6989482c52ad8e19bd0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0834 : MoveTable := (.node moves5Part0832 moves5Part0833)
/-- Generated certificate helper. -/
noncomputable def moves5Part0835 : MoveTable := (.node moves5Part0831 moves5Part0834)
/-- Generated certificate helper. -/
noncomputable def moves5Part0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0837 : MoveTable := (.leaf (⟨3, 5, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0838 : MoveTable := (.node moves5Part0836 moves5Part0837)
/-- Generated certificate helper. -/
noncomputable def moves5Part0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0841 : MoveTable := (.node moves5Part0839 moves5Part0840)
/-- Generated certificate helper. -/
noncomputable def moves5Part0842 : MoveTable := (.node moves5Part0838 moves5Part0841)
/-- Generated certificate helper. -/
noncomputable def moves5Part0843 : MoveTable := (.node moves5Part0835 moves5Part0842)
/-- Generated certificate helper. -/
noncomputable def moves5Part0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0846 : MoveTable := (.node moves5Part0844 moves5Part0845)
/-- Generated certificate helper. -/
noncomputable def moves5Part0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0849 : MoveTable := (.node moves5Part0847 moves5Part0848)
/-- Generated certificate helper. -/
noncomputable def moves5Part0850 : MoveTable := (.node moves5Part0846 moves5Part0849)
/-- Generated certificate helper. -/
noncomputable def moves5Part0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0853 : MoveTable := (.node moves5Part0851 moves5Part0852)
/-- Generated certificate helper. -/
noncomputable def moves5Part0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0856 : MoveTable := (.node moves5Part0854 moves5Part0855)
/-- Generated certificate helper. -/
noncomputable def moves5Part0857 : MoveTable := (.node moves5Part0853 moves5Part0856)
/-- Generated certificate helper. -/
noncomputable def moves5Part0858 : MoveTable := (.node moves5Part0850 moves5Part0857)
/-- Generated certificate helper. -/
noncomputable def moves5Part0859 : MoveTable := (.node moves5Part0843 moves5Part0858)
/-- Generated certificate helper. -/
noncomputable def moves5Part0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0862 : MoveTable := (.node moves5Part0860 moves5Part0861)
/-- Generated certificate helper. -/
noncomputable def moves5Part0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0865 : MoveTable := (.node moves5Part0863 moves5Part0864)
/-- Generated certificate helper. -/
noncomputable def moves5Part0866 : MoveTable := (.node moves5Part0862 moves5Part0865)
/-- Generated certificate helper. -/
noncomputable def moves5Part0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0869 : MoveTable := (.node moves5Part0867 moves5Part0868)
/-- Generated certificate helper. -/
noncomputable def moves5Part0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0872 : MoveTable := (.node moves5Part0870 moves5Part0871)
/-- Generated certificate helper. -/
noncomputable def moves5Part0873 : MoveTable := (.node moves5Part0869 moves5Part0872)
/-- Generated certificate helper. -/
noncomputable def moves5Part0874 : MoveTable := (.node moves5Part0866 moves5Part0873)
/-- Generated certificate helper. -/
noncomputable def moves5Part0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0877 : MoveTable := (.node moves5Part0875 moves5Part0876)
/-- Generated certificate helper. -/
noncomputable def moves5Part0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0880 : MoveTable := (.node moves5Part0878 moves5Part0879)
/-- Generated certificate helper. -/
noncomputable def moves5Part0881 : MoveTable := (.node moves5Part0877 moves5Part0880)
/-- Generated certificate helper. -/
noncomputable def moves5Part0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0884 : MoveTable := (.node moves5Part0882 moves5Part0883)
/-- Generated certificate helper. -/
noncomputable def moves5Part0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0887 : MoveTable := (.node moves5Part0885 moves5Part0886)
/-- Generated certificate helper. -/
noncomputable def moves5Part0888 : MoveTable := (.node moves5Part0884 moves5Part0887)
/-- Generated certificate helper. -/
noncomputable def moves5Part0889 : MoveTable := (.node moves5Part0881 moves5Part0888)
/-- Generated certificate helper. -/
noncomputable def moves5Part0890 : MoveTable := (.node moves5Part0874 moves5Part0889)
/-- Generated certificate helper. -/
noncomputable def moves5Part0891 : MoveTable := (.node moves5Part0859 moves5Part0890)
/-- Generated certificate helper. -/
noncomputable def moves5Part0892 : MoveTable := (.node moves5Part0828 moves5Part0891)
/-- Generated certificate helper. -/
noncomputable def moves5Part0893 : MoveTable := (.leaf (⟨10, 5, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (18, -1, 6)), 0x8d, 0x21a13, 0,
    0xaa229a5c82805a362acf2c80772cd3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0894 : MoveTable := (.leaf (⟨0, 7, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6),
    (-6, -6, -17)), 0x1b, 0x58ca, 0, 0xa054caca072216e4c4b3b5cc21b40f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0895 : MoveTable := (.node moves5Part0893 moves5Part0894)
/-- Generated certificate helper. -/
noncomputable def moves5Part0896 : MoveTable := (.leaf (⟨5, 1,
    (1, 0, 0), ((1, -6, -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0,
    0x48e16285e46aeae009949a0ca3c6f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0897 : MoveTable := (.leaf (⟨4, 5, (18, 0, 0), ((-1, 6, -18), (-6, 17,
    6),
    (-18, -6, -1)), 0xe4, 0x210ea, 0, 0xa4495122e96c061b31ea700c59c967⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0898 : MoveTable := (.node moves5Part0896 moves5Part0897)
/-- Generated certificate helper. -/
noncomputable def moves5Part0899 : MoveTable := (.node moves5Part0895 moves5Part0898)
/-- Generated certificate helper. -/
noncomputable def moves5Part0900 : MoveTable := (.leaf (⟨11, 6, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (-6, -17, -6)), 0x72, 0x2074a, 0,
    0x5d121b02b029e6f439b222a373086c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0901 : MoveTable := (.leaf (⟨3, 5, (1, 0, 0), ((1, 6, 18), (6, 17,
    -6), (18,
    -6, 1)), 0x4e, 0xc4e8, 0, 0x38a694ceb6594f834238d2a440937⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0902 : MoveTable := (.node moves5Part0900 moves5Part0901)
/-- Generated certificate helper. -/
noncomputable def moves5Part0903 : MoveTable := (.leaf (⟨6, 0, (1, 0, 0),
    ((1, 18, -6), (-18, -1, -6), (-6, 6, 17)), 0x1b, 0x1d284, 0,
    0x5eb27a4d36a163a0aca61dc428611⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0904 : MoveTable := (.leaf (⟨5, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (18, 1, -6)), 0x8d, 0x2205d, 0, 0x28e1355972238d76452fa050d01ea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0905 : MoveTable := (.node moves5Part0903 moves5Part0904)
/-- Generated certificate helper. -/
noncomputable def moves5Part0906 : MoveTable := (.node moves5Part0902 moves5Part0905)
/-- Generated certificate helper. -/
noncomputable def moves5Part0907 : MoveTable := (.node moves5Part0899 moves5Part0906)
/-- Generated certificate helper. -/
noncomputable def moves5Part0908 : MoveTable := (.leaf (⟨3, 8, (10, 0, 0), ((-17, 6, 6), (6, 18,
    -1), (6, -1, 18)), 0x27, 0x1ab01, 0,
    0x9aeb1b96874a904b39ed80e4c30440⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0909 : MoveTable := (.leaf (⟨11, 10, (9, 0, 0), ((17, -6, 6), (6, 18,
    1), (-6,
    1, 18)), 0x27, 0x108e9, 0, 0x9c6f01a432520eb6d58f2d8d42004e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0910 : MoveTable := (.node moves5Part0908 moves5Part0909)
/-- Generated certificate helper. -/
noncomputable def moves5Part0911 : MoveTable := (.leaf (⟨4, 9, (9, 0,
    0), ((17, 6, -6), (-6, -1, -18), (6, -18, -1)), 0xe4, 0x19115, 0,
    0x3cdb128861649ee42c0955eb635090⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0912 : MoveTable := (.leaf (⟨7, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18),
    (6, -18, 1)), 0xe4, 0x1306c, 0, 0x91a0218181b3dcd4a144ade7459e25⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0913 : MoveTable := (.node moves5Part0911 moves5Part0912)
/-- Generated certificate helper. -/
noncomputable def moves5Part0914 : MoveTable := (.node moves5Part0910 moves5Part0913)
/-- Generated certificate helper. -/
noncomputable def moves5Part0915 : MoveTable := (.leaf (⟨10, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4, 0,
    0x752cd04535b9d939146242c8f81941⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0916 : MoveTable := (.leaf (⟨7, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x93, 0x11163, 0, 0x89d8b214084985690e740d5ed83aea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0917 : MoveTable := (.node moves5Part0915 moves5Part0916)
/-- Generated certificate helper. -/
noncomputable def moves5Part0918 : MoveTable := (.leaf (⟨9, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6c695726c03ceec28a437996142890⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0919 : MoveTable := (.leaf (⟨10, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15),
    (6, 15, -10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0920 : MoveTable := (.node moves5Part0918 moves5Part0919)
/-- Generated certificate helper. -/
noncomputable def moves5Part0921 : MoveTable := (.node moves5Part0917 moves5Part0920)
/-- Generated certificate helper. -/
noncomputable def moves5Part0922 : MoveTable := (.node moves5Part0914 moves5Part0921)
/-- Generated certificate helper. -/
noncomputable def moves5Part0923 : MoveTable := (.node moves5Part0907 moves5Part0922)
/-- Generated certificate helper. -/
noncomputable def moves5Part0924 : MoveTable := (.leaf (⟨3, 16, (14, 0, 0), ((15, -10, 6), (-10,
    -6, 15), (6, 15, 10)), 0xe1, 0x18a54,
    0, 0x7b17198a8db8216a94c80a543248ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0925 : MoveTable := (.leaf (⟨8, 15, (5, 0, 0), ((-15, -6, -10), (10,
    -15,
    -6), (6, 10, -15)), 0x63, 0x18561, 0, 0x2b4495aa873041680dd39323743c95⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0926 : MoveTable := (.node moves5Part0924 moves5Part0925)
/-- Generated certificate helper. -/
noncomputable def moves5Part0927 : MoveTable := (.leaf (⟨11,
    13, (14, 0, 0), ((15, -6, -10), (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0,
    0x1dd6941981a904583c1489daa9c9d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0928 : MoveTable := (.leaf (⟨0, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15),
    (6, -15, -10)), 0xb4, 0x3855, 0, 0x74cb4b21ec8dcf058452682a322546⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0929 : MoveTable := (.node moves5Part0927 moves5Part0928)
/-- Generated certificate helper. -/
noncomputable def moves5Part0930 : MoveTable := (.node moves5Part0926 moves5Part0929)
/-- Generated certificate helper. -/
noncomputable def moves5Part0931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0933 : MoveTable := (.node moves5Part0931 moves5Part0932)
/-- Generated certificate helper. -/
noncomputable def moves5Part0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0936 : MoveTable := (.node moves5Part0934 moves5Part0935)
/-- Generated certificate helper. -/
noncomputable def moves5Part0937 : MoveTable := (.node moves5Part0933 moves5Part0936)
/-- Generated certificate helper. -/
noncomputable def moves5Part0938 : MoveTable := (.node moves5Part0930 moves5Part0937)
/-- Generated certificate helper. -/
noncomputable def moves5Part0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0941 : MoveTable := (.node moves5Part0939 moves5Part0940)
/-- Generated certificate helper. -/
noncomputable def moves5Part0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0944 : MoveTable := (.node moves5Part0942 moves5Part0943)
/-- Generated certificate helper. -/
noncomputable def moves5Part0945 : MoveTable := (.node moves5Part0941 moves5Part0944)
/-- Generated certificate helper. -/
noncomputable def moves5Part0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0947 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0948 : MoveTable := (.node moves5Part0946 moves5Part0947)
/-- Generated certificate helper. -/
noncomputable def moves5Part0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0951 : MoveTable := (.node moves5Part0949 moves5Part0950)
/-- Generated certificate helper. -/
noncomputable def moves5Part0952 : MoveTable := (.node moves5Part0948 moves5Part0951)
/-- Generated certificate helper. -/
noncomputable def moves5Part0953 : MoveTable := (.node moves5Part0945 moves5Part0952)
/-- Generated certificate helper. -/
noncomputable def moves5Part0954 : MoveTable := (.node moves5Part0938 moves5Part0953)
/-- Generated certificate helper. -/
noncomputable def moves5Part0955 : MoveTable := (.node moves5Part0923 moves5Part0954)
/-- Generated certificate helper. -/
noncomputable def moves5Part0956 : MoveTable := (.leaf (⟨2, 5, (8, 0, 0),
    ((3, -22, -6), (18, 6, -13), (14, -3, 18)), 0x78, 0xc4e8, 0x88c273220c9a9cf2880d5a644, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0957 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0), ((3, -14, 18), (22, -3,
    -6), (-6, -18, -13)), 0xe1, 0xd898,
    0x3c92f5c142444a4302636382d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0958 : MoveTable := (.node moves5Part0956 moves5Part0957)
/-- Generated certificate helper. -/
noncomputable def moves5Part0959 : MoveTable := (.leaf (⟨2, 22, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (-6, 13, -18)), 0x63, 0x15119, 0x8b00a9950990d62234ee09a0f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0960 : MoveTable := (.leaf (⟨4, 19, (8, 0,
    0), ((3, -6, 22), (18, -13, -6), (-14, -18, -3)), 0xc6, 0x1560c, 0x34c279e699320b505c428d11,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0961 : MoveTable := (.node moves5Part0959 moves5Part0960)
/-- Generated certificate helper. -/
noncomputable def moves5Part0962 : MoveTable := (.node moves5Part0958 moves5Part0961)
/-- Generated certificate helper. -/
noncomputable def moves5Part0963 : MoveTable := (.leaf (⟨9, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)), 0x63,
    0x1ca0a, 0xe02538b25b62f620c70cc89, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0964 : MoveTable := (.leaf (⟨8, 17, (15, 0, 0), ((-3, -18, -14), (-22,
    6,
    -3), (6, 13, -18)), 0x36, 0xd423, 0x49df252c502a09164c26681c3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0965 : MoveTable := (.node moves5Part0963 moves5Part0964)
/-- Generated certificate helper. -/
noncomputable def moves5Part0966 : MoveTable := (.leaf (⟨7, 0, (8,
    0, 0), ((3, 14, -18), (-22, -3, -6), (-6, 18, 13)), 0xe1, 0xc615, 0x9ada12218910dca91e302bcc0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0967 : MoveTable := (.leaf (⟨11, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3, -18)), 0x2d, 0xc15a,
    0x38471641067b9532492b68045, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0968 : MoveTable := (.node moves5Part0966 moves5Part0967)
/-- Generated certificate helper. -/
noncomputable def moves5Part0969 : MoveTable := (.node moves5Part0965 moves5Part0968)
/-- Generated certificate helper. -/
noncomputable def moves5Part0970 : MoveTable := (.node moves5Part0962 moves5Part0969)
/-- Generated certificate helper. -/
noncomputable def moves5Part0971 : MoveTable := (.leaf (⟨6, 15, (7, 0, 0), ((-13,
    18, 6), (6, -3, 22), (18, 14, -3)), 0x72, 0x2046b, 0x61dcd0116182149119f11ca65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0972 : MoveTable := (.leaf (⟨8, 14, (7, 0, 0), ((-13, 6, -18), (18,
    -3, -14), (-6, -22, -3)), 0x72, 0x2205d,
    0x635e450ca0445693ba4130a13, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0973 : MoveTable := (.node moves5Part0971 moves5Part0972)
/-- Generated certificate helper. -/
noncomputable def moves5Part0974 : MoveTable := (.leaf (⟨7, 8, (7, 0, 0), ((-13, -6, 18), (18, 3,
    14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0975 : MoveTable := (.leaf (⟨9, 15, (7, 0,
    0), ((-13, -18, -6), (6, 3, -22), (18, -14, 3)), 0x8d, 0x2074a, 0x6b8ec0ac804a9102ce438bcc2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0976 : MoveTable := (.node moves5Part0974 moves5Part0975)
/-- Generated certificate helper. -/
noncomputable def moves5Part0977 : MoveTable := (.node moves5Part0973 moves5Part0976)
/-- Generated certificate helper. -/
noncomputable def moves5Part0978 : MoveTable := (.leaf (⟨4, 14, (7, 0, 0), ((-13, -6, -18), (18,
    3, -14), (-6, 22, -3)),
    0x27, 0x14a58, 0x5146063da45a51184cc2904ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0979 : MoveTable := (.leaf (⟨6, 11, (16, 0, 0), ((13, 18, -6),
    (18, -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0980 : MoveTable := (.node moves5Part0978 moves5Part0979)
/-- Generated certificate helper. -/
noncomputable def moves5Part0981 : MoveTable := (.leaf (⟨2, 12, (16, 0, 0), ((13, -18, 6), (6, -3,
    -22), (18, 14, 3)), 0x27, 0x1c350,
    0x30d07701af5cd490964c89050, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0982 : MoveTable := (.leaf (⟨10, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6,
    22, -3)), 0x8d, 0xd0d4, 0x888b2c6136a50a9180e19d8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0983 : MoveTable := (.node moves5Part0981 moves5Part0982)
/-- Generated certificate helper. -/
noncomputable def moves5Part0984 : MoveTable := (.node moves5Part0980 moves5Part0983)
/-- Generated certificate helper. -/
noncomputable def moves5Part0985 : MoveTable := (.node moves5Part0977 moves5Part0984)
/-- Generated certificate helper. -/
noncomputable def moves5Part0986 : MoveTable := (.node moves5Part0970 moves5Part0985)
/-- Generated certificate helper. -/
noncomputable def moves5Part0987 : MoveTable := (.leaf (⟨8, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)), 0x2d, 0x202d5,
    0x5a5a02a9f23850c2423371862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0988 : MoveTable := (.leaf (⟨3, 20, (8, 0, 0), ((3, 22, -6), (-18, 6,
    13), (14,
    3, 18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0989 : MoveTable := (.node moves5Part0987 moves5Part0988)
/-- Generated certificate helper. -/
noncomputable def moves5Part0990 : MoveTable := (.leaf (⟨9, 6, (8, 0, 0),
    ((3, 6, 22), (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0x8b44929267721925bc0181943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0991 : MoveTable := (.leaf (⟨10, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13, 18)), 0x36, 0x2a318,
    0x9a0a98818a58a4383c263b88d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0992 : MoveTable := (.node moves5Part0990 moves5Part0991)
/-- Generated certificate helper. -/
noncomputable def moves5Part0993 : MoveTable := (.node moves5Part0989 moves5Part0992)
/-- Generated certificate helper. -/
noncomputable def moves5Part0994 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((3, -18, 14),
    (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0x509704bcf2244a870da009993, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0995 : MoveTable := (.leaf (⟨5, 16,
    (8, 0, 0), ((3, -6, -22), (14, 18, -3), (18, -13, 6)), 0x9c, 0x284cc,
    0x40e2d330a474d3212cef0060a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0996 : MoveTable := (.node moves5Part0994 moves5Part0995)
/-- Generated certificate helper. -/
noncomputable def moves5Part0997 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (18, 6, 13)), 0xe1, 0x28711, 0x8a1a32988c4ba5301e0252c2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0998 : MoveTable := (.leaf (⟨4, 4, (8, 0, 0),
    ((3, -14, -18), (6, 18, -13), (-22, 3, -6)), 0x87, 0x23a42, 0x3b9488b1227acc02902d84a63,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part0999 : MoveTable := (.node moves5Part0997 moves5Part0998)
/-- Generated certificate helper. -/
noncomputable def moves5Part1000 : MoveTable := (.node moves5Part0996 moves5Part0999)
/-- Generated certificate helper. -/
noncomputable def moves5Part1001 : MoveTable := (.node moves5Part0993 moves5Part1000)
/-- Generated certificate helper. -/
noncomputable def moves5Part1002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1003 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1004 : MoveTable := (.node moves5Part1002 moves5Part1003)
/-- Generated certificate helper. -/
noncomputable def moves5Part1005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1006 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1007 : MoveTable := (.node moves5Part1005 moves5Part1006)
/-- Generated certificate helper. -/
noncomputable def moves5Part1008 : MoveTable := (.node moves5Part1004 moves5Part1007)
/-- Generated certificate helper. -/
noncomputable def moves5Part1009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1011 : MoveTable := (.node moves5Part1009 moves5Part1010)
/-- Generated certificate helper. -/
noncomputable def moves5Part1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1014 : MoveTable := (.node moves5Part1012 moves5Part1013)
/-- Generated certificate helper. -/
noncomputable def moves5Part1015 : MoveTable := (.node moves5Part1011 moves5Part1014)
/-- Generated certificate helper. -/
noncomputable def moves5Part1016 : MoveTable := (.node moves5Part1008 moves5Part1015)
/-- Generated certificate helper. -/
noncomputable def moves5Part1017 : MoveTable := (.node moves5Part1001 moves5Part1016)
/-- Generated certificate helper. -/
noncomputable def moves5Part1018 : MoveTable := (.node moves5Part0986 moves5Part1017)
/-- Generated certificate helper. -/
noncomputable def moves5Part1019 : MoveTable := (.node moves5Part0955 moves5Part1018)
/-- Generated certificate helper. -/
noncomputable def moves5Part1020 : MoveTable := (.node moves5Part0892 moves5Part1019)
/-- Generated certificate helper. -/
noncomputable def moves5Part1021 : MoveTable := (.node moves5Part0765 moves5Part1020)
/-- Generated certificate helper. -/
noncomputable def moves5Part1022 : MoveTable := (.node moves5Part0510 moves5Part1021)
/-- Generated certificate helper. -/
noncomputable def moves5Part1023 : MoveTable := (.leaf (⟨2, 2,
    (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x795030442b53a0994d84688c7,
    0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2,
    -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801, 0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1025 : MoveTable := (.node moves5Part1023 moves5Part1024)
/-- Generated certificate helper. -/
noncomputable def moves5Part1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1118b920e66a93319600885ee, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0),
    ((1, 2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0x22c4c41a4754da9004ae1be11,
    0xb06f16cd6780128649c2312b478d45⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1028 : MoveTable := (.node moves5Part1026 moves5Part1027)
/-- Generated certificate helper. -/
noncomputable def moves5Part1029 : MoveTable := (.node moves5Part1025 moves5Part1028)
/-- Generated certificate helper. -/
noncomputable def moves5Part1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1032 : MoveTable := (.node moves5Part1030 moves5Part1031)
/-- Generated certificate helper. -/
noncomputable def moves5Part1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1035 : MoveTable := (.node moves5Part1033 moves5Part1034)
/-- Generated certificate helper. -/
noncomputable def moves5Part1036 : MoveTable := (.node moves5Part1032 moves5Part1035)
/-- Generated certificate helper. -/
noncomputable def moves5Part1037 : MoveTable := (.node moves5Part1029 moves5Part1036)
/-- Generated certificate helper. -/
noncomputable def moves5Part1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1040 : MoveTable := (.node moves5Part1038 moves5Part1039)
/-- Generated certificate helper. -/
noncomputable def moves5Part1041 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1043 : MoveTable := (.node moves5Part1041 moves5Part1042)
/-- Generated certificate helper. -/
noncomputable def moves5Part1044 : MoveTable := (.node moves5Part1040 moves5Part1043)
/-- Generated certificate helper. -/
noncomputable def moves5Part1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1047 : MoveTable := (.node moves5Part1045 moves5Part1046)
/-- Generated certificate helper. -/
noncomputable def moves5Part1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1050 : MoveTable := (.node moves5Part1048 moves5Part1049)
/-- Generated certificate helper. -/
noncomputable def moves5Part1051 : MoveTable := (.node moves5Part1047 moves5Part1050)
/-- Generated certificate helper. -/
noncomputable def moves5Part1052 : MoveTable := (.node moves5Part1044 moves5Part1051)
/-- Generated certificate helper. -/
noncomputable def moves5Part1053 : MoveTable := (.node moves5Part1037 moves5Part1052)
/-- Generated certificate helper. -/
noncomputable def moves5Part1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1056 : MoveTable := (.node moves5Part1054 moves5Part1055)
/-- Generated certificate helper. -/
noncomputable def moves5Part1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1058 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1059 : MoveTable := (.node moves5Part1057 moves5Part1058)
/-- Generated certificate helper. -/
noncomputable def moves5Part1060 : MoveTable := (.node moves5Part1056 moves5Part1059)
/-- Generated certificate helper. -/
noncomputable def moves5Part1061 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1063 : MoveTable := (.node moves5Part1061 moves5Part1062)
/-- Generated certificate helper. -/
noncomputable def moves5Part1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1066 : MoveTable := (.node moves5Part1064 moves5Part1065)
/-- Generated certificate helper. -/
noncomputable def moves5Part1067 : MoveTable := (.node moves5Part1063 moves5Part1066)
/-- Generated certificate helper. -/
noncomputable def moves5Part1068 : MoveTable := (.node moves5Part1060 moves5Part1067)
/-- Generated certificate helper. -/
noncomputable def moves5Part1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1071 : MoveTable := (.node moves5Part1069 moves5Part1070)
/-- Generated certificate helper. -/
noncomputable def moves5Part1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1073 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1074 : MoveTable := (.node moves5Part1072 moves5Part1073)
/-- Generated certificate helper. -/
noncomputable def moves5Part1075 : MoveTable := (.node moves5Part1071 moves5Part1074)
/-- Generated certificate helper. -/
noncomputable def moves5Part1076 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1078 : MoveTable := (.node moves5Part1076 moves5Part1077)
/-- Generated certificate helper. -/
noncomputable def moves5Part1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1081 : MoveTable := (.node moves5Part1079 moves5Part1080)
/-- Generated certificate helper. -/
noncomputable def moves5Part1082 : MoveTable := (.node moves5Part1078 moves5Part1081)
/-- Generated certificate helper. -/
noncomputable def moves5Part1083 : MoveTable := (.node moves5Part1075 moves5Part1082)
/-- Generated certificate helper. -/
noncomputable def moves5Part1084 : MoveTable := (.node moves5Part1068 moves5Part1083)
/-- Generated certificate helper. -/
noncomputable def moves5Part1085 : MoveTable := (.node moves5Part1053 moves5Part1084)
/-- Generated certificate helper. -/
noncomputable def moves5Part1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0x289471a08169a405be2c74133,
    0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1088 : MoveTable := (.node moves5Part1086 moves5Part1087)
/-- Generated certificate helper. -/
noncomputable def moves5Part1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4, 0, 3)), 0xc6, 0, 0x3a84509103048cd9a60e645eb, 0x958a475da954e2113e0038eb432d88⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1090 : MoveTable := (.leaf (⟨8, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0,
    0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1091 : MoveTable := (.node moves5Part1089 moves5Part1090)
/-- Generated certificate helper. -/
noncomputable def moves5Part1092 : MoveTable := (.node moves5Part1088 moves5Part1091)
/-- Generated certificate helper. -/
noncomputable def moves5Part1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0, 0), (0,
    4, -3), (0, -3, -4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3,
    -4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0, 0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1095 : MoveTable := (.node moves5Part1093 moves5Part1094)
/-- Generated certificate helper. -/
noncomputable def moves5Part1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1098 : MoveTable := (.node moves5Part1096 moves5Part1097)
/-- Generated certificate helper. -/
noncomputable def moves5Part1099 : MoveTable := (.node moves5Part1095 moves5Part1098)
/-- Generated certificate helper. -/
noncomputable def moves5Part1100 : MoveTable := (.node moves5Part1092 moves5Part1099)
/-- Generated certificate helper. -/
noncomputable def moves5Part1101 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1103 : MoveTable := (.node moves5Part1101 moves5Part1102)
/-- Generated certificate helper. -/
noncomputable def moves5Part1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1106 : MoveTable := (.node moves5Part1104 moves5Part1105)
/-- Generated certificate helper. -/
noncomputable def moves5Part1107 : MoveTable := (.node moves5Part1103 moves5Part1106)
/-- Generated certificate helper. -/
noncomputable def moves5Part1108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1110 : MoveTable := (.node moves5Part1108 moves5Part1109)
/-- Generated certificate helper. -/
noncomputable def moves5Part1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1113 : MoveTable := (.node moves5Part1111 moves5Part1112)
/-- Generated certificate helper. -/
noncomputable def moves5Part1114 : MoveTable := (.node moves5Part1110 moves5Part1113)
/-- Generated certificate helper. -/
noncomputable def moves5Part1115 : MoveTable := (.node moves5Part1107 moves5Part1114)
/-- Generated certificate helper. -/
noncomputable def moves5Part1116 : MoveTable := (.node moves5Part1100 moves5Part1115)
/-- Generated certificate helper. -/
noncomputable def moves5Part1117 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1119 : MoveTable := (.node moves5Part1117 moves5Part1118)
/-- Generated certificate helper. -/
noncomputable def moves5Part1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1122 : MoveTable := (.node moves5Part1120 moves5Part1121)
/-- Generated certificate helper. -/
noncomputable def moves5Part1123 : MoveTable := (.node moves5Part1119 moves5Part1122)
/-- Generated certificate helper. -/
noncomputable def moves5Part1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1126 : MoveTable := (.node moves5Part1124 moves5Part1125)
/-- Generated certificate helper. -/
noncomputable def moves5Part1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1128 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1129 : MoveTable := (.node moves5Part1127 moves5Part1128)
/-- Generated certificate helper. -/
noncomputable def moves5Part1130 : MoveTable := (.node moves5Part1126 moves5Part1129)
/-- Generated certificate helper. -/
noncomputable def moves5Part1131 : MoveTable := (.node moves5Part1123 moves5Part1130)
/-- Generated certificate helper. -/
noncomputable def moves5Part1132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1134 : MoveTable := (.node moves5Part1132 moves5Part1133)
/-- Generated certificate helper. -/
noncomputable def moves5Part1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1137 : MoveTable := (.node moves5Part1135 moves5Part1136)
/-- Generated certificate helper. -/
noncomputable def moves5Part1138 : MoveTable := (.node moves5Part1134 moves5Part1137)
/-- Generated certificate helper. -/
noncomputable def moves5Part1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1141 : MoveTable := (.node moves5Part1139 moves5Part1140)
/-- Generated certificate helper. -/
noncomputable def moves5Part1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1143 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1144 : MoveTable := (.node moves5Part1142 moves5Part1143)
/-- Generated certificate helper. -/
noncomputable def moves5Part1145 : MoveTable := (.node moves5Part1141 moves5Part1144)
/-- Generated certificate helper. -/
noncomputable def moves5Part1146 : MoveTable := (.node moves5Part1138 moves5Part1145)
/-- Generated certificate helper. -/
noncomputable def moves5Part1147 : MoveTable := (.node moves5Part1131 moves5Part1146)
/-- Generated certificate helper. -/
noncomputable def moves5Part1148 : MoveTable := (.node moves5Part1116 moves5Part1147)
/-- Generated certificate helper. -/
noncomputable def moves5Part1149 : MoveTable := (.node moves5Part1085 moves5Part1148)
/-- Generated certificate helper. -/
noncomputable def moves5Part1150 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((-1, 18, 6), (6, 6,
    -17), (-18, 1, -6)), 0x27,
    0x298d0, 0, 0x2340c29ab30c1124bceaa0e365bae2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1151 : MoveTable := (.leaf (⟨2, 6, (1, 0, 0), ((1, -18, 6), (18,
    -1, -6), (-6, -6, -17)), 0x4e, 0x4ad1, 0, 0x15d8a190d1939a879e6500614aaec9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1152 : MoveTable := (.node moves5Part1150 moves5Part1151)
/-- Generated certificate helper. -/
noncomputable def moves5Part1153 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((-1, 6, 18), (6, -17,
    6), (18, 6, -1)), 0x4e, 0x14741, 0,
    0x40295089a76262f219d7828ab1ca76⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1154 : MoveTable := (.leaf (⟨7, 6, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (-6,
    17, 6)), 0x8d, 0x2046b, 0, 0x854160a68b7cce5935c860c46bc544⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1155 : MoveTable := (.node moves5Part1153 moves5Part1154)
/-- Generated certificate helper. -/
noncomputable def moves5Part1156 : MoveTable := (.node moves5Part1152 moves5Part1155)
/-- Generated certificate helper. -/
noncomputable def moves5Part1157 : MoveTable := (.leaf (⟨7, 2,
    (1, 0, 0), ((1, 6, -18), (-6, -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1158 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6),
    (-18, 6, -1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1159 : MoveTable := (.node moves5Part1157 moves5Part1158)
/-- Generated certificate helper. -/
noncomputable def moves5Part1160 : MoveTable := (.leaf (⟨10, 0,
    (1, 0, 0), ((1, 18, -6), (-18, -1, -6), (-6, 6, 17)), 0x1b, 0x1d284, 0,
    0x5eb27a4d36a163a0aca61dc428611⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1161 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (18, 1, -6)), 0x8d, 0x2205d, 0, 0x28e1355972238d76452fa050d01ea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1162 : MoveTable := (.node moves5Part1160 moves5Part1161)
/-- Generated certificate helper. -/
noncomputable def moves5Part1163 : MoveTable := (.node moves5Part1159 moves5Part1162)
/-- Generated certificate helper. -/
noncomputable def moves5Part1164 : MoveTable := (.node moves5Part1156 moves5Part1163)
/-- Generated certificate helper. -/
noncomputable def moves5Part1165 : MoveTable := (.leaf (⟨10, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1166 : MoveTable := (.leaf (⟨3, 10, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18),
    (-6, -18, -1)), 0xe4, 0x2a63, 0, 0x310a2b3a806b2af51d0bb8e618ca09⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1167 : MoveTable := (.node moves5Part1165 moves5Part1166)
/-- Generated certificate helper. -/
noncomputable def moves5Part1168 : MoveTable := (.leaf (⟨4, 10,
    (9, 0, 0), ((17, 6, -6), (6, 1, 18), (-6, 18, 1)), 0x1b, 0x270d, 0,
    0x51d6114867d58d5a0ea4c2510cc77⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1169 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (6, 1, -18)), 0x72, 0x22ec, 0, 0xb1686011c2ab5ec429678ce1748e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1170 : MoveTable := (.node moves5Part1168 moves5Part1169)
/-- Generated certificate helper. -/
noncomputable def moves5Part1171 : MoveTable := (.node moves5Part1167 moves5Part1170)
/-- Generated certificate helper. -/
noncomputable def moves5Part1172 : MoveTable := (.leaf (⟨7,
    12, (5, 0, 0), ((-15, -10, -6), (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x6424f1d576a11b7898e14a80e98905⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1173 : MoveTable := (.leaf (⟨10, 17, (14, 0, 0), ((15, 6, -10), (6,
    10, 15),
    (10, -15, 6)), 0x93, 0x11163, 0, 0x89d8b214084985690e740d5ed83aea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1174 : MoveTable := (.node moves5Part1172 moves5Part1173)
/-- Generated certificate helper. -/
noncomputable def moves5Part1175 : MoveTable := (.leaf (⟨6, 19,
    (5, 0, 0), ((-15, 6, -10), (-10, -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0,
    0x48cc0534959044b85cf1451937bac5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1176 : MoveTable := (.leaf (⟨11, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1177 : MoveTable := (.node moves5Part1175 moves5Part1176)
/-- Generated certificate helper. -/
noncomputable def moves5Part1178 : MoveTable := (.node moves5Part1174 moves5Part1177)
/-- Generated certificate helper. -/
noncomputable def moves5Part1179 : MoveTable := (.node moves5Part1171 moves5Part1178)
/-- Generated certificate helper. -/
noncomputable def moves5Part1180 : MoveTable := (.node moves5Part1164 moves5Part1179)
/-- Generated certificate helper. -/
noncomputable def moves5Part1181 : MoveTable := (.leaf (⟨1, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15), (-6, -15, -10)), 0xe1,
    0x18a54, 0, 0x7b17198a8db8216a94c80a543248ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1182 : MoveTable := (.leaf (⟨9, 15, (14, 0, 0), ((15, 6, 10),
    (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0, 0x2b4495aa873041680dd39323743c95⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1183 : MoveTable := (.node moves5Part1181 moves5Part1182)
/-- Generated certificate helper. -/
noncomputable def moves5Part1184 : MoveTable := (.leaf (⟨5, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b, 0,
    0x2410a585e690ca2bb0f3b01c9a55b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1185 : MoveTable := (.leaf (⟨4, 19, (14, 0, 0), ((15, 10, -6), (10,
    -6, 15),
    (-6, 15, 10)), 0xb4, 0x3855, 0, 0x74cb4b21ec8dcf058452682a322546⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1186 : MoveTable := (.node moves5Part1184 moves5Part1185)
/-- Generated certificate helper. -/
noncomputable def moves5Part1187 : MoveTable := (.node moves5Part1183 moves5Part1186)
/-- Generated certificate helper. -/
noncomputable def moves5Part1188 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1190 : MoveTable := (.node moves5Part1188 moves5Part1189)
/-- Generated certificate helper. -/
noncomputable def moves5Part1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1193 : MoveTable := (.node moves5Part1191 moves5Part1192)
/-- Generated certificate helper. -/
noncomputable def moves5Part1194 : MoveTable := (.node moves5Part1190 moves5Part1193)
/-- Generated certificate helper. -/
noncomputable def moves5Part1195 : MoveTable := (.node moves5Part1187 moves5Part1194)
/-- Generated certificate helper. -/
noncomputable def moves5Part1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1198 : MoveTable := (.node moves5Part1196 moves5Part1197)
/-- Generated certificate helper. -/
noncomputable def moves5Part1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1201 : MoveTable := (.node moves5Part1199 moves5Part1200)
/-- Generated certificate helper. -/
noncomputable def moves5Part1202 : MoveTable := (.node moves5Part1198 moves5Part1201)
/-- Generated certificate helper. -/
noncomputable def moves5Part1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1204 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1205 : MoveTable := (.node moves5Part1203 moves5Part1204)
/-- Generated certificate helper. -/
noncomputable def moves5Part1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1208 : MoveTable := (.node moves5Part1206 moves5Part1207)
/-- Generated certificate helper. -/
noncomputable def moves5Part1209 : MoveTable := (.node moves5Part1205 moves5Part1208)
/-- Generated certificate helper. -/
noncomputable def moves5Part1210 : MoveTable := (.node moves5Part1202 moves5Part1209)
/-- Generated certificate helper. -/
noncomputable def moves5Part1211 : MoveTable := (.node moves5Part1195 moves5Part1210)
/-- Generated certificate helper. -/
noncomputable def moves5Part1212 : MoveTable := (.node moves5Part1180 moves5Part1211)
/-- Generated certificate helper. -/
noncomputable def moves5Part1213 : MoveTable := (.leaf (⟨9, 19, (8, 0, 0),
    ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0x688063a5f362e5020c31521c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1214 : MoveTable := (.leaf (⟨5, 3, (15, 0, 0), ((-3, 14, -18), (6, 18,
    13), (-22, 3, 6)), 0xd2, 0x4ad1,
    0x2bd525b520430e1189c68cc90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1215 : MoveTable := (.node moves5Part1213 moves5Part1214)
/-- Generated certificate helper. -/
noncomputable def moves5Part1216 : MoveTable := (.leaf (⟨5, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1217 : MoveTable := (.leaf (⟨0, 19, (15, 0,
    0), ((-3, 6, -22), (-18, 13, 6), (14, 18, 3)), 0xc6, 0x1560c, 0x34c279e699320b505c428d11,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1218 : MoveTable := (.node moves5Part1216 moves5Part1217)
/-- Generated certificate helper. -/
noncomputable def moves5Part1219 : MoveTable := (.node moves5Part1215 moves5Part1218)
/-- Generated certificate helper. -/
noncomputable def moves5Part1220 : MoveTable := (.leaf (⟨3, 23, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (-18, -13, -6)),
    0x36, 0x1d811, 0x89e35c88e545b09a4e6030a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1221 : MoveTable := (.leaf (⟨7, 21, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (-22, 6, -3)), 0x6c, 0x56a1, 0x591d042831324136c8a278d87, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1222 : MoveTable := (.node moves5Part1220 moves5Part1221)
/-- Generated certificate helper. -/
noncomputable def moves5Part1223 : MoveTable := (.leaf (⟨7,
    3, (8, 0, 0), ((3, 14, -18), (-6, 18, 13), (22, 3, 6)), 0x87, 0x429d,
    0x929e5025ab09d888127133843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1224 : MoveTable := (.leaf (⟨7, 23, (15, 0, 0), ((-3, -22, -6), (14,
    3, -18),
    (18, -6, 13)), 0xe1, 0x1d508, 0x10c2f939648c14d33128994e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1225 : MoveTable := (.node moves5Part1223 moves5Part1224)
/-- Generated certificate helper. -/
noncomputable def moves5Part1226 : MoveTable := (.node moves5Part1222 moves5Part1225)
/-- Generated certificate helper. -/
noncomputable def moves5Part1227 : MoveTable := (.node moves5Part1219 moves5Part1226)
/-- Generated certificate helper. -/
noncomputable def moves5Part1228 : MoveTable := (.leaf (⟨10, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1229 : MoveTable := (.leaf (⟨9, 14, (16, 0, 0), ((13, -6, 18), (-18,
    3, 14), (6,
    22, 3)), 0x72, 0x2205d, 0x635e450ca0445693ba4130a13, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1230 : MoveTable := (.node moves5Part1228 moves5Part1229)
/-- Generated certificate helper. -/
noncomputable def moves5Part1231 : MoveTable := (.leaf (⟨8, 10, (16, 0, 0),
    ((13, 6, -18), (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1232 : MoveTable := (.leaf (⟨4, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x9c0521a0c54a96e035817c487, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1233 : MoveTable := (.node moves5Part1231 moves5Part1232)
/-- Generated certificate helper. -/
noncomputable def moves5Part1234 : MoveTable := (.node moves5Part1230 moves5Part1233)
/-- Generated certificate helper. -/
noncomputable def moves5Part1235 : MoveTable := (.leaf (⟨10, 12, (16, 0, 0), ((13, 6, 18),
    (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x418e36b9e052d338c8418148c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1236 : MoveTable := (.leaf (⟨4, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1237 : MoveTable := (.node moves5Part1235 moves5Part1236)
/-- Generated certificate helper. -/
noncomputable def moves5Part1238 : MoveTable := (.leaf (⟨3, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0x30d07701af5cd490964c89050, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1239 : MoveTable := (.leaf (⟨6, 12, (16, 0,
    0), ((13, -6, -18), (6, 22, -3), (18, -3, 14)), 0xb1, 0x1c445, 0x19cc803dcd9a56a610b008a51,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1240 : MoveTable := (.node moves5Part1238 moves5Part1239)
/-- Generated certificate helper. -/
noncomputable def moves5Part1241 : MoveTable := (.node moves5Part1237 moves5Part1240)
/-- Generated certificate helper. -/
noncomputable def moves5Part1242 : MoveTable := (.node moves5Part1234 moves5Part1241)
/-- Generated certificate helper. -/
noncomputable def moves5Part1243 : MoveTable := (.node moves5Part1227 moves5Part1242)
/-- Generated certificate helper. -/
noncomputable def moves5Part1244 : MoveTable := (.leaf (⟨9, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6,
    -18, 13)), 0x4b, 0x2205d, 0x52de3321d02152d04672608e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1245 : MoveTable := (.leaf (⟨8, 5, (8, 0, 0), ((3, 22,
    -6), (18, -6, -13), (14, 3, 18)), 0x87, 0x210ea, 0x3410c8846773e6a91169034a2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1246 : MoveTable := (.node moves5Part1244 moves5Part1245)
/-- Generated certificate helper. -/
noncomputable def moves5Part1247 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (18, 13, -6)), 0x9c, 0x23a42,
    0x938aa10e006adf1430e698524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1248 : MoveTable := (.leaf (⟨3, 3, (8, 0, 0), ((3, 18, -14), (-6, -13,
    -18),
    (22, -6, -3)), 0xc6, 0x2074a, 0x6ac097964a41d8174464140d3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1249 : MoveTable := (.node moves5Part1247 moves5Part1248)
/-- Generated certificate helper. -/
noncomputable def moves5Part1250 : MoveTable := (.node moves5Part1246 moves5Part1249)
/-- Generated certificate helper. -/
noncomputable def moves5Part1251 : MoveTable := (.leaf (⟨1,
    17, (15, 0, 0), ((-3, 18, -14), (-22, -6, -3), (6, -13, -18)), 0x63, 0x29622,
    0x509704bcf2244a870da009993, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1252 : MoveTable := (.leaf (⟨0, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18,
    -13, 6)), 0x63, 0x2b214, 0x5924e0bc436c1512a00c39a69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1253 : MoveTable := (.node moves5Part1251 moves5Part1252)
/-- Generated certificate helper. -/
noncomputable def moves5Part1254 : MoveTable := (.leaf (⟨7, 16, (15, 0, 0),
    ((-3, 22, -6), (-14, 3, 18), (-18, -6, -13)), 0xe1, 0x28711, 0x8a1a32988c4ba5301e0252c2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1255 : MoveTable := (.leaf (⟨6, 3, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (-22, 3, -6)), 0x78, 0x20a99,
    0x352b93d456202710cce9c604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1256 : MoveTable := (.node moves5Part1254 moves5Part1255)
/-- Generated certificate helper. -/
noncomputable def moves5Part1257 : MoveTable := (.node moves5Part1253 moves5Part1256)
/-- Generated certificate helper. -/
noncomputable def moves5Part1258 : MoveTable := (.node moves5Part1250 moves5Part1257)
/-- Generated certificate helper. -/
noncomputable def moves5Part1259 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1261 : MoveTable := (.node moves5Part1259 moves5Part1260)
/-- Generated certificate helper. -/
noncomputable def moves5Part1262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1264 : MoveTable := (.node moves5Part1262 moves5Part1263)
/-- Generated certificate helper. -/
noncomputable def moves5Part1265 : MoveTable := (.node moves5Part1261 moves5Part1264)
/-- Generated certificate helper. -/
noncomputable def moves5Part1266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1267 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1268 : MoveTable := (.node moves5Part1266 moves5Part1267)
/-- Generated certificate helper. -/
noncomputable def moves5Part1269 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1271 : MoveTable := (.node moves5Part1269 moves5Part1270)
/-- Generated certificate helper. -/
noncomputable def moves5Part1272 : MoveTable := (.node moves5Part1268 moves5Part1271)
/-- Generated certificate helper. -/
noncomputable def moves5Part1273 : MoveTable := (.node moves5Part1265 moves5Part1272)
/-- Generated certificate helper. -/
noncomputable def moves5Part1274 : MoveTable := (.node moves5Part1258 moves5Part1273)
/-- Generated certificate helper. -/
noncomputable def moves5Part1275 : MoveTable := (.node moves5Part1243 moves5Part1274)
/-- Generated certificate helper. -/
noncomputable def moves5Part1276 : MoveTable := (.node moves5Part1212 moves5Part1275)
/-- Generated certificate helper. -/
noncomputable def moves5Part1277 : MoveTable := (.node moves5Part1149 moves5Part1276)
/-- Generated certificate helper. -/
noncomputable def moves5Part1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x68540240495be489c5c7618a3, 0x22aefad0b24ac730b22d320ee85802⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1279 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0),
    ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1280 : MoveTable := (.node moves5Part1278 moves5Part1279)
/-- Generated certificate helper. -/
noncomputable def moves5Part1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63, 0x1118b920e66a93319600885ee,
    0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2,
    -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1283 : MoveTable := (.node moves5Part1281 moves5Part1282)
/-- Generated certificate helper. -/
noncomputable def moves5Part1284 : MoveTable := (.node moves5Part1280 moves5Part1283)
/-- Generated certificate helper. -/
noncomputable def moves5Part1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1286 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1287 : MoveTable := (.node moves5Part1285 moves5Part1286)
/-- Generated certificate helper. -/
noncomputable def moves5Part1288 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1290 : MoveTable := (.node moves5Part1288 moves5Part1289)
/-- Generated certificate helper. -/
noncomputable def moves5Part1291 : MoveTable := (.node moves5Part1287 moves5Part1290)
/-- Generated certificate helper. -/
noncomputable def moves5Part1292 : MoveTable := (.node moves5Part1284 moves5Part1291)
/-- Generated certificate helper. -/
noncomputable def moves5Part1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1295 : MoveTable := (.node moves5Part1293 moves5Part1294)
/-- Generated certificate helper. -/
noncomputable def moves5Part1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1298 : MoveTable := (.node moves5Part1296 moves5Part1297)
/-- Generated certificate helper. -/
noncomputable def moves5Part1299 : MoveTable := (.node moves5Part1295 moves5Part1298)
/-- Generated certificate helper. -/
noncomputable def moves5Part1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1301 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1302 : MoveTable := (.node moves5Part1300 moves5Part1301)
/-- Generated certificate helper. -/
noncomputable def moves5Part1303 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1305 : MoveTable := (.node moves5Part1303 moves5Part1304)
/-- Generated certificate helper. -/
noncomputable def moves5Part1306 : MoveTable := (.node moves5Part1302 moves5Part1305)
/-- Generated certificate helper. -/
noncomputable def moves5Part1307 : MoveTable := (.node moves5Part1299 moves5Part1306)
/-- Generated certificate helper. -/
noncomputable def moves5Part1308 : MoveTable := (.node moves5Part1292 moves5Part1307)
/-- Generated certificate helper. -/
noncomputable def moves5Part1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1311 : MoveTable := (.node moves5Part1309 moves5Part1310)
/-- Generated certificate helper. -/
noncomputable def moves5Part1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1314 : MoveTable := (.node moves5Part1312 moves5Part1313)
/-- Generated certificate helper. -/
noncomputable def moves5Part1315 : MoveTable := (.node moves5Part1311 moves5Part1314)
/-- Generated certificate helper. -/
noncomputable def moves5Part1316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1318 : MoveTable := (.node moves5Part1316 moves5Part1317)
/-- Generated certificate helper. -/
noncomputable def moves5Part1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1321 : MoveTable := (.node moves5Part1319 moves5Part1320)
/-- Generated certificate helper. -/
noncomputable def moves5Part1322 : MoveTable := (.node moves5Part1318 moves5Part1321)
/-- Generated certificate helper. -/
noncomputable def moves5Part1323 : MoveTable := (.node moves5Part1315 moves5Part1322)
/-- Generated certificate helper. -/
noncomputable def moves5Part1324 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1326 : MoveTable := (.node moves5Part1324 moves5Part1325)
/-- Generated certificate helper. -/
noncomputable def moves5Part1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1329 : MoveTable := (.node moves5Part1327 moves5Part1328)
/-- Generated certificate helper. -/
noncomputable def moves5Part1330 : MoveTable := (.node moves5Part1326 moves5Part1329)
/-- Generated certificate helper. -/
noncomputable def moves5Part1331 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1333 : MoveTable := (.node moves5Part1331 moves5Part1332)
/-- Generated certificate helper. -/
noncomputable def moves5Part1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1336 : MoveTable := (.node moves5Part1334 moves5Part1335)
/-- Generated certificate helper. -/
noncomputable def moves5Part1337 : MoveTable := (.node moves5Part1333 moves5Part1336)
/-- Generated certificate helper. -/
noncomputable def moves5Part1338 : MoveTable := (.node moves5Part1330 moves5Part1337)
/-- Generated certificate helper. -/
noncomputable def moves5Part1339 : MoveTable := (.node moves5Part1323 moves5Part1338)
/-- Generated certificate helper. -/
noncomputable def moves5Part1340 : MoveTable := (.node moves5Part1308 moves5Part1339)
/-- Generated certificate helper. -/
noncomputable def moves5Part1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0,
    0x500473046b64ca483d286c5d2, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0),
    ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911,
    0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1343 : MoveTable := (.node moves5Part1341 moves5Part1342)
/-- Generated certificate helper. -/
noncomputable def moves5Part1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0, 0x1acc111d4024cac8a24f741a9, 0xb54277cd885c24233684182372a5ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1345 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0,
    0x3880a58c262166c93a2d425f0, 0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1346 : MoveTable := (.node moves5Part1344 moves5Part1345)
/-- Generated certificate helper. -/
noncomputable def moves5Part1347 : MoveTable := (.node moves5Part1343 moves5Part1346)
/-- Generated certificate helper. -/
noncomputable def moves5Part1348 : MoveTable := (.leaf (⟨4,
    4, (0, 4, 0), ((5, 0, 0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4,
    -3)), 0x72, 0, 0x5216919c04635cf14a6134225, 0x1942701844946d57b9ac4428954eeb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1350 : MoveTable := (.node moves5Part1348 moves5Part1349)
/-- Generated certificate helper. -/
noncomputable def moves5Part1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1353 : MoveTable := (.node moves5Part1351 moves5Part1352)
/-- Generated certificate helper. -/
noncomputable def moves5Part1354 : MoveTable := (.node moves5Part1350 moves5Part1353)
/-- Generated certificate helper. -/
noncomputable def moves5Part1355 : MoveTable := (.node moves5Part1347 moves5Part1354)
/-- Generated certificate helper. -/
noncomputable def moves5Part1356 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1358 : MoveTable := (.node moves5Part1356 moves5Part1357)
/-- Generated certificate helper. -/
noncomputable def moves5Part1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1361 : MoveTable := (.node moves5Part1359 moves5Part1360)
/-- Generated certificate helper. -/
noncomputable def moves5Part1362 : MoveTable := (.node moves5Part1358 moves5Part1361)
/-- Generated certificate helper. -/
noncomputable def moves5Part1363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1365 : MoveTable := (.node moves5Part1363 moves5Part1364)
/-- Generated certificate helper. -/
noncomputable def moves5Part1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1368 : MoveTable := (.node moves5Part1366 moves5Part1367)
/-- Generated certificate helper. -/
noncomputable def moves5Part1369 : MoveTable := (.node moves5Part1365 moves5Part1368)
/-- Generated certificate helper. -/
noncomputable def moves5Part1370 : MoveTable := (.node moves5Part1362 moves5Part1369)
/-- Generated certificate helper. -/
noncomputable def moves5Part1371 : MoveTable := (.node moves5Part1355 moves5Part1370)
/-- Generated certificate helper. -/
noncomputable def moves5Part1372 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1374 : MoveTable := (.node moves5Part1372 moves5Part1373)
/-- Generated certificate helper. -/
noncomputable def moves5Part1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1377 : MoveTable := (.node moves5Part1375 moves5Part1376)
/-- Generated certificate helper. -/
noncomputable def moves5Part1378 : MoveTable := (.node moves5Part1374 moves5Part1377)
/-- Generated certificate helper. -/
noncomputable def moves5Part1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1381 : MoveTable := (.node moves5Part1379 moves5Part1380)
/-- Generated certificate helper. -/
noncomputable def moves5Part1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1383 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1384 : MoveTable := (.node moves5Part1382 moves5Part1383)
/-- Generated certificate helper. -/
noncomputable def moves5Part1385 : MoveTable := (.node moves5Part1381 moves5Part1384)
/-- Generated certificate helper. -/
noncomputable def moves5Part1386 : MoveTable := (.node moves5Part1378 moves5Part1385)
/-- Generated certificate helper. -/
noncomputable def moves5Part1387 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1389 : MoveTable := (.node moves5Part1387 moves5Part1388)
/-- Generated certificate helper. -/
noncomputable def moves5Part1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1392 : MoveTable := (.node moves5Part1390 moves5Part1391)
/-- Generated certificate helper. -/
noncomputable def moves5Part1393 : MoveTable := (.node moves5Part1389 moves5Part1392)
/-- Generated certificate helper. -/
noncomputable def moves5Part1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1396 : MoveTable := (.node moves5Part1394 moves5Part1395)
/-- Generated certificate helper. -/
noncomputable def moves5Part1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1398 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1399 : MoveTable := (.node moves5Part1397 moves5Part1398)
/-- Generated certificate helper. -/
noncomputable def moves5Part1400 : MoveTable := (.node moves5Part1396 moves5Part1399)
/-- Generated certificate helper. -/
noncomputable def moves5Part1401 : MoveTable := (.node moves5Part1393 moves5Part1400)
/-- Generated certificate helper. -/
noncomputable def moves5Part1402 : MoveTable := (.node moves5Part1386 moves5Part1401)
/-- Generated certificate helper. -/
noncomputable def moves5Part1403 : MoveTable := (.node moves5Part1371 moves5Part1402)
/-- Generated certificate helper. -/
noncomputable def moves5Part1404 : MoveTable := (.node moves5Part1340 moves5Part1403)
/-- Generated certificate helper. -/
noncomputable def moves5Part1405 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 18, 6), (-18, 1,
    -6), (-6, -6, 17)), 0x4e,
    0x2885a, 0, 0x3c6d30ad72cd315b88881eb253281⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1406 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, -18, 6), (-6,
    -6, -17), (-18, 1, 6)), 0xd8, 0x14a58, 0, 0xd1a8380558b1e9712e619670b2a4b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1407 : MoveTable := (.node moves5Part1405 moves5Part1406)
/-- Generated certificate helper. -/
noncomputable def moves5Part1408 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 6, 18), (-18, -6,
    1), (-6, 17, -6)), 0x72, 0x5313, 0,
    0x64827a41554388b8cd25136efb00c3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1409 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (6,
    -17, -6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1410 : MoveTable := (.node moves5Part1408 moves5Part1409)
/-- Generated certificate helper. -/
noncomputable def moves5Part1411 : MoveTable := (.node moves5Part1407 moves5Part1410)
/-- Generated certificate helper. -/
noncomputable def moves5Part1412 : MoveTable := (.leaf (⟨3,
    2, (1, 0, 0), ((1, 6, -18), (-6, -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1413 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -6, -18), (-18,
    6, -1),
    (-6, -17, 6)), 0x8d, 0x56a1, 0, 0xaaa143864c591c82a671198167dda2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1414 : MoveTable := (.node moves5Part1412 moves5Part1413)
/-- Generated certificate helper. -/
noncomputable def moves5Part1415 : MoveTable := (.leaf (⟨10, 7,
    (1, 0, 0), ((1, 18, -6), (18, 1, 6), (6, -6, -17)), 0xe4, 0x545c, 0,
    0x3c2556283472d0499629781a311af6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1416 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -18, -6), (-18,
    -1, 6),
    (-6, 6, -17)), 0xb1, 0x284cc, 0, 0xbd84668de08a665411cb0d18a954f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1417 : MoveTable := (.node moves5Part1415 moves5Part1416)
/-- Generated certificate helper. -/
noncomputable def moves5Part1418 : MoveTable := (.node moves5Part1414 moves5Part1417)
/-- Generated certificate helper. -/
noncomputable def moves5Part1419 : MoveTable := (.node moves5Part1411 moves5Part1418)
/-- Generated certificate helper. -/
noncomputable def moves5Part1420 : MoveTable := (.leaf (⟨11, 8, (9, 0, 0), ((17, -6, -6), (-6,
    -18, 1), (-6, 1, -18)), 0x27, 0x1ab01, 0,
    0x9aeb1b96874a904b39ed80e4c30440⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1421 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (6,
    -1, -18)), 0x8d, 0x13a21, 0, 0x100c1932037b6ce4112aa1ee5ac66b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1422 : MoveTable := (.node moves5Part1420 moves5Part1421)
/-- Generated certificate helper. -/
noncomputable def moves5Part1423 : MoveTable := (.leaf (⟨9, 8, (10,
    0, 0), ((-17, -6, 6), (6, 1, 18), (6, -18, -1)), 0xb1, 0x1a14c, 0,
    0x895679d2b751128736cf6046080a46⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1424 : MoveTable := (.leaf (⟨5, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (-6, -1, 18)), 0x27, 0x14e5, 0, 0x4c50b49141ad2a731b1394c17d497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1425 : MoveTable := (.node moves5Part1423 moves5Part1424)
/-- Generated certificate helper. -/
noncomputable def moves5Part1426 : MoveTable := (.node moves5Part1422 moves5Part1425)
/-- Generated certificate helper. -/
noncomputable def moves5Part1427 : MoveTable := (.leaf (⟨0,
    15, (14, 0, 0), ((15, 10, 6), (-10, 6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0,
    0x7deac2491198dd0b0406524eda1562⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1428 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, 6, -10), (10,
    -15, 6),
    (6, 10, 15)), 0x63, 0x1832a, 0, 0x1c96cb42af6d2e43c426981092a84e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1429 : MoveTable := (.node moves5Part1427 moves5Part1428)
/-- Generated certificate helper. -/
noncomputable def moves5Part1430 : MoveTable := (.leaf (⟨4, 18,
    (5, 0, 0), ((-15, 6, -10), (6, -10, -15), (10, 15, -6)), 0x39, 0xa12b, 0,
    0x59c4343c168942a9d0954c1b773246⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1431 : MoveTable := (.leaf (⟨5, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1432 : MoveTable := (.node moves5Part1430 moves5Part1431)
/-- Generated certificate helper. -/
noncomputable def moves5Part1433 : MoveTable := (.node moves5Part1429 moves5Part1432)
/-- Generated certificate helper. -/
noncomputable def moves5Part1434 : MoveTable := (.node moves5Part1426 moves5Part1433)
/-- Generated certificate helper. -/
noncomputable def moves5Part1435 : MoveTable := (.node moves5Part1419 moves5Part1434)
/-- Generated certificate helper. -/
noncomputable def moves5Part1436 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (6, 15, 10)), 0x4b,
    0x3855, 0, 0x525c014ca834427252ed831f2a8ecb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1437 : MoveTable := (.leaf (⟨0, 12, (5, 0, 0), ((-15, -6, -10),
    (-10, 15, 6), (-6, -10, 15)), 0x9c, 0x3362, 0, 0x138aa42660098f1b91b4abed05b072⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1438 : MoveTable := (.node moves5Part1436 moves5Part1437)
/-- Generated certificate helper. -/
noncomputable def moves5Part1439 : MoveTable := (.leaf (⟨5, 18, (14, 0, 0), ((15, -6, -10), (-6,
    10, -15), (-10, -15, -6)), 0xc6, 0x11163, 0,
    0x919cc6dd30256740aa250590f10d67⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1440 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10),
    (10, -6, 15)), 0x2d, 0x1181d, 0, 0x65cd0925cdad0935143178ec702d02⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1441 : MoveTable := (.node moves5Part1439 moves5Part1440)
/-- Generated certificate helper. -/
noncomputable def moves5Part1442 : MoveTable := (.node moves5Part1438 moves5Part1441)
/-- Generated certificate helper. -/
noncomputable def moves5Part1443 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1445 : MoveTable := (.node moves5Part1443 moves5Part1444)
/-- Generated certificate helper. -/
noncomputable def moves5Part1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1448 : MoveTable := (.node moves5Part1446 moves5Part1447)
/-- Generated certificate helper. -/
noncomputable def moves5Part1449 : MoveTable := (.node moves5Part1445 moves5Part1448)
/-- Generated certificate helper. -/
noncomputable def moves5Part1450 : MoveTable := (.node moves5Part1442 moves5Part1449)
/-- Generated certificate helper. -/
noncomputable def moves5Part1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1453 : MoveTable := (.node moves5Part1451 moves5Part1452)
/-- Generated certificate helper. -/
noncomputable def moves5Part1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1456 : MoveTable := (.node moves5Part1454 moves5Part1455)
/-- Generated certificate helper. -/
noncomputable def moves5Part1457 : MoveTable := (.node moves5Part1453 moves5Part1456)
/-- Generated certificate helper. -/
noncomputable def moves5Part1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1459 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1460 : MoveTable := (.node moves5Part1458 moves5Part1459)
/-- Generated certificate helper. -/
noncomputable def moves5Part1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1463 : MoveTable := (.node moves5Part1461 moves5Part1462)
/-- Generated certificate helper. -/
noncomputable def moves5Part1464 : MoveTable := (.node moves5Part1460 moves5Part1463)
/-- Generated certificate helper. -/
noncomputable def moves5Part1465 : MoveTable := (.node moves5Part1457 moves5Part1464)
/-- Generated certificate helper. -/
noncomputable def moves5Part1466 : MoveTable := (.node moves5Part1450 moves5Part1465)
/-- Generated certificate helper. -/
noncomputable def moves5Part1467 : MoveTable := (.node moves5Part1435 moves5Part1466)
/-- Generated certificate helper. -/
noncomputable def moves5Part1468 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1469 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, -14, 18), (-22, 3,
    6), (6, 18, 13)), 0x1e, 0x15843,
    0x454c44d255c84309e047b4ce, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1470 : MoveTable := (.node moves5Part1468 moves5Part1469)
/-- Generated certificate helper. -/
noncomputable def moves5Part1471 : MoveTable := (.leaf (⟨1, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1472 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0),
    ((-3, 6, -22), (14, 18, 3), (-18, 13, 6)), 0xc9, 0x1c445, 0x14060915ca7c5ab492613990c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1473 : MoveTable := (.node moves5Part1471 moves5Part1472)
/-- Generated certificate helper. -/
noncomputable def moves5Part1474 : MoveTable := (.node moves5Part1470 moves5Part1473)
/-- Generated certificate helper. -/
noncomputable def moves5Part1475 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)), 0x9c,
    0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1476 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1, 0x591d042831324136c8a278d87, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1477 : MoveTable := (.node moves5Part1475 moves5Part1476)
/-- Generated certificate helper. -/
noncomputable def moves5Part1478 : MoveTable := (.leaf (⟨6, 21,
    (15, 0, 0), ((-3, -14, 18), (6, -18, -13), (22, 3, 6)), 0xd2, 0x545c,
    0x72e040a22a01a697958d3c862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1479 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 22, 6), (-14, -3,
    18), (18,
    -6, 13)), 0xb4, 0x1c350, 0x18810749456bd713cd09610c1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1480 : MoveTable := (.node moves5Part1478 moves5Part1479)
/-- Generated certificate helper. -/
noncomputable def moves5Part1481 : MoveTable := (.node moves5Part1477 moves5Part1480)
/-- Generated certificate helper. -/
noncomputable def moves5Part1482 : MoveTable := (.node moves5Part1474 moves5Part1481)
/-- Generated certificate helper. -/
noncomputable def moves5Part1483 : MoveTable := (.leaf (⟨11, 13, (16, 0, 0), ((13, -18, -6), (18,
    14, -3), (-6, 3, -22)), 0x1b, 0x210ea,
    0x70dec21d2292968315b004e21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1484 : MoveTable := (.leaf (⟨5, 9, (7, 0, 0), ((-13, 6, -18), (6, 22,
    3), (-18,
    3, 14)), 0x4e, 0x284cc, 0x94e26504055bd091418321dcd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1485 : MoveTable := (.node moves5Part1483 moves5Part1484)
/-- Generated certificate helper. -/
noncomputable def moves5Part1486 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0),
    ((-13, -6, 18), (-18, -3, -14), (-6, 22, 3)), 0x27, 0x2a80b, 0x14e5030ca85a5ca7b0803b621, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1487 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x9c0521a0c54a96e035817c487, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1488 : MoveTable := (.node moves5Part1486 moves5Part1487)
/-- Generated certificate helper. -/
noncomputable def moves5Part1489 : MoveTable := (.node moves5Part1485 moves5Part1488)
/-- Generated certificate helper. -/
noncomputable def moves5Part1490 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 6, 18),
    (18, 3, -14), (6, -22, 3)), 0x8d, 0x15843, 0x40ca684e424ad4e63c0469c31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1491 : MoveTable := (.leaf (⟨5, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1492 : MoveTable := (.node moves5Part1490 moves5Part1491)
/-- Generated certificate helper. -/
noncomputable def moves5Part1493 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, 18, -6), (-18,
    -14, -3), (-6, 3, 22)), 0x1b, 0x15119, 0x1990598a125b92a21df16040d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1494 : MoveTable := (.leaf (⟨11, 9, (16,
    0, 0), ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1495 : MoveTable := (.node moves5Part1493 moves5Part1494)
/-- Generated certificate helper. -/
noncomputable def moves5Part1496 : MoveTable := (.node moves5Part1492 moves5Part1495)
/-- Generated certificate helper. -/
noncomputable def moves5Part1497 : MoveTable := (.node moves5Part1489 moves5Part1496)
/-- Generated certificate helper. -/
noncomputable def moves5Part1498 : MoveTable := (.node moves5Part1482 moves5Part1497)
/-- Generated certificate helper. -/
noncomputable def moves5Part1499 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13),
    (-22, -3, 6)), 0x78, 0x284cc, 0x5222122e0e301332bdac91c43, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1500 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0),
    ((-3, -22, 6), (14, 3, 18), (-18, 6, 13)), 0xe1, 0x232a8, 0x2c94e808037b62b99d2823026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1501 : MoveTable := (.node moves5Part1499 moves5Part1500)
/-- Generated certificate helper. -/
noncomputable def moves5Part1502 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (18, 13, -6)), 0x9c, 0x23a42,
    0x938aa10e006adf1430e698524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1503 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (6,
    13, 18)), 0x36, 0x2a318, 0x9a0a98818a58a4383c263b88d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1504 : MoveTable := (.node moves5Part1502 moves5Part1503)
/-- Generated certificate helper. -/
noncomputable def moves5Part1505 : MoveTable := (.node moves5Part1501 moves5Part1504)
/-- Generated certificate helper. -/
noncomputable def moves5Part1506 : MoveTable := (.leaf (⟨6, 21,
    (15, 0, 0), ((-3, 18, -14), (6, -13, -18), (22, 6, 3)), 0xc6, 0x282a3,
    0x405515b89004cc961de3289b2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1507 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14,
    18, -3)), 0x93, 0x2205d, 0x585f3248068352c3a05128dca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1508 : MoveTable := (.node moves5Part1506 moves5Part1507)
/-- Generated certificate helper. -/
noncomputable def moves5Part1509 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0),
    ((3, -22, 6), (14, -3, -18), (-18, -6, -13)), 0xb4, 0x2074a, 0x6a62221cb3449cc099e35a810, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1510 : MoveTable := (.leaf (⟨1, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a,
    0xc50a741649a406188f2635e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1511 : MoveTable := (.node moves5Part1509 moves5Part1510)
/-- Generated certificate helper. -/
noncomputable def moves5Part1512 : MoveTable := (.node moves5Part1508 moves5Part1511)
/-- Generated certificate helper. -/
noncomputable def moves5Part1513 : MoveTable := (.node moves5Part1505 moves5Part1512)
/-- Generated certificate helper. -/
noncomputable def moves5Part1514 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1516 : MoveTable := (.node moves5Part1514 moves5Part1515)
/-- Generated certificate helper. -/
noncomputable def moves5Part1517 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1519 : MoveTable := (.node moves5Part1517 moves5Part1518)
/-- Generated certificate helper. -/
noncomputable def moves5Part1520 : MoveTable := (.node moves5Part1516 moves5Part1519)
/-- Generated certificate helper. -/
noncomputable def moves5Part1521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1522 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1523 : MoveTable := (.node moves5Part1521 moves5Part1522)
/-- Generated certificate helper. -/
noncomputable def moves5Part1524 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1526 : MoveTable := (.node moves5Part1524 moves5Part1525)
/-- Generated certificate helper. -/
noncomputable def moves5Part1527 : MoveTable := (.node moves5Part1523 moves5Part1526)
/-- Generated certificate helper. -/
noncomputable def moves5Part1528 : MoveTable := (.node moves5Part1520 moves5Part1527)
/-- Generated certificate helper. -/
noncomputable def moves5Part1529 : MoveTable := (.node moves5Part1513 moves5Part1528)
/-- Generated certificate helper. -/
noncomputable def moves5Part1530 : MoveTable := (.node moves5Part1498 moves5Part1529)
/-- Generated certificate helper. -/
noncomputable def moves5Part1531 : MoveTable := (.node moves5Part1467 moves5Part1530)
/-- Generated certificate helper. -/
noncomputable def moves5Part1532 : MoveTable := (.node moves5Part1404 moves5Part1531)
/-- Generated certificate helper. -/
noncomputable def moves5Part1533 : MoveTable := (.node moves5Part1277 moves5Part1532)
/-- Generated certificate helper. -/
noncomputable def moves5Part1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1535 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1536 : MoveTable := (.node moves5Part1534 moves5Part1535)
/-- Generated certificate helper. -/
noncomputable def moves5Part1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2, 0x31dc99a86562d1100644809af, 0x64d3518a12451447b8d66c56509c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1, -2)), 0, 0xbb10,
    0xac1140de54ba0a110f3349ac, 0x24c43485922d5af59d57a5806445d0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1539 : MoveTable := (.node moves5Part1537 moves5Part1538)
/-- Generated certificate helper. -/
noncomputable def moves5Part1540 : MoveTable := (.node moves5Part1536 moves5Part1539)
/-- Generated certificate helper. -/
noncomputable def moves5Part1541 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1543 : MoveTable := (.node moves5Part1541 moves5Part1542)
/-- Generated certificate helper. -/
noncomputable def moves5Part1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1546 : MoveTable := (.node moves5Part1544 moves5Part1545)
/-- Generated certificate helper. -/
noncomputable def moves5Part1547 : MoveTable := (.node moves5Part1543 moves5Part1546)
/-- Generated certificate helper. -/
noncomputable def moves5Part1548 : MoveTable := (.node moves5Part1540 moves5Part1547)
/-- Generated certificate helper. -/
noncomputable def moves5Part1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1551 : MoveTable := (.node moves5Part1549 moves5Part1550)
/-- Generated certificate helper. -/
noncomputable def moves5Part1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1553 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1554 : MoveTable := (.node moves5Part1552 moves5Part1553)
/-- Generated certificate helper. -/
noncomputable def moves5Part1555 : MoveTable := (.node moves5Part1551 moves5Part1554)
/-- Generated certificate helper. -/
noncomputable def moves5Part1556 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1558 : MoveTable := (.node moves5Part1556 moves5Part1557)
/-- Generated certificate helper. -/
noncomputable def moves5Part1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1561 : MoveTable := (.node moves5Part1559 moves5Part1560)
/-- Generated certificate helper. -/
noncomputable def moves5Part1562 : MoveTable := (.node moves5Part1558 moves5Part1561)
/-- Generated certificate helper. -/
noncomputable def moves5Part1563 : MoveTable := (.node moves5Part1555 moves5Part1562)
/-- Generated certificate helper. -/
noncomputable def moves5Part1564 : MoveTable := (.node moves5Part1548 moves5Part1563)
/-- Generated certificate helper. -/
noncomputable def moves5Part1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1567 : MoveTable := (.node moves5Part1565 moves5Part1566)
/-- Generated certificate helper. -/
noncomputable def moves5Part1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1570 : MoveTable := (.node moves5Part1568 moves5Part1569)
/-- Generated certificate helper. -/
noncomputable def moves5Part1571 : MoveTable := (.node moves5Part1567 moves5Part1570)
/-- Generated certificate helper. -/
noncomputable def moves5Part1572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1573 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1574 : MoveTable := (.node moves5Part1572 moves5Part1573)
/-- Generated certificate helper. -/
noncomputable def moves5Part1575 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1577 : MoveTable := (.node moves5Part1575 moves5Part1576)
/-- Generated certificate helper. -/
noncomputable def moves5Part1578 : MoveTable := (.node moves5Part1574 moves5Part1577)
/-- Generated certificate helper. -/
noncomputable def moves5Part1579 : MoveTable := (.node moves5Part1571 moves5Part1578)
/-- Generated certificate helper. -/
noncomputable def moves5Part1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1582 : MoveTable := (.node moves5Part1580 moves5Part1581)
/-- Generated certificate helper. -/
noncomputable def moves5Part1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1585 : MoveTable := (.node moves5Part1583 moves5Part1584)
/-- Generated certificate helper. -/
noncomputable def moves5Part1586 : MoveTable := (.node moves5Part1582 moves5Part1585)
/-- Generated certificate helper. -/
noncomputable def moves5Part1587 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1588 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1589 : MoveTable := (.node moves5Part1587 moves5Part1588)
/-- Generated certificate helper. -/
noncomputable def moves5Part1590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1592 : MoveTable := (.node moves5Part1590 moves5Part1591)
/-- Generated certificate helper. -/
noncomputable def moves5Part1593 : MoveTable := (.node moves5Part1589 moves5Part1592)
/-- Generated certificate helper. -/
noncomputable def moves5Part1594 : MoveTable := (.node moves5Part1586 moves5Part1593)
/-- Generated certificate helper. -/
noncomputable def moves5Part1595 : MoveTable := (.node moves5Part1579 moves5Part1594)
/-- Generated certificate helper. -/
noncomputable def moves5Part1596 : MoveTable := (.node moves5Part1564 moves5Part1595)
/-- Generated certificate helper. -/
noncomputable def moves5Part1597 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0x289471a08169a405be2c74133, 0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1599 : MoveTable := (.node moves5Part1597 moves5Part1598)
/-- Generated certificate helper. -/
noncomputable def moves5Part1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0, -5, 0),
    (4, 0, 3)), 0x93, 0, 0x32c64015220b8f1621f29b60a,
    0x202724056f614f7a24d68d4628354e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3,
    0)), 0x78, 0, 0x11caa40464301b2641f35a62e, 0x715b24dae48a8338080f3558740d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1602 : MoveTable := (.node moves5Part1600 moves5Part1601)
/-- Generated certificate helper. -/
noncomputable def moves5Part1603 : MoveTable := (.node moves5Part1599 moves5Part1602)
/-- Generated certificate helper. -/
noncomputable def moves5Part1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1606 : MoveTable := (.node moves5Part1604 moves5Part1605)
/-- Generated certificate helper. -/
noncomputable def moves5Part1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1609 : MoveTable := (.node moves5Part1607 moves5Part1608)
/-- Generated certificate helper. -/
noncomputable def moves5Part1610 : MoveTable := (.node moves5Part1606 moves5Part1609)
/-- Generated certificate helper. -/
noncomputable def moves5Part1611 : MoveTable := (.node moves5Part1603 moves5Part1610)
/-- Generated certificate helper. -/
noncomputable def moves5Part1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1614 : MoveTable := (.node moves5Part1612 moves5Part1613)
/-- Generated certificate helper. -/
noncomputable def moves5Part1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1617 : MoveTable := (.node moves5Part1615 moves5Part1616)
/-- Generated certificate helper. -/
noncomputable def moves5Part1618 : MoveTable := (.node moves5Part1614 moves5Part1617)
/-- Generated certificate helper. -/
noncomputable def moves5Part1619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1621 : MoveTable := (.node moves5Part1619 moves5Part1620)
/-- Generated certificate helper. -/
noncomputable def moves5Part1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1624 : MoveTable := (.node moves5Part1622 moves5Part1623)
/-- Generated certificate helper. -/
noncomputable def moves5Part1625 : MoveTable := (.node moves5Part1621 moves5Part1624)
/-- Generated certificate helper. -/
noncomputable def moves5Part1626 : MoveTable := (.node moves5Part1618 moves5Part1625)
/-- Generated certificate helper. -/
noncomputable def moves5Part1627 : MoveTable := (.node moves5Part1611 moves5Part1626)
/-- Generated certificate helper. -/
noncomputable def moves5Part1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1630 : MoveTable := (.node moves5Part1628 moves5Part1629)
/-- Generated certificate helper. -/
noncomputable def moves5Part1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1633 : MoveTable := (.node moves5Part1631 moves5Part1632)
/-- Generated certificate helper. -/
noncomputable def moves5Part1634 : MoveTable := (.node moves5Part1630 moves5Part1633)
/-- Generated certificate helper. -/
noncomputable def moves5Part1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1636 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1637 : MoveTable := (.node moves5Part1635 moves5Part1636)
/-- Generated certificate helper. -/
noncomputable def moves5Part1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1640 : MoveTable := (.node moves5Part1638 moves5Part1639)
/-- Generated certificate helper. -/
noncomputable def moves5Part1641 : MoveTable := (.node moves5Part1637 moves5Part1640)
/-- Generated certificate helper. -/
noncomputable def moves5Part1642 : MoveTable := (.node moves5Part1634 moves5Part1641)
/-- Generated certificate helper. -/
noncomputable def moves5Part1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1645 : MoveTable := (.node moves5Part1643 moves5Part1644)
/-- Generated certificate helper. -/
noncomputable def moves5Part1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1648 : MoveTable := (.node moves5Part1646 moves5Part1647)
/-- Generated certificate helper. -/
noncomputable def moves5Part1649 : MoveTable := (.node moves5Part1645 moves5Part1648)
/-- Generated certificate helper. -/
noncomputable def moves5Part1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1651 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1652 : MoveTable := (.node moves5Part1650 moves5Part1651)
/-- Generated certificate helper. -/
noncomputable def moves5Part1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1655 : MoveTable := (.node moves5Part1653 moves5Part1654)
/-- Generated certificate helper. -/
noncomputable def moves5Part1656 : MoveTable := (.node moves5Part1652 moves5Part1655)
/-- Generated certificate helper. -/
noncomputable def moves5Part1657 : MoveTable := (.node moves5Part1649 moves5Part1656)
/-- Generated certificate helper. -/
noncomputable def moves5Part1658 : MoveTable := (.node moves5Part1642 moves5Part1657)
/-- Generated certificate helper. -/
noncomputable def moves5Part1659 : MoveTable := (.node moves5Part1627 moves5Part1658)
/-- Generated certificate helper. -/
noncomputable def moves5Part1660 : MoveTable := (.node moves5Part1596 moves5Part1659)
/-- Generated certificate helper. -/
noncomputable def moves5Part1661 : MoveTable := (.leaf (⟨3, 6, (1,
    0, 0), ((1, -18, -6), (18, -1, 6), (-6, -6, 17)), 0x1b, 0x20a99, 0,
    0xb26ab85001995e76a24e3446462857⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1662 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, 18, -6), (6, 6,
    17),
    (-18, 1, 6)), 0x8d, 0xd898, 0, 0xb896e8da833a92f44830acca60308d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1663 : MoveTable := (.node moves5Part1661 moves5Part1662)
/-- Generated certificate helper. -/
noncomputable def moves5Part1664 : MoveTable := (.leaf (⟨11, 1, (1,
    0, 0), ((1, -6, -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0,
    0x48e16285e46aeae009949a0ca3c6f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1665 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0), ((1, -6, 18), (-18, -6,
    -1),
    (-6, 17, 6)), 0x27, 0x2b460, 0, 0x9227830ae50ad41a16d4ca77301f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1666 : MoveTable := (.node moves5Part1664 moves5Part1665)
/-- Generated certificate helper. -/
noncomputable def moves5Part1667 : MoveTable := (.node moves5Part1663 moves5Part1666)
/-- Generated certificate helper. -/
noncomputable def moves5Part1668 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, 6, -18), (-18, 6,
    1), (6, 17, 6)), 0x8d, 0x23151, 0,
    0x44d4689e571028c5b5d51a6d00948f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1669 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0), ((1, 6, 18), (-18, 6,
    -1), (-6,
    -17, 6)), 0x72, 0x1d062, 0, 0x926f301aaf40dab12a96204f1641c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1670 : MoveTable := (.node moves5Part1668 moves5Part1669)
/-- Generated certificate helper. -/
noncomputable def moves5Part1671 : MoveTable := (.leaf (⟨3, 6, (1, 0,
    0), ((1, 18, -6), (18, 1, 6), (-6, 6, 17)), 0xb1, 0x429d, 0,
    0x89883532e2435d22ccef4d975a4020⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1672 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1673 : MoveTable := (.node moves5Part1671 moves5Part1672)
/-- Generated certificate helper. -/
noncomputable def moves5Part1674 : MoveTable := (.node moves5Part1670 moves5Part1673)
/-- Generated certificate helper. -/
noncomputable def moves5Part1675 : MoveTable := (.node moves5Part1667 moves5Part1674)
/-- Generated certificate helper. -/
noncomputable def moves5Part1676 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1677 : MoveTable := (.leaf (⟨6, 11, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (6,
    18, 1)), 0xb1, 0x18ab, 0, 0x84a74020565a869645cd0d4b7390cf⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1678 : MoveTable := (.node moves5Part1676 moves5Part1677)
/-- Generated certificate helper. -/
noncomputable def moves5Part1679 : MoveTable := (.leaf (⟨9, 11, (10, 0,
    0), ((-17, -6, 6), (-6, -1, -18), (-6, 18, 1)), 0x4e, 0x1754, 0,
    0xb0900a4e5048d4b6ba2c79887b96a1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1680 : MoveTable := (.leaf (⟨6, 9, (9, 0, 0), ((17, 6, 6), (-6, -1,
    18), (6,
    -18, 1)), 0xb1, 0xb0a5, 0, 0x240d4ad9570250b7b992184a26c4f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1681 : MoveTable := (.node moves5Part1679 moves5Part1680)
/-- Generated certificate helper. -/
noncomputable def moves5Part1682 : MoveTable := (.node moves5Part1678 moves5Part1681)
/-- Generated certificate helper. -/
noncomputable def moves5Part1683 : MoveTable := (.leaf (⟨10,
    18, (14, 0, 0), ((15, 10, 6), (-6, 15, -10), (-10, 6, 15)), 0x87, 0xa8c5, 0,
    0x4080bb1de30c54524eb47364934197⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1684 : MoveTable := (.leaf (⟨6, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0, 0xb01e8188eb504b1a92933498ebb609⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1685 : MoveTable := (.node moves5Part1683 moves5Part1684)
/-- Generated certificate helper. -/
noncomputable def moves5Part1686 : MoveTable := (.leaf (⟨0, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6c695726c03ceec28a437996142890⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1687 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, 10, 6), (6, 15,
    -10),
    (-10, -6, -15)), 0x87, 0x1181d, 0, 0xaa6206da8e9b0f710cb20a8d079168⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1688 : MoveTable := (.node moves5Part1686 moves5Part1687)
/-- Generated certificate helper. -/
noncomputable def moves5Part1689 : MoveTable := (.node moves5Part1685 moves5Part1688)
/-- Generated certificate helper. -/
noncomputable def moves5Part1690 : MoveTable := (.node moves5Part1682 moves5Part1689)
/-- Generated certificate helper. -/
noncomputable def moves5Part1691 : MoveTable := (.node moves5Part1675 moves5Part1690)
/-- Generated certificate helper. -/
noncomputable def moves5Part1692 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6, 15)),
    0x78, 0x11ac4, 0, 0x6b93281aec99295884aa121603d86f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1693 : MoveTable := (.leaf (⟨0, 13, (5, 0, 0), ((-15, -6,
    -10), (-6, -10, 15), (10, -15, -6)), 0x39, 0x11163, 0, 0xb0c84aee328895a01f0b3a53534f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1694 : MoveTable := (.node moves5Part1692 moves5Part1693)
/-- Generated certificate helper. -/
noncomputable def moves5Part1695 : MoveTable := (.leaf (⟨6, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10, 15), (-10, -15, -6)), 0x6c,
    0x11728, 0, 0x1dd6941981a904583c1489daa9c9d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1696 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10), (-10, 6, -15)), 0x78, 0xaa1c, 0, 0x5060623d0b18a4564ee74d411b35d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1697 : MoveTable := (.node moves5Part1695 moves5Part1696)
/-- Generated certificate helper. -/
noncomputable def moves5Part1698 : MoveTable := (.node moves5Part1694 moves5Part1697)
/-- Generated certificate helper. -/
noncomputable def moves5Part1699 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1700 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1701 : MoveTable := (.node moves5Part1699 moves5Part1700)
/-- Generated certificate helper. -/
noncomputable def moves5Part1702 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1704 : MoveTable := (.node moves5Part1702 moves5Part1703)
/-- Generated certificate helper. -/
noncomputable def moves5Part1705 : MoveTable := (.node moves5Part1701 moves5Part1704)
/-- Generated certificate helper. -/
noncomputable def moves5Part1706 : MoveTable := (.node moves5Part1698 moves5Part1705)
/-- Generated certificate helper. -/
noncomputable def moves5Part1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1709 : MoveTable := (.node moves5Part1707 moves5Part1708)
/-- Generated certificate helper. -/
noncomputable def moves5Part1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1712 : MoveTable := (.node moves5Part1710 moves5Part1711)
/-- Generated certificate helper. -/
noncomputable def moves5Part1713 : MoveTable := (.node moves5Part1709 moves5Part1712)
/-- Generated certificate helper. -/
noncomputable def moves5Part1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1715 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1716 : MoveTable := (.node moves5Part1714 moves5Part1715)
/-- Generated certificate helper. -/
noncomputable def moves5Part1717 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1719 : MoveTable := (.node moves5Part1717 moves5Part1718)
/-- Generated certificate helper. -/
noncomputable def moves5Part1720 : MoveTable := (.node moves5Part1716 moves5Part1719)
/-- Generated certificate helper. -/
noncomputable def moves5Part1721 : MoveTable := (.node moves5Part1713 moves5Part1720)
/-- Generated certificate helper. -/
noncomputable def moves5Part1722 : MoveTable := (.node moves5Part1706 moves5Part1721)
/-- Generated certificate helper. -/
noncomputable def moves5Part1723 : MoveTable := (.node moves5Part1691 moves5Part1722)
/-- Generated certificate helper. -/
noncomputable def moves5Part1724 : MoveTable := (.leaf (⟨7, 20, (8,
    0, 0), ((3, -22, -6), (-18, -6, 13), (14, -3, 18)), 0xd2, 0xd423, 0x714e1029907a233190d24ada2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1725 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, -14, 18), (-6,
    -18, -13), (22, -3, -6)), 0xd2, 0x4ad1,
    0x2bd525b520430e1189c68cc90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1726 : MoveTable := (.node moves5Part1724 moves5Part1725)
/-- Generated certificate helper. -/
noncomputable def moves5Part1727 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (6, -13, 18)), 0x9c, 0xd702, 0x93ce98096a891051b80d3066c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1728 : MoveTable := (.leaf (⟨4, 23, (15, 0,
    0), ((-3, 6, -22), (14, 18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0x1bc417124b8362a4158031d33,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1729 : MoveTable := (.node moves5Part1727 moves5Part1728)
/-- Generated certificate helper. -/
noncomputable def moves5Part1730 : MoveTable := (.node moves5Part1726 moves5Part1729)
/-- Generated certificate helper. -/
noncomputable def moves5Part1731 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)),
    0x9c, 0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1732 : MoveTable := (.leaf (⟨2, 3, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (22, -6, 3)), 0x39, 0x466a, 0x5164f4ac0d3a02c8b88380a66, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1733 : MoveTable := (.node moves5Part1731 moves5Part1732)
/-- Generated certificate helper. -/
noncomputable def moves5Part1734 : MoveTable := (.leaf (⟨5, 4,
    (8, 0, 0), ((3, 14, -18), (6, -18, -13), (-22, -3, -6)), 0x78, 0x1c445,
    0x8a5823a9c8301eb98e120b4a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1735 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3,
    -18)), 0x2d, 0xc15a, 0x38471641067b9532492b68045, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1736 : MoveTable := (.node moves5Part1734 moves5Part1735)
/-- Generated certificate helper. -/
noncomputable def moves5Part1737 : MoveTable := (.node moves5Part1733 moves5Part1736)
/-- Generated certificate helper. -/
noncomputable def moves5Part1738 : MoveTable := (.node moves5Part1730 moves5Part1737)
/-- Generated certificate helper. -/
noncomputable def moves5Part1739 : MoveTable := (.leaf (⟨1, 11,
    (7, 0, 0), ((-13, 18, 6), (-18, -14, 3), (-6, 3, -22)), 0x4e, 0x2a0e1,
    0x90a132990372d493922f0b1a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1740 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3),
    (-18, 3, 14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1741 : MoveTable := (.node moves5Part1739 moves5Part1740)
/-- Generated certificate helper. -/
noncomputable def moves5Part1742 : MoveTable := (.leaf (⟨3, 8, (7, 0,
    0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1743 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558,
    0x63c6e124e442d520c660834a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1744 : MoveTable := (.node moves5Part1742 moves5Part1743)
/-- Generated certificate helper. -/
noncomputable def moves5Part1745 : MoveTable := (.node moves5Part1741 moves5Part1744)
/-- Generated certificate helper. -/
noncomputable def moves5Part1746 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, 6, 18),
    (-6, 22, -3), (-18, -3, 14)), 0xb1, 0x4ad1, 0x58404735874a150944a69886f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1747 : MoveTable := (.leaf (⟨1, 11,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (-6, -3, -22)), 0xe4, 0x152e0,
    0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1748 : MoveTable := (.node moves5Part1746 moves5Part1747)
/-- Generated certificate helper. -/
noncomputable def moves5Part1749 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, -18, 6), (18,
    14,
    3), (-6, 3, 22)), 0x4e, 0xc15a, 0x11d2460dee5490b29a0d98031, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1750 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0),
    ((-13, 6, 18), (18, -3, 14), (6, 22, -3)), 0x8d, 0xd0d4, 0x888b2c6136a50a9180e19d8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1751 : MoveTable := (.node moves5Part1749 moves5Part1750)
/-- Generated certificate helper. -/
noncomputable def moves5Part1752 : MoveTable := (.node moves5Part1748 moves5Part1751)
/-- Generated certificate helper. -/
noncomputable def moves5Part1753 : MoveTable := (.node moves5Part1745 moves5Part1752)
/-- Generated certificate helper. -/
noncomputable def moves5Part1754 : MoveTable := (.node moves5Part1738 moves5Part1753)
/-- Generated certificate helper. -/
noncomputable def moves5Part1755 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3,
    -6)), 0x2d, 0x202d5, 0x5a5a02a9f23850c2423371862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1756 : MoveTable := (.leaf (⟨7, 20, (8, 0, 0), ((3, 22,
    -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1757 : MoveTable := (.node moves5Part1755 moves5Part1756)
/-- Generated certificate helper. -/
noncomputable def moves5Part1758 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, -6, -22), (14,
    -18, 3), (18, 13, -6)), 0xc9, 0x2b881,
    0x7488b189e18aa0d4ccc760105, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1759 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3),
    (6, 13, 18)), 0xc9, 0x29503, 0x82c4a91de9416249b0c10346e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1760 : MoveTable := (.node moves5Part1758 moves5Part1759)
/-- Generated certificate helper. -/
noncomputable def moves5Part1761 : MoveTable := (.node moves5Part1757 moves5Part1760)
/-- Generated certificate helper. -/
noncomputable def moves5Part1762 : MoveTable := (.leaf (⟨2, 18,
    (8, 0, 0), ((3, -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460,
    0x59932434733c02a78184115d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1763 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, 6, 22), (-14,
    -18, 3), (18,
    -13, 6)), 0xc9, 0x202d5, 0x489b13cc859310e1a8d0081eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1764 : MoveTable := (.node moves5Part1762 moves5Part1763)
/-- Generated certificate helper. -/
noncomputable def moves5Part1765 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0),
    ((3, -22, 6), (18, 6, 13), (14, -3, -18)), 0xd2, 0x21558, 0x6220638c3154dee115a04ac92, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1766 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42,
    0x3b9488b1227acc02902d84a63, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1767 : MoveTable := (.node moves5Part1765 moves5Part1766)
/-- Generated certificate helper. -/
noncomputable def moves5Part1768 : MoveTable := (.node moves5Part1764 moves5Part1767)
/-- Generated certificate helper. -/
noncomputable def moves5Part1769 : MoveTable := (.node moves5Part1761 moves5Part1768)
/-- Generated certificate helper. -/
noncomputable def moves5Part1770 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1772 : MoveTable := (.node moves5Part1770 moves5Part1771)
/-- Generated certificate helper. -/
noncomputable def moves5Part1773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1775 : MoveTable := (.node moves5Part1773 moves5Part1774)
/-- Generated certificate helper. -/
noncomputable def moves5Part1776 : MoveTable := (.node moves5Part1772 moves5Part1775)
/-- Generated certificate helper. -/
noncomputable def moves5Part1777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1778 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1779 : MoveTable := (.node moves5Part1777 moves5Part1778)
/-- Generated certificate helper. -/
noncomputable def moves5Part1780 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1782 : MoveTable := (.node moves5Part1780 moves5Part1781)
/-- Generated certificate helper. -/
noncomputable def moves5Part1783 : MoveTable := (.node moves5Part1779 moves5Part1782)
/-- Generated certificate helper. -/
noncomputable def moves5Part1784 : MoveTable := (.node moves5Part1776 moves5Part1783)
/-- Generated certificate helper. -/
noncomputable def moves5Part1785 : MoveTable := (.node moves5Part1769 moves5Part1784)
/-- Generated certificate helper. -/
noncomputable def moves5Part1786 : MoveTable := (.node moves5Part1754 moves5Part1785)
/-- Generated certificate helper. -/
noncomputable def moves5Part1787 : MoveTable := (.node moves5Part1723 moves5Part1786)
/-- Generated certificate helper. -/
noncomputable def moves5Part1788 : MoveTable := (.node moves5Part1660 moves5Part1787)
/-- Generated certificate helper. -/
noncomputable def moves5Part1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0),
    ((-1, 2, -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x54ca33992e621719400d0bc82,
    0x396f10342bb38cf251481565383069⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1791 : MoveTable := (.node moves5Part1789 moves5Part1790)
/-- Generated certificate helper. -/
noncomputable def moves5Part1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1794 : MoveTable := (.node moves5Part1792 moves5Part1793)
/-- Generated certificate helper. -/
noncomputable def moves5Part1795 : MoveTable := (.node moves5Part1791 moves5Part1794)
/-- Generated certificate helper. -/
noncomputable def moves5Part1796 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1798 : MoveTable := (.node moves5Part1796 moves5Part1797)
/-- Generated certificate helper. -/
noncomputable def moves5Part1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1801 : MoveTable := (.node moves5Part1799 moves5Part1800)
/-- Generated certificate helper. -/
noncomputable def moves5Part1802 : MoveTable := (.node moves5Part1798 moves5Part1801)
/-- Generated certificate helper. -/
noncomputable def moves5Part1803 : MoveTable := (.node moves5Part1795 moves5Part1802)
/-- Generated certificate helper. -/
noncomputable def moves5Part1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1806 : MoveTable := (.node moves5Part1804 moves5Part1805)
/-- Generated certificate helper. -/
noncomputable def moves5Part1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1808 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1809 : MoveTable := (.node moves5Part1807 moves5Part1808)
/-- Generated certificate helper. -/
noncomputable def moves5Part1810 : MoveTable := (.node moves5Part1806 moves5Part1809)
/-- Generated certificate helper. -/
noncomputable def moves5Part1811 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1813 : MoveTable := (.node moves5Part1811 moves5Part1812)
/-- Generated certificate helper. -/
noncomputable def moves5Part1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1816 : MoveTable := (.node moves5Part1814 moves5Part1815)
/-- Generated certificate helper. -/
noncomputable def moves5Part1817 : MoveTable := (.node moves5Part1813 moves5Part1816)
/-- Generated certificate helper. -/
noncomputable def moves5Part1818 : MoveTable := (.node moves5Part1810 moves5Part1817)
/-- Generated certificate helper. -/
noncomputable def moves5Part1819 : MoveTable := (.node moves5Part1803 moves5Part1818)
/-- Generated certificate helper. -/
noncomputable def moves5Part1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1822 : MoveTable := (.node moves5Part1820 moves5Part1821)
/-- Generated certificate helper. -/
noncomputable def moves5Part1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1825 : MoveTable := (.node moves5Part1823 moves5Part1824)
/-- Generated certificate helper. -/
noncomputable def moves5Part1826 : MoveTable := (.node moves5Part1822 moves5Part1825)
/-- Generated certificate helper. -/
noncomputable def moves5Part1827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1828 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1829 : MoveTable := (.node moves5Part1827 moves5Part1828)
/-- Generated certificate helper. -/
noncomputable def moves5Part1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1832 : MoveTable := (.node moves5Part1830 moves5Part1831)
/-- Generated certificate helper. -/
noncomputable def moves5Part1833 : MoveTable := (.node moves5Part1829 moves5Part1832)
/-- Generated certificate helper. -/
noncomputable def moves5Part1834 : MoveTable := (.node moves5Part1826 moves5Part1833)
/-- Generated certificate helper. -/
noncomputable def moves5Part1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1837 : MoveTable := (.node moves5Part1835 moves5Part1836)
/-- Generated certificate helper. -/
noncomputable def moves5Part1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1840 : MoveTable := (.node moves5Part1838 moves5Part1839)
/-- Generated certificate helper. -/
noncomputable def moves5Part1841 : MoveTable := (.node moves5Part1837 moves5Part1840)
/-- Generated certificate helper. -/
noncomputable def moves5Part1842 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1843 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1844 : MoveTable := (.node moves5Part1842 moves5Part1843)
/-- Generated certificate helper. -/
noncomputable def moves5Part1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1847 : MoveTable := (.node moves5Part1845 moves5Part1846)
/-- Generated certificate helper. -/
noncomputable def moves5Part1848 : MoveTable := (.node moves5Part1844 moves5Part1847)
/-- Generated certificate helper. -/
noncomputable def moves5Part1849 : MoveTable := (.node moves5Part1841 moves5Part1848)
/-- Generated certificate helper. -/
noncomputable def moves5Part1850 : MoveTable := (.node moves5Part1834 moves5Part1849)
/-- Generated certificate helper. -/
noncomputable def moves5Part1851 : MoveTable := (.node moves5Part1819 moves5Part1850)
/-- Generated certificate helper. -/
noncomputable def moves5Part1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0,
    3)), 0x6c, 0, 0x1152022c66706274324f6cd50, 0x53a0d18a3535a893dd855bd019c880⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1854 : MoveTable := (.node moves5Part1852 moves5Part1853)
/-- Generated certificate helper. -/
noncomputable def moves5Part1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0, 0x128e0199612b0936a5d093e28,
    0xef14954e6989482c52ad8e19bd0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1856 : MoveTable := (.leaf (⟨10, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1857 : MoveTable := (.node moves5Part1855 moves5Part1856)
/-- Generated certificate helper. -/
noncomputable def moves5Part1858 : MoveTable := (.node moves5Part1854 moves5Part1857)
/-- Generated certificate helper. -/
noncomputable def moves5Part1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x21c034a16a6b1ee90833818b1, 0xbad53a25106b1eeb56511100609c65⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0),
    ((5, 0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x4ad0a200e37b9ac2c6060ce42,
    0x208c0384a3ada32635cf5de6a4d208⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1861 : MoveTable := (.node moves5Part1859 moves5Part1860)
/-- Generated certificate helper. -/
noncomputable def moves5Part1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1864 : MoveTable := (.node moves5Part1862 moves5Part1863)
/-- Generated certificate helper. -/
noncomputable def moves5Part1865 : MoveTable := (.node moves5Part1861 moves5Part1864)
/-- Generated certificate helper. -/
noncomputable def moves5Part1866 : MoveTable := (.node moves5Part1858 moves5Part1865)
/-- Generated certificate helper. -/
noncomputable def moves5Part1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1869 : MoveTable := (.node moves5Part1867 moves5Part1868)
/-- Generated certificate helper. -/
noncomputable def moves5Part1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1872 : MoveTable := (.node moves5Part1870 moves5Part1871)
/-- Generated certificate helper. -/
noncomputable def moves5Part1873 : MoveTable := (.node moves5Part1869 moves5Part1872)
/-- Generated certificate helper. -/
noncomputable def moves5Part1874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1876 : MoveTable := (.node moves5Part1874 moves5Part1875)
/-- Generated certificate helper. -/
noncomputable def moves5Part1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1879 : MoveTable := (.node moves5Part1877 moves5Part1878)
/-- Generated certificate helper. -/
noncomputable def moves5Part1880 : MoveTable := (.node moves5Part1876 moves5Part1879)
/-- Generated certificate helper. -/
noncomputable def moves5Part1881 : MoveTable := (.node moves5Part1873 moves5Part1880)
/-- Generated certificate helper. -/
noncomputable def moves5Part1882 : MoveTable := (.node moves5Part1866 moves5Part1881)
/-- Generated certificate helper. -/
noncomputable def moves5Part1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1885 : MoveTable := (.node moves5Part1883 moves5Part1884)
/-- Generated certificate helper. -/
noncomputable def moves5Part1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1888 : MoveTable := (.node moves5Part1886 moves5Part1887)
/-- Generated certificate helper. -/
noncomputable def moves5Part1889 : MoveTable := (.node moves5Part1885 moves5Part1888)
/-- Generated certificate helper. -/
noncomputable def moves5Part1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1891 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1892 : MoveTable := (.node moves5Part1890 moves5Part1891)
/-- Generated certificate helper. -/
noncomputable def moves5Part1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1895 : MoveTable := (.node moves5Part1893 moves5Part1894)
/-- Generated certificate helper. -/
noncomputable def moves5Part1896 : MoveTable := (.node moves5Part1892 moves5Part1895)
/-- Generated certificate helper. -/
noncomputable def moves5Part1897 : MoveTable := (.node moves5Part1889 moves5Part1896)
/-- Generated certificate helper. -/
noncomputable def moves5Part1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1900 : MoveTable := (.node moves5Part1898 moves5Part1899)
/-- Generated certificate helper. -/
noncomputable def moves5Part1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1903 : MoveTable := (.node moves5Part1901 moves5Part1902)
/-- Generated certificate helper. -/
noncomputable def moves5Part1904 : MoveTable := (.node moves5Part1900 moves5Part1903)
/-- Generated certificate helper. -/
noncomputable def moves5Part1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1906 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1907 : MoveTable := (.node moves5Part1905 moves5Part1906)
/-- Generated certificate helper. -/
noncomputable def moves5Part1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1910 : MoveTable := (.node moves5Part1908 moves5Part1909)
/-- Generated certificate helper. -/
noncomputable def moves5Part1911 : MoveTable := (.node moves5Part1907 moves5Part1910)
/-- Generated certificate helper. -/
noncomputable def moves5Part1912 : MoveTable := (.node moves5Part1904 moves5Part1911)
/-- Generated certificate helper. -/
noncomputable def moves5Part1913 : MoveTable := (.node moves5Part1897 moves5Part1912)
/-- Generated certificate helper. -/
noncomputable def moves5Part1914 : MoveTable := (.node moves5Part1882 moves5Part1913)
/-- Generated certificate helper. -/
noncomputable def moves5Part1915 : MoveTable := (.node moves5Part1851 moves5Part1914)
/-- Generated certificate helper. -/
noncomputable def moves5Part1916 : MoveTable := (.leaf (⟨10, 2, (1,
    0, 0), ((1, -18, -6), (-6, -6, 17), (-18, 1, -6)), 0x72, 0x22ac8, 0,
    0x92eca9c065b99c47a62c154e06a034⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1917 : MoveTable := (.leaf (⟨8, 4, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17),
    (18, -1, -6)), 0x72, 0x15843, 0, 0x8150db46640254c5d4d7950413bc6e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1918 : MoveTable := (.node moves5Part1916 moves5Part1917)
/-- Generated certificate helper. -/
noncomputable def moves5Part1919 : MoveTable := (.leaf (⟨4, 4,
    (1, 0, 0), ((1, -6, -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0x6c4a484d164b00aadd660be8e90c47⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1920 : MoveTable := (.leaf (⟨6, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1921 : MoveTable := (.node moves5Part1919 moves5Part1920)
/-- Generated certificate helper. -/
noncomputable def moves5Part1922 : MoveTable := (.node moves5Part1918 moves5Part1921)
/-- Generated certificate helper. -/
noncomputable def moves5Part1923 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1924 : MoveTable := (.leaf (⟨9, 1, (18, 0, 0), ((-1, -6, -18), (18,
    -6, 1),
    (-6, -17, 6)), 0x27, 0x1c0a9, 0, 0x23c25b40697556da304095e2751913⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1925 : MoveTable := (.node moves5Part1923 moves5Part1924)
/-- Generated certificate helper. -/
noncomputable def moves5Part1926 : MoveTable := (.leaf (⟨4, 3,
    (1, 0, 0), ((1, 18, -6), (-6, 6, 17), (18, 1, 6)), 0x72, 0xd0d4, 0,
    0x1d2d172c577a547806486918031675⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1927 : MoveTable := (.leaf (⟨9, 5, (1, 0, 0), ((1, 18, 6), (6, -6,
    17), (18,
    1, -6)), 0x72, 0x21685, 0, 0x112f44c5151b4307d94c9996e38245⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1928 : MoveTable := (.node moves5Part1926 moves5Part1927)
/-- Generated certificate helper. -/
noncomputable def moves5Part1929 : MoveTable := (.node moves5Part1925 moves5Part1928)
/-- Generated certificate helper. -/
noncomputable def moves5Part1930 : MoveTable := (.node moves5Part1922 moves5Part1929)
/-- Generated certificate helper. -/
noncomputable def moves5Part1931 : MoveTable := (.leaf (⟨3, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1932 : MoveTable := (.leaf (⟨2, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6,
    -1, -18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1933 : MoveTable := (.node moves5Part1931 moves5Part1932)
/-- Generated certificate helper. -/
noncomputable def moves5Part1934 : MoveTable := (.leaf (⟨4, 11, (10,
    0, 0), ((-17, -6, 6), (-6, 18, 1), (-6, -1, -18)), 0x8d, 0x851d, 0,
    0x25df5304e56c5cc4a86b452d214013⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1935 : MoveTable := (.leaf (⟨0, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18),
    (6, -18, 1)), 0xe4, 0x1306c, 0, 0x91a0218181b3dcd4a144ade7459e25⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1936 : MoveTable := (.node moves5Part1934 moves5Part1935)
/-- Generated certificate helper. -/
noncomputable def moves5Part1937 : MoveTable := (.node moves5Part1933 moves5Part1936)
/-- Generated certificate helper. -/
noncomputable def moves5Part1938 : MoveTable := (.leaf (⟨4, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x6424f1d576a11b7898e14a80e98905⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1939 : MoveTable := (.leaf (⟨7, 13, (14, 0, 0), ((15, 6, -10), (6, 10,
    15),
    (-10, 15, -6)), 0xc6, 0xa12b, 0, 0x3c54d94ece7c280254a2b8d2b3202c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1940 : MoveTable := (.node moves5Part1938 moves5Part1939)
/-- Generated certificate helper. -/
noncomputable def moves5Part1941 : MoveTable := (.leaf (⟨1, 18,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (-10, -15, 6)), 0x39, 0xa12b, 0,
    0x59c4343c168942a9d0954c1b773246⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1942 : MoveTable := (.leaf (⟨11, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15),
    (6, 15, -10)), 0x1e, 0x1888d, 0, 0xb2ea37ca0cbb49409cd12a05370149⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1943 : MoveTable := (.node moves5Part1941 moves5Part1942)
/-- Generated certificate helper. -/
noncomputable def moves5Part1944 : MoveTable := (.node moves5Part1940 moves5Part1943)
/-- Generated certificate helper. -/
noncomputable def moves5Part1945 : MoveTable := (.node moves5Part1937 moves5Part1944)
/-- Generated certificate helper. -/
noncomputable def moves5Part1946 : MoveTable := (.node moves5Part1930 moves5Part1945)
/-- Generated certificate helper. -/
noncomputable def moves5Part1947 : MoveTable := (.leaf (⟨9, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10, -6, 15)), 0x87,
    0xaa1c, 0, 0x73555b860fa0e72b18492ad070448c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1948 : MoveTable := (.leaf (⟨3, 13, (5, 0, 0), ((-15, -6, -10),
    (-6, -10, 15), (10, -15, -6)), 0x39, 0x11163, 0, 0xb0c84aee328895a01f0b3a53534f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1949 : MoveTable := (.node moves5Part1947 moves5Part1948)
/-- Generated certificate helper. -/
noncomputable def moves5Part1950 : MoveTable := (.leaf (⟨9, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0,
    0x1dd6941981a904583c1489daa9c9d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1951 : MoveTable := (.leaf (⟨8, 13, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10),
    (10, -6, 15)), 0x87, 0x11ac4, 0, 0x49ae11b168216a27d200548f68b9b3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1952 : MoveTable := (.node moves5Part1950 moves5Part1951)
/-- Generated certificate helper. -/
noncomputable def moves5Part1953 : MoveTable := (.node moves5Part1949 moves5Part1952)
/-- Generated certificate helper. -/
noncomputable def moves5Part1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1956 : MoveTable := (.node moves5Part1954 moves5Part1955)
/-- Generated certificate helper. -/
noncomputable def moves5Part1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1958 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1959 : MoveTable := (.node moves5Part1957 moves5Part1958)
/-- Generated certificate helper. -/
noncomputable def moves5Part1960 : MoveTable := (.node moves5Part1956 moves5Part1959)
/-- Generated certificate helper. -/
noncomputable def moves5Part1961 : MoveTable := (.node moves5Part1953 moves5Part1960)
/-- Generated certificate helper. -/
noncomputable def moves5Part1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1964 : MoveTable := (.node moves5Part1962 moves5Part1963)
/-- Generated certificate helper. -/
noncomputable def moves5Part1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1967 : MoveTable := (.node moves5Part1965 moves5Part1966)
/-- Generated certificate helper. -/
noncomputable def moves5Part1968 : MoveTable := (.node moves5Part1964 moves5Part1967)
/-- Generated certificate helper. -/
noncomputable def moves5Part1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1970 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1971 : MoveTable := (.node moves5Part1969 moves5Part1970)
/-- Generated certificate helper. -/
noncomputable def moves5Part1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1974 : MoveTable := (.node moves5Part1972 moves5Part1973)
/-- Generated certificate helper. -/
noncomputable def moves5Part1975 : MoveTable := (.node moves5Part1971 moves5Part1974)
/-- Generated certificate helper. -/
noncomputable def moves5Part1976 : MoveTable := (.node moves5Part1968 moves5Part1975)
/-- Generated certificate helper. -/
noncomputable def moves5Part1977 : MoveTable := (.node moves5Part1961 moves5Part1976)
/-- Generated certificate helper. -/
noncomputable def moves5Part1978 : MoveTable := (.node moves5Part1946 moves5Part1977)
/-- Generated certificate helper. -/
noncomputable def moves5Part1979 : MoveTable := (.leaf (⟨3, 6, (8, 0, 0),
    ((3, -22, -6), (14, -3, 18), (-18, -6, 13)), 0xe1, 0x466a, 0x99ca41262d9218e3046f52e00, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1980 : MoveTable := (.leaf (⟨5, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1981 : MoveTable := (.node moves5Part1979 moves5Part1980)
/-- Generated certificate helper. -/
noncomputable def moves5Part1982 : MoveTable := (.leaf (⟨11, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1983 : MoveTable := (.leaf (⟨4, 6, (8, 0, 0),
    ((3, -6, 22), (14, 18, 3), (-18, 13, 6)), 0x36, 0x429d, 0x2cc87889a9649c850e060056f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1984 : MoveTable := (.node moves5Part1982 moves5Part1983)
/-- Generated certificate helper. -/
noncomputable def moves5Part1985 : MoveTable := (.node moves5Part1981 moves5Part1984)
/-- Generated certificate helper. -/
noncomputable def moves5Part1986 : MoveTable := (.leaf (⟨10, 19, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (-14, 18, 3)), 0x93,
    0x15843, 0x119a04ccef5c1928a0652382a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1987 : MoveTable := (.leaf (⟨2, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1, 0x591d042831324136c8a278d87, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1988 : MoveTable := (.node moves5Part1986 moves5Part1987)
/-- Generated certificate helper. -/
noncomputable def moves5Part1989 : MoveTable := (.leaf (⟨10, 21,
    (8, 0, 0), ((3, 14, -18), (-6, 18, 13), (-22, -3, -6)), 0xd2, 0x545c,
    0x72e040a22a01a697958d3c862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1990 : MoveTable := (.leaf (⟨10, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13),
    (14, 3, -18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1991 : MoveTable := (.node moves5Part1989 moves5Part1990)
/-- Generated certificate helper. -/
noncomputable def moves5Part1992 : MoveTable := (.node moves5Part1988 moves5Part1991)
/-- Generated certificate helper. -/
noncomputable def moves5Part1993 : MoveTable := (.node moves5Part1985 moves5Part1992)
/-- Generated certificate helper. -/
noncomputable def moves5Part1994 : MoveTable := (.leaf (⟨3, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1995 : MoveTable := (.leaf (⟨2, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3),
    (-18, 3, 14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1996 : MoveTable := (.node moves5Part1994 moves5Part1995)
/-- Generated certificate helper. -/
noncomputable def moves5Part1997 : MoveTable := (.leaf (⟨0, 8, (7, 0,
    0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1998 : MoveTable := (.leaf (⟨5, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x9c0521a0c54a96e035817c487, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part1999 : MoveTable := (.node moves5Part1997 moves5Part1998)
/-- Generated certificate helper. -/
noncomputable def moves5Part2000 : MoveTable := (.node moves5Part1996 moves5Part1999)
/-- Generated certificate helper. -/
noncomputable def moves5Part2001 : MoveTable := (.leaf (⟨8, 9, (16, 0, 0), ((13, 6, 18),
    (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0x50025946664256f7348760c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2002 : MoveTable := (.leaf (⟨7, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2003 : MoveTable := (.node moves5Part2001 moves5Part2002)
/-- Generated certificate helper. -/
noncomputable def moves5Part2004 : MoveTable := (.leaf (⟨9, 13, (16, 0, 0), ((13, -18, 6), (18,
    14,
    3), (-6, 3, 22)), 0x4e, 0xc15a, 0x11d2460dee5490b29a0d98031, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2005 : MoveTable := (.leaf (⟨7, 15, (7, 0, 0),
    ((-13, 6, 18), (6, 22, -3), (18, -3, 14)), 0x4e, 0x429d, 0x2002b3b1ae8290978c5331632, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2006 : MoveTable := (.node moves5Part2004 moves5Part2005)
/-- Generated certificate helper. -/
noncomputable def moves5Part2007 : MoveTable := (.node moves5Part2003 moves5Part2006)
/-- Generated certificate helper. -/
noncomputable def moves5Part2008 : MoveTable := (.node moves5Part2000 moves5Part2007)
/-- Generated certificate helper. -/
noncomputable def moves5Part2009 : MoveTable := (.node moves5Part1993 moves5Part2008)
/-- Generated certificate helper. -/
noncomputable def moves5Part2010 : MoveTable := (.leaf (⟨4, 22, (15, 0, 0), ((-3, -14, -18), (22,
    3, -6), (-6, 18,
    -13)), 0xe1, 0x2a644, 0x4266502a2c10d72339ed81027, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2011 : MoveTable := (.leaf (⟨3, 1, (8, 0, 0), ((3, 22,
    -6), (-14, -3, -18), (18, -6, -13)), 0xe1, 0x232a8, 0x2c94e808037b62b99d2823026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2012 : MoveTable := (.node moves5Part2010 moves5Part2011)
/-- Generated certificate helper. -/
noncomputable def moves5Part2013 : MoveTable := (.leaf (⟨11, 6, (8, 0, 0), ((3, 6, 22), (14, -18,
    3), (-18, -13, 6)), 0x63, 0x20a99,
    0x8b44929267721925bc0181943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2014 : MoveTable := (.leaf (⟨8, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6,
    13, 18)), 0x9c, 0x22343, 0x7a86b71a08491a564ce00c452, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2015 : MoveTable := (.node moves5Part2013 moves5Part2014)
/-- Generated certificate helper. -/
noncomputable def moves5Part2016 : MoveTable := (.node moves5Part2012 moves5Part2015)
/-- Generated certificate helper. -/
noncomputable def moves5Part2017 : MoveTable := (.leaf (⟨6, 0, (8,
    0, 0), ((3, -18, 14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea,
    0x4112c5cc2d1386a896463820f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2018 : MoveTable := (.leaf (⟨4, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14,
    18, -3)), 0x6c, 0x21685, 0x419901c4e19b94f02cb2111a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2019 : MoveTable := (.node moves5Part2017 moves5Part2018)
/-- Generated certificate helper. -/
noncomputable def moves5Part2020 : MoveTable := (.leaf (⟨10, 6, (15, 0, 0),
    ((-3, 22, -6), (-14, 3, 18), (18, 6, 13)), 0xb4, 0x2074a, 0x6a62221cb3449cc099e35a810, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2021 : MoveTable := (.leaf (⟨4, 7, (15, 0, 0), ((-3, 14, 18), (-22, 3,
    -6), (-6, -18, 13)), 0xe1, 0x22ac8,
    0x1bd6a839066a4a409c4c94e20, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2022 : MoveTable := (.node moves5Part2020 moves5Part2021)
/-- Generated certificate helper. -/
noncomputable def moves5Part2023 : MoveTable := (.node moves5Part2019 moves5Part2022)
/-- Generated certificate helper. -/
noncomputable def moves5Part2024 : MoveTable := (.node moves5Part2016 moves5Part2023)
/-- Generated certificate helper. -/
noncomputable def moves5Part2025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2027 : MoveTable := (.node moves5Part2025 moves5Part2026)
/-- Generated certificate helper. -/
noncomputable def moves5Part2028 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2030 : MoveTable := (.node moves5Part2028 moves5Part2029)
/-- Generated certificate helper. -/
noncomputable def moves5Part2031 : MoveTable := (.node moves5Part2027 moves5Part2030)
/-- Generated certificate helper. -/
noncomputable def moves5Part2032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2033 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2034 : MoveTable := (.node moves5Part2032 moves5Part2033)
/-- Generated certificate helper. -/
noncomputable def moves5Part2035 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2037 : MoveTable := (.node moves5Part2035 moves5Part2036)
/-- Generated certificate helper. -/
noncomputable def moves5Part2038 : MoveTable := (.node moves5Part2034 moves5Part2037)
/-- Generated certificate helper. -/
noncomputable def moves5Part2039 : MoveTable := (.node moves5Part2031 moves5Part2038)
/-- Generated certificate helper. -/
noncomputable def moves5Part2040 : MoveTable := (.node moves5Part2024 moves5Part2039)
/-- Generated certificate helper. -/
noncomputable def moves5Part2041 : MoveTable := (.node moves5Part2009 moves5Part2040)
/-- Generated certificate helper. -/
noncomputable def moves5Part2042 : MoveTable := (.node moves5Part1978 moves5Part2041)
/-- Generated certificate helper. -/
noncomputable def moves5Part2043 : MoveTable := (.node moves5Part1915 moves5Part2042)
/-- Generated certificate helper. -/
noncomputable def moves5Part2044 : MoveTable := (.node moves5Part1788 moves5Part2043)
/-- Generated certificate helper. -/
noncomputable def moves5Part2045 : MoveTable := (.node moves5Part1533 moves5Part2044)
/-- Generated certificate helper. -/
noncomputable def moves5Part2046 : MoveTable := (.node moves5Part1022 moves5Part2045)
/-- Generated certificate helper. -/
noncomputable def moves5Part2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (2, 2, -1)), 0,
    0x1942c, 0x795030442b53a0994d84688c7, 0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2048 : MoveTable := (.leaf (⟨8, 3, (1, 0,
    0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0x534011113092d0f638b31c4c7,
    0xadca492a8f1a66b885ac81c06122ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2049 : MoveTable := (.node moves5Part2047 moves5Part2048)
/-- Generated certificate helper. -/
noncomputable def moves5Part2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959,
    0x22c4c41a4754da9004ae1be11, 0xb06f16cd6780128649c2312b478d45⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2052 : MoveTable := (.node moves5Part2050 moves5Part2051)
/-- Generated certificate helper. -/
noncomputable def moves5Part2053 : MoveTable := (.node moves5Part2049 moves5Part2052)
/-- Generated certificate helper. -/
noncomputable def moves5Part2054 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2056 : MoveTable := (.node moves5Part2054 moves5Part2055)
/-- Generated certificate helper. -/
noncomputable def moves5Part2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2059 : MoveTable := (.node moves5Part2057 moves5Part2058)
/-- Generated certificate helper. -/
noncomputable def moves5Part2060 : MoveTable := (.node moves5Part2056 moves5Part2059)
/-- Generated certificate helper. -/
noncomputable def moves5Part2061 : MoveTable := (.node moves5Part2053 moves5Part2060)
/-- Generated certificate helper. -/
noncomputable def moves5Part2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2064 : MoveTable := (.node moves5Part2062 moves5Part2063)
/-- Generated certificate helper. -/
noncomputable def moves5Part2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2066 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2067 : MoveTable := (.node moves5Part2065 moves5Part2066)
/-- Generated certificate helper. -/
noncomputable def moves5Part2068 : MoveTable := (.node moves5Part2064 moves5Part2067)
/-- Generated certificate helper. -/
noncomputable def moves5Part2069 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2071 : MoveTable := (.node moves5Part2069 moves5Part2070)
/-- Generated certificate helper. -/
noncomputable def moves5Part2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2074 : MoveTable := (.node moves5Part2072 moves5Part2073)
/-- Generated certificate helper. -/
noncomputable def moves5Part2075 : MoveTable := (.node moves5Part2071 moves5Part2074)
/-- Generated certificate helper. -/
noncomputable def moves5Part2076 : MoveTable := (.node moves5Part2068 moves5Part2075)
/-- Generated certificate helper. -/
noncomputable def moves5Part2077 : MoveTable := (.node moves5Part2061 moves5Part2076)
/-- Generated certificate helper. -/
noncomputable def moves5Part2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2080 : MoveTable := (.node moves5Part2078 moves5Part2079)
/-- Generated certificate helper. -/
noncomputable def moves5Part2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2083 : MoveTable := (.node moves5Part2081 moves5Part2082)
/-- Generated certificate helper. -/
noncomputable def moves5Part2084 : MoveTable := (.node moves5Part2080 moves5Part2083)
/-- Generated certificate helper. -/
noncomputable def moves5Part2085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2086 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2087 : MoveTable := (.node moves5Part2085 moves5Part2086)
/-- Generated certificate helper. -/
noncomputable def moves5Part2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2090 : MoveTable := (.node moves5Part2088 moves5Part2089)
/-- Generated certificate helper. -/
noncomputable def moves5Part2091 : MoveTable := (.node moves5Part2087 moves5Part2090)
/-- Generated certificate helper. -/
noncomputable def moves5Part2092 : MoveTable := (.node moves5Part2084 moves5Part2091)
/-- Generated certificate helper. -/
noncomputable def moves5Part2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2095 : MoveTable := (.node moves5Part2093 moves5Part2094)
/-- Generated certificate helper. -/
noncomputable def moves5Part2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2098 : MoveTable := (.node moves5Part2096 moves5Part2097)
/-- Generated certificate helper. -/
noncomputable def moves5Part2099 : MoveTable := (.node moves5Part2095 moves5Part2098)
/-- Generated certificate helper. -/
noncomputable def moves5Part2100 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2101 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2102 : MoveTable := (.node moves5Part2100 moves5Part2101)
/-- Generated certificate helper. -/
noncomputable def moves5Part2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2105 : MoveTable := (.node moves5Part2103 moves5Part2104)
/-- Generated certificate helper. -/
noncomputable def moves5Part2106 : MoveTable := (.node moves5Part2102 moves5Part2105)
/-- Generated certificate helper. -/
noncomputable def moves5Part2107 : MoveTable := (.node moves5Part2099 moves5Part2106)
/-- Generated certificate helper. -/
noncomputable def moves5Part2108 : MoveTable := (.node moves5Part2092 moves5Part2107)
/-- Generated certificate helper. -/
noncomputable def moves5Part2109 : MoveTable := (.node moves5Part2077 moves5Part2108)
/-- Generated certificate helper. -/
noncomputable def moves5Part2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0),
    ((-3, -4, 0), (4, -3, 0), (0, 0, 5)), 0x1e, 0, 0x49ca0098887c0439b14b749b1,
    0xb088d3a60a0cdc3456e53322f92c14⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0x289471a08169a405be2c74133, 0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2112 : MoveTable := (.node moves5Part2110 moves5Part2111)
/-- Generated certificate helper. -/
noncomputable def moves5Part2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0, 0x24a230d643c42e82a6d7c988,
    0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2115 : MoveTable := (.node moves5Part2113 moves5Part2114)
/-- Generated certificate helper. -/
noncomputable def moves5Part2116 : MoveTable := (.node moves5Part2112 moves5Part2115)
/-- Generated certificate helper. -/
noncomputable def moves5Part2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0,
    0x180e452d0973d8d894d098452, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, -4, -3)), 0x72, 0, 0x5216919c04635cf14a6134225,
    0x1942701844946d57b9ac4428954eeb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2119 : MoveTable := (.node moves5Part2117 moves5Part2118)
/-- Generated certificate helper. -/
noncomputable def moves5Part2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2122 : MoveTable := (.node moves5Part2120 moves5Part2121)
/-- Generated certificate helper. -/
noncomputable def moves5Part2123 : MoveTable := (.node moves5Part2119 moves5Part2122)
/-- Generated certificate helper. -/
noncomputable def moves5Part2124 : MoveTable := (.node moves5Part2116 moves5Part2123)
/-- Generated certificate helper. -/
noncomputable def moves5Part2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2127 : MoveTable := (.node moves5Part2125 moves5Part2126)
/-- Generated certificate helper. -/
noncomputable def moves5Part2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2129 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2130 : MoveTable := (.node moves5Part2128 moves5Part2129)
/-- Generated certificate helper. -/
noncomputable def moves5Part2131 : MoveTable := (.node moves5Part2127 moves5Part2130)
/-- Generated certificate helper. -/
noncomputable def moves5Part2132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2134 : MoveTable := (.node moves5Part2132 moves5Part2133)
/-- Generated certificate helper. -/
noncomputable def moves5Part2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2137 : MoveTable := (.node moves5Part2135 moves5Part2136)
/-- Generated certificate helper. -/
noncomputable def moves5Part2138 : MoveTable := (.node moves5Part2134 moves5Part2137)
/-- Generated certificate helper. -/
noncomputable def moves5Part2139 : MoveTable := (.node moves5Part2131 moves5Part2138)
/-- Generated certificate helper. -/
noncomputable def moves5Part2140 : MoveTable := (.node moves5Part2124 moves5Part2139)
/-- Generated certificate helper. -/
noncomputable def moves5Part2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2143 : MoveTable := (.node moves5Part2141 moves5Part2142)
/-- Generated certificate helper. -/
noncomputable def moves5Part2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2146 : MoveTable := (.node moves5Part2144 moves5Part2145)
/-- Generated certificate helper. -/
noncomputable def moves5Part2147 : MoveTable := (.node moves5Part2143 moves5Part2146)
/-- Generated certificate helper. -/
noncomputable def moves5Part2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2149 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2150 : MoveTable := (.node moves5Part2148 moves5Part2149)
/-- Generated certificate helper. -/
noncomputable def moves5Part2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2153 : MoveTable := (.node moves5Part2151 moves5Part2152)
/-- Generated certificate helper. -/
noncomputable def moves5Part2154 : MoveTable := (.node moves5Part2150 moves5Part2153)
/-- Generated certificate helper. -/
noncomputable def moves5Part2155 : MoveTable := (.node moves5Part2147 moves5Part2154)
/-- Generated certificate helper. -/
noncomputable def moves5Part2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2158 : MoveTable := (.node moves5Part2156 moves5Part2157)
/-- Generated certificate helper. -/
noncomputable def moves5Part2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2161 : MoveTable := (.node moves5Part2159 moves5Part2160)
/-- Generated certificate helper. -/
noncomputable def moves5Part2162 : MoveTable := (.node moves5Part2158 moves5Part2161)
/-- Generated certificate helper. -/
noncomputable def moves5Part2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2164 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2165 : MoveTable := (.node moves5Part2163 moves5Part2164)
/-- Generated certificate helper. -/
noncomputable def moves5Part2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2168 : MoveTable := (.node moves5Part2166 moves5Part2167)
/-- Generated certificate helper. -/
noncomputable def moves5Part2169 : MoveTable := (.node moves5Part2165 moves5Part2168)
/-- Generated certificate helper. -/
noncomputable def moves5Part2170 : MoveTable := (.node moves5Part2162 moves5Part2169)
/-- Generated certificate helper. -/
noncomputable def moves5Part2171 : MoveTable := (.node moves5Part2155 moves5Part2170)
/-- Generated certificate helper. -/
noncomputable def moves5Part2172 : MoveTable := (.node moves5Part2140 moves5Part2171)
/-- Generated certificate helper. -/
noncomputable def moves5Part2173 : MoveTable := (.node moves5Part2109 moves5Part2172)
/-- Generated certificate helper. -/
noncomputable def moves5Part2174 : MoveTable := (.leaf (⟨6, 5, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (18, -1, 6)), 0x8d, 0x21a13, 0,
    0xaa229a5c82805a362acf2c80772cd3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2175 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17),
    (-18, 1, 6)), 0x27, 0xca83, 0, 0x34dcb01cb2b3d8a68e0120a978a6a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2176 : MoveTable := (.node moves5Part2174 moves5Part2175)
/-- Generated certificate helper. -/
noncomputable def moves5Part2177 : MoveTable := (.leaf (⟨7, 1, (18,
    0, 0), ((-1, 6, 18), (18, 6, -1), (-6, 17, -6)), 0xd8, 0x1c350, 0,
    0x48e16285e46aeae009949a0ca3c6f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2178 : MoveTable := (.leaf (⟨8, 5, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (18,
    6, 1)), 0xe4, 0x210ea, 0, 0xa4495122e96c061b31ea700c59c967⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2179 : MoveTable := (.node moves5Part2177 moves5Part2178)
/-- Generated certificate helper. -/
noncomputable def moves5Part2180 : MoveTable := (.node moves5Part2176 moves5Part2179)
/-- Generated certificate helper. -/
noncomputable def moves5Part2181 : MoveTable := (.leaf (⟨7, 1,
    (18, 0, 0), ((-1, -6, 18), (18, -6, -1), (-6, -17, -6)), 0x8d, 0x23151, 0,
    0x44d4689e571028c5b5d51a6d00948f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2182 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, 6, 18), (-6, -17,
    6), (18,
    -6, 1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2183 : MoveTable := (.node moves5Part2181 moves5Part2182)
/-- Generated certificate helper. -/
noncomputable def moves5Part2184 : MoveTable := (.leaf (⟨6, 5, (1, 0,
    0), ((1, 18, -6), (6, -6, -17), (18, 1, 6)), 0xd8, 0xc615, 0,
    0x914e05ba66531f60c06d45531bd044⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2185 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1, -18, -6), (-6, 6,
    -17),
    (-18, -1, 6)), 0x72, 0x21685, 0, 0x112f44c5151b4307d94c9996e38245⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2186 : MoveTable := (.node moves5Part2184 moves5Part2185)
/-- Generated certificate helper. -/
noncomputable def moves5Part2187 : MoveTable := (.node moves5Part2183 moves5Part2186)
/-- Generated certificate helper. -/
noncomputable def moves5Part2188 : MoveTable := (.node moves5Part2180 moves5Part2187)
/-- Generated certificate helper. -/
noncomputable def moves5Part2189 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((-17, 6, 6), (6, -1,
    18), (-6, -18, 1)), 0x4e, 0xbb10, 0,
    0xbaad5a1a045a120931cf99e2d11423⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2190 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, 6, -6), (-6,
    -18, -1),
    (6, -1, -18)), 0x27, 0x108e9, 0, 0x9c6f01a432520eb6d58f2d8d42004e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2191 : MoveTable := (.node moves5Part2189 moves5Part2190)
/-- Generated certificate helper. -/
noncomputable def moves5Part2192 : MoveTable := (.leaf (⟨0, 9,
    (10, 0, 0), ((-17, -6, 6), (6, 1, 18), (-6, 18, 1)), 0xe4, 0x19115, 0,
    0x3cdb128861649ee42c0955eb635090⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2193 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (6, 1, -18)), 0x72, 0x22ec, 0, 0xb1686011c2ab5ec429678ce1748e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2194 : MoveTable := (.node moves5Part2192 moves5Part2193)
/-- Generated certificate helper. -/
noncomputable def moves5Part2195 : MoveTable := (.node moves5Part2191 moves5Part2194)
/-- Generated certificate helper. -/
noncomputable def moves5Part2196 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, 10, 6), (10,
    -6, -15), (-6, 15, -10)), 0xe1, 0x1888d, 0,
    0x51889a8da0149613c2377b2c82d1d3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2197 : MoveTable := (.leaf (⟨7, 19, (5, 0, 0), ((-15, -6, 10), (-10,
    15, -6),
    (6, 10, 15)), 0x36, 0x18561, 0, 0xa91aa018695883289ef02d9cf9b288⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2198 : MoveTable := (.node moves5Part2196 moves5Part2197)
/-- Generated certificate helper. -/
noncomputable def moves5Part2199 : MoveTable := (.leaf (⟨9, 18,
    (5, 0, 0), ((-15, 6, -10), (6, -10, -15), (10, 15, -6)), 0x39, 0xa12b, 0,
    0x59c4343c168942a9d0954c1b773246⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2200 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, 10, 6), (-6,
    -15, 10),
    (-10, -6, -15)), 0x2d, 0x11ac4, 0, 0x2301141cab126c69ca8383ee1555cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2201 : MoveTable := (.node moves5Part2199 moves5Part2200)
/-- Generated certificate helper. -/
noncomputable def moves5Part2202 : MoveTable := (.node moves5Part2198 moves5Part2201)
/-- Generated certificate helper. -/
noncomputable def moves5Part2203 : MoveTable := (.node moves5Part2195 moves5Part2202)
/-- Generated certificate helper. -/
noncomputable def moves5Part2204 : MoveTable := (.node moves5Part2188 moves5Part2203)
/-- Generated certificate helper. -/
noncomputable def moves5Part2205 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15, -10)), 0x1e,
    0x3a8c, 0, 0x63d16a166e81ef19082b329241d40d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2206 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, -6, -10), (6,
    10, -15), (10, -15, -6)), 0x93, 0x11728, 0, 0x826ed638d2a4ea42c5413ac627a2c0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2207 : MoveTable := (.node moves5Part2205 moves5Part2206)
/-- Generated certificate helper. -/
noncomputable def moves5Part2208 : MoveTable := (.leaf (⟨7, 19, (5, 0, 0), ((-15, 6, 10), (-10,
    -15, -6), (6, -10, 15)), 0x63, 0x3362, 0,
    0xb15ee64d143c61712e412554d30123⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2209 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10),
    (-10, 6, -15)), 0xd2, 0xa8c5, 0, 0x7c037aa9ae94c74488d6612203a165⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2210 : MoveTable := (.node moves5Part2208 moves5Part2209)
/-- Generated certificate helper. -/
noncomputable def moves5Part2211 : MoveTable := (.node moves5Part2207 moves5Part2210)
/-- Generated certificate helper. -/
noncomputable def moves5Part2212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2214 : MoveTable := (.node moves5Part2212 moves5Part2213)
/-- Generated certificate helper. -/
noncomputable def moves5Part2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2217 : MoveTable := (.node moves5Part2215 moves5Part2216)
/-- Generated certificate helper. -/
noncomputable def moves5Part2218 : MoveTable := (.node moves5Part2214 moves5Part2217)
/-- Generated certificate helper. -/
noncomputable def moves5Part2219 : MoveTable := (.node moves5Part2211 moves5Part2218)
/-- Generated certificate helper. -/
noncomputable def moves5Part2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2222 : MoveTable := (.node moves5Part2220 moves5Part2221)
/-- Generated certificate helper. -/
noncomputable def moves5Part2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2224 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2225 : MoveTable := (.node moves5Part2223 moves5Part2224)
/-- Generated certificate helper. -/
noncomputable def moves5Part2226 : MoveTable := (.node moves5Part2222 moves5Part2225)
/-- Generated certificate helper. -/
noncomputable def moves5Part2227 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2228 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2229 : MoveTable := (.node moves5Part2227 moves5Part2228)
/-- Generated certificate helper. -/
noncomputable def moves5Part2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2232 : MoveTable := (.node moves5Part2230 moves5Part2231)
/-- Generated certificate helper. -/
noncomputable def moves5Part2233 : MoveTable := (.node moves5Part2229 moves5Part2232)
/-- Generated certificate helper. -/
noncomputable def moves5Part2234 : MoveTable := (.node moves5Part2226 moves5Part2233)
/-- Generated certificate helper. -/
noncomputable def moves5Part2235 : MoveTable := (.node moves5Part2219 moves5Part2234)
/-- Generated certificate helper. -/
noncomputable def moves5Part2236 : MoveTable := (.node moves5Part2204 moves5Part2235)
/-- Generated certificate helper. -/
noncomputable def moves5Part2237 : MoveTable := (.leaf (⟨3, 5, (15, 0, 0),
    ((-3, 22, 6), (-18, -6, 13), (-14, 3, -18)), 0x78, 0xc4e8, 0x88c273220c9a9cf2880d5a644, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2238 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2239 : MoveTable := (.node moves5Part2237 moves5Part2238)
/-- Generated certificate helper. -/
noncomputable def moves5Part2240 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6,
    3), (-6, 13, -18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2241 : MoveTable := (.leaf (⟨3, 16, (8, 0,
    0), ((3, -6, 22), (14, 18, 3), (18, -13, -6)), 0x63, 0x545c, 0x230a668e289ba49589e708150,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2242 : MoveTable := (.node moves5Part2240 moves5Part2241)
/-- Generated certificate helper. -/
noncomputable def moves5Part2243 : MoveTable := (.node moves5Part2239 moves5Part2242)
/-- Generated certificate helper. -/
noncomputable def moves5Part2244 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)),
    0x9c, 0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2245 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (-6, -13, 18)), 0x36, 0xd423, 0x49df252c502a09164c26681c3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2246 : MoveTable := (.node moves5Part2244 moves5Part2245)
/-- Generated certificate helper. -/
noncomputable def moves5Part2247 : MoveTable := (.leaf (⟨10,
    0, (15, 0, 0), ((-3, -14, 18), (22, 3, 6), (6, -18, -13)), 0xe1, 0xc615,
    0x9ada12218910dca91e302bcc0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2248 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (-14,
    -3, 18)), 0x78, 0x15119, 0x3004d9bd278496c2b90a88464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2249 : MoveTable := (.node moves5Part2247 moves5Part2248)
/-- Generated certificate helper. -/
noncomputable def moves5Part2250 : MoveTable := (.node moves5Part2246 moves5Part2249)
/-- Generated certificate helper. -/
noncomputable def moves5Part2251 : MoveTable := (.node moves5Part2243 moves5Part2250)
/-- Generated certificate helper. -/
noncomputable def moves5Part2252 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72, 0x2046b,
    0x61dcd0116182149119f11ca65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2253 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, -6, 18), (6, 22,
    3), (18,
    -3, -14)), 0xe4, 0x2340d, 0x6bdc041cc34cd4b2320510632, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2254 : MoveTable := (.node moves5Part2252 moves5Part2253)
/-- Generated certificate helper. -/
noncomputable def moves5Part2255 : MoveTable := (.leaf (⟨4, 10, (16, 0,
    0), ((13, 6, -18), (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2256 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (-18, 14, -3)), 0xd8, 0x28711,
    0x8c8d3028a142d2f231c26c0e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2257 : MoveTable := (.node moves5Part2255 moves5Part2256)
/-- Generated certificate helper. -/
noncomputable def moves5Part2258 : MoveTable := (.node moves5Part2254 moves5Part2257)
/-- Generated certificate helper. -/
noncomputable def moves5Part2259 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, 6, 18),
    (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x418e36b9e052d338c8418148c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2260 : MoveTable := (.leaf (⟨10, 15,
    (7, 0, 0), ((-13, -18, 6), (6, 3, 22), (18, -14, -3)), 0x27, 0x466a,
    0x2c81638ed52608994727c446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2261 : MoveTable := (.node moves5Part2259 moves5Part2260)
/-- Generated certificate helper. -/
noncomputable def moves5Part2262 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, 18, -6), (6, -3,
    -22), (-18, -14, -3)), 0x8d, 0x5313, 0x154189a534bd0b38db07088c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2263 : MoveTable := (.leaf (⟨4, 10, (16, 0,
    0), ((13, -6, -18), (6, 22, -3), (-18, 3, -14)), 0xe4, 0x1d284, 0x118e90c2516214b9948f00dcd,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2264 : MoveTable := (.node moves5Part2262 moves5Part2263)
/-- Generated certificate helper. -/
noncomputable def moves5Part2265 : MoveTable := (.node moves5Part2261 moves5Part2264)
/-- Generated certificate helper. -/
noncomputable def moves5Part2266 : MoveTable := (.node moves5Part2258 moves5Part2265)
/-- Generated certificate helper. -/
noncomputable def moves5Part2267 : MoveTable := (.node moves5Part2251 moves5Part2266)
/-- Generated certificate helper. -/
noncomputable def moves5Part2268 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, -14, -18), (-6,
    18,
    -13), (-22, -3, 6)), 0x87, 0x2b214, 0x4ae461a26d09d50131cf880a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2269 : MoveTable := (.leaf (⟨3, 5, (15, 0,
    0), ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0x3410c8846773e6a91169034a2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2270 : MoveTable := (.node moves5Part2268 moves5Part2269)
/-- Generated certificate helper. -/
noncomputable def moves5Part2271 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, 6, 22), (14, -18,
    3), (18, 13, -6)), 0x36,
    0x2885a, 0x6c468215869266e5402079d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2272 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, -18, 14), (-22,
    6,
    3), (-6, -13, -18)), 0x9c, 0x22343, 0x7a86b71a08491a564ce00c452, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2273 : MoveTable := (.node moves5Part2271 moves5Part2272)
/-- Generated certificate helper. -/
noncomputable def moves5Part2274 : MoveTable := (.node moves5Part2270 moves5Part2273)
/-- Generated certificate helper. -/
noncomputable def moves5Part2275 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, -18, 14), (22, 6,
    3), (-6, 13, 18)), 0x63, 0x29622,
    0x509704bcf2244a870da009993, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2276 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18,
    13, -6)), 0xc9, 0x202d5, 0x489b13cc859310e1a8d0081eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2277 : MoveTable := (.node moves5Part2275 moves5Part2276)
/-- Generated certificate helper. -/
noncomputable def moves5Part2278 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0),
    ((3, -22, 6), (18, 6, 13), (-14, 3, 18)), 0x87, 0x2a318, 0x9a5e73080d5b21219221428ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2279 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, 14, 18), (22,
    -3, 6), (6, 18, -13)), 0x1e, 0x21a13,
    0x231099b56172843300af8c247, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2280 : MoveTable := (.node moves5Part2278 moves5Part2279)
/-- Generated certificate helper. -/
noncomputable def moves5Part2281 : MoveTable := (.node moves5Part2277 moves5Part2280)
/-- Generated certificate helper. -/
noncomputable def moves5Part2282 : MoveTable := (.node moves5Part2274 moves5Part2281)
/-- Generated certificate helper. -/
noncomputable def moves5Part2283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2284 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2285 : MoveTable := (.node moves5Part2283 moves5Part2284)
/-- Generated certificate helper. -/
noncomputable def moves5Part2286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2288 : MoveTable := (.node moves5Part2286 moves5Part2287)
/-- Generated certificate helper. -/
noncomputable def moves5Part2289 : MoveTable := (.node moves5Part2285 moves5Part2288)
/-- Generated certificate helper. -/
noncomputable def moves5Part2290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2291 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2292 : MoveTable := (.node moves5Part2290 moves5Part2291)
/-- Generated certificate helper. -/
noncomputable def moves5Part2293 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2295 : MoveTable := (.node moves5Part2293 moves5Part2294)
/-- Generated certificate helper. -/
noncomputable def moves5Part2296 : MoveTable := (.node moves5Part2292 moves5Part2295)
/-- Generated certificate helper. -/
noncomputable def moves5Part2297 : MoveTable := (.node moves5Part2289 moves5Part2296)
/-- Generated certificate helper. -/
noncomputable def moves5Part2298 : MoveTable := (.node moves5Part2282 moves5Part2297)
/-- Generated certificate helper. -/
noncomputable def moves5Part2299 : MoveTable := (.node moves5Part2267 moves5Part2298)
/-- Generated certificate helper. -/
noncomputable def moves5Part2300 : MoveTable := (.node moves5Part2236 moves5Part2299)
/-- Generated certificate helper. -/
noncomputable def moves5Part2301 : MoveTable := (.node moves5Part2173 moves5Part2300)
/-- Generated certificate helper. -/
noncomputable def moves5Part2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0, 0x1942c,
    0x795030442b53a0994d84688c7, 0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2303 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1,
    -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0x534011113092d0f638b31c4c7,
    0xadca492a8f1a66b885ac81c06122ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2304 : MoveTable := (.node moves5Part2302 moves5Part2303)
/-- Generated certificate helper. -/
noncomputable def moves5Part2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2307 : MoveTable := (.node moves5Part2305 moves5Part2306)
/-- Generated certificate helper. -/
noncomputable def moves5Part2308 : MoveTable := (.node moves5Part2304 moves5Part2307)
/-- Generated certificate helper. -/
noncomputable def moves5Part2309 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2311 : MoveTable := (.node moves5Part2309 moves5Part2310)
/-- Generated certificate helper. -/
noncomputable def moves5Part2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2314 : MoveTable := (.node moves5Part2312 moves5Part2313)
/-- Generated certificate helper. -/
noncomputable def moves5Part2315 : MoveTable := (.node moves5Part2311 moves5Part2314)
/-- Generated certificate helper. -/
noncomputable def moves5Part2316 : MoveTable := (.node moves5Part2308 moves5Part2315)
/-- Generated certificate helper. -/
noncomputable def moves5Part2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2319 : MoveTable := (.node moves5Part2317 moves5Part2318)
/-- Generated certificate helper. -/
noncomputable def moves5Part2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2321 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2322 : MoveTable := (.node moves5Part2320 moves5Part2321)
/-- Generated certificate helper. -/
noncomputable def moves5Part2323 : MoveTable := (.node moves5Part2319 moves5Part2322)
/-- Generated certificate helper. -/
noncomputable def moves5Part2324 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2326 : MoveTable := (.node moves5Part2324 moves5Part2325)
/-- Generated certificate helper. -/
noncomputable def moves5Part2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2329 : MoveTable := (.node moves5Part2327 moves5Part2328)
/-- Generated certificate helper. -/
noncomputable def moves5Part2330 : MoveTable := (.node moves5Part2326 moves5Part2329)
/-- Generated certificate helper. -/
noncomputable def moves5Part2331 : MoveTable := (.node moves5Part2323 moves5Part2330)
/-- Generated certificate helper. -/
noncomputable def moves5Part2332 : MoveTable := (.node moves5Part2316 moves5Part2331)
/-- Generated certificate helper. -/
noncomputable def moves5Part2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2335 : MoveTable := (.node moves5Part2333 moves5Part2334)
/-- Generated certificate helper. -/
noncomputable def moves5Part2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2337 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2338 : MoveTable := (.node moves5Part2336 moves5Part2337)
/-- Generated certificate helper. -/
noncomputable def moves5Part2339 : MoveTable := (.node moves5Part2335 moves5Part2338)
/-- Generated certificate helper. -/
noncomputable def moves5Part2340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2341 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2342 : MoveTable := (.node moves5Part2340 moves5Part2341)
/-- Generated certificate helper. -/
noncomputable def moves5Part2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2345 : MoveTable := (.node moves5Part2343 moves5Part2344)
/-- Generated certificate helper. -/
noncomputable def moves5Part2346 : MoveTable := (.node moves5Part2342 moves5Part2345)
/-- Generated certificate helper. -/
noncomputable def moves5Part2347 : MoveTable := (.node moves5Part2339 moves5Part2346)
/-- Generated certificate helper. -/
noncomputable def moves5Part2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2350 : MoveTable := (.node moves5Part2348 moves5Part2349)
/-- Generated certificate helper. -/
noncomputable def moves5Part2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2353 : MoveTable := (.node moves5Part2351 moves5Part2352)
/-- Generated certificate helper. -/
noncomputable def moves5Part2354 : MoveTable := (.node moves5Part2350 moves5Part2353)
/-- Generated certificate helper. -/
noncomputable def moves5Part2355 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2356 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2357 : MoveTable := (.node moves5Part2355 moves5Part2356)
/-- Generated certificate helper. -/
noncomputable def moves5Part2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2360 : MoveTable := (.node moves5Part2358 moves5Part2359)
/-- Generated certificate helper. -/
noncomputable def moves5Part2361 : MoveTable := (.node moves5Part2357 moves5Part2360)
/-- Generated certificate helper. -/
noncomputable def moves5Part2362 : MoveTable := (.node moves5Part2354 moves5Part2361)
/-- Generated certificate helper. -/
noncomputable def moves5Part2363 : MoveTable := (.node moves5Part2347 moves5Part2362)
/-- Generated certificate helper. -/
noncomputable def moves5Part2364 : MoveTable := (.node moves5Part2332 moves5Part2363)
/-- Generated certificate helper. -/
noncomputable def moves5Part2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0,
    -3)), 0xc6, 0, 0x20d66124a089dc1541b393d0c, 0x7ac2894c04b9cacb1934729b010eb1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2367 : MoveTable := (.node moves5Part2365 moves5Part2366)
/-- Generated certificate helper. -/
noncomputable def moves5Part2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0, 0x22026281271c04f92e2c6cdca,
    0x8c8c0651eb45ea50ba6321ed0129a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4,
    -3, 0)), 0x87, 0, 0x280495988309dd17cd9042a4d, 0x689d554603b24d4b94ec0c9e059113⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2370 : MoveTable := (.node moves5Part2368 moves5Part2369)
/-- Generated certificate helper. -/
noncomputable def moves5Part2371 : MoveTable := (.node moves5Part2367 moves5Part2370)
/-- Generated certificate helper. -/
noncomputable def moves5Part2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0,
    0x180e452d0973d8d894d098452, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2374 : MoveTable := (.node moves5Part2372 moves5Part2373)
/-- Generated certificate helper. -/
noncomputable def moves5Part2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2377 : MoveTable := (.node moves5Part2375 moves5Part2376)
/-- Generated certificate helper. -/
noncomputable def moves5Part2378 : MoveTable := (.node moves5Part2374 moves5Part2377)
/-- Generated certificate helper. -/
noncomputable def moves5Part2379 : MoveTable := (.node moves5Part2371 moves5Part2378)
/-- Generated certificate helper. -/
noncomputable def moves5Part2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2382 : MoveTable := (.node moves5Part2380 moves5Part2381)
/-- Generated certificate helper. -/
noncomputable def moves5Part2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2384 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2385 : MoveTable := (.node moves5Part2383 moves5Part2384)
/-- Generated certificate helper. -/
noncomputable def moves5Part2386 : MoveTable := (.node moves5Part2382 moves5Part2385)
/-- Generated certificate helper. -/
noncomputable def moves5Part2387 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2389 : MoveTable := (.node moves5Part2387 moves5Part2388)
/-- Generated certificate helper. -/
noncomputable def moves5Part2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2392 : MoveTable := (.node moves5Part2390 moves5Part2391)
/-- Generated certificate helper. -/
noncomputable def moves5Part2393 : MoveTable := (.node moves5Part2389 moves5Part2392)
/-- Generated certificate helper. -/
noncomputable def moves5Part2394 : MoveTable := (.node moves5Part2386 moves5Part2393)
/-- Generated certificate helper. -/
noncomputable def moves5Part2395 : MoveTable := (.node moves5Part2379 moves5Part2394)
/-- Generated certificate helper. -/
noncomputable def moves5Part2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2398 : MoveTable := (.node moves5Part2396 moves5Part2397)
/-- Generated certificate helper. -/
noncomputable def moves5Part2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2401 : MoveTable := (.node moves5Part2399 moves5Part2400)
/-- Generated certificate helper. -/
noncomputable def moves5Part2402 : MoveTable := (.node moves5Part2398 moves5Part2401)
/-- Generated certificate helper. -/
noncomputable def moves5Part2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2404 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2405 : MoveTable := (.node moves5Part2403 moves5Part2404)
/-- Generated certificate helper. -/
noncomputable def moves5Part2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2408 : MoveTable := (.node moves5Part2406 moves5Part2407)
/-- Generated certificate helper. -/
noncomputable def moves5Part2409 : MoveTable := (.node moves5Part2405 moves5Part2408)
/-- Generated certificate helper. -/
noncomputable def moves5Part2410 : MoveTable := (.node moves5Part2402 moves5Part2409)
/-- Generated certificate helper. -/
noncomputable def moves5Part2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2413 : MoveTable := (.node moves5Part2411 moves5Part2412)
/-- Generated certificate helper. -/
noncomputable def moves5Part2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2416 : MoveTable := (.node moves5Part2414 moves5Part2415)
/-- Generated certificate helper. -/
noncomputable def moves5Part2417 : MoveTable := (.node moves5Part2413 moves5Part2416)
/-- Generated certificate helper. -/
noncomputable def moves5Part2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2419 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2420 : MoveTable := (.node moves5Part2418 moves5Part2419)
/-- Generated certificate helper. -/
noncomputable def moves5Part2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2423 : MoveTable := (.node moves5Part2421 moves5Part2422)
/-- Generated certificate helper. -/
noncomputable def moves5Part2424 : MoveTable := (.node moves5Part2420 moves5Part2423)
/-- Generated certificate helper. -/
noncomputable def moves5Part2425 : MoveTable := (.node moves5Part2417 moves5Part2424)
/-- Generated certificate helper. -/
noncomputable def moves5Part2426 : MoveTable := (.node moves5Part2410 moves5Part2425)
/-- Generated certificate helper. -/
noncomputable def moves5Part2427 : MoveTable := (.node moves5Part2395 moves5Part2426)
/-- Generated certificate helper. -/
noncomputable def moves5Part2428 : MoveTable := (.node moves5Part2364 moves5Part2427)
/-- Generated certificate helper. -/
noncomputable def moves5Part2429 : MoveTable := (.leaf (⟨10, 1, (1,
    0, 0), ((1, -18, -6), (-18, 1, -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x8aa48bcce6a098072ead0d8837a4b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2430 : MoveTable := (.leaf (⟨7, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17),
    (-18, 1, 6)), 0x27, 0xca83, 0, 0x34dcb01cb2b3d8a68e0120a978a6a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2431 : MoveTable := (.node moves5Part2429 moves5Part2430)
/-- Generated certificate helper. -/
noncomputable def moves5Part2432 : MoveTable := (.leaf (⟨4, 2, (18,
    0, 0), ((-1, 6, 18), (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0,
    0x40295089a76262f219d7828ab1ca76⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2433 : MoveTable := (.leaf (⟨9, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2434 : MoveTable := (.node moves5Part2432 moves5Part2433)
/-- Generated certificate helper. -/
noncomputable def moves5Part2435 : MoveTable := (.node moves5Part2431 moves5Part2434)
/-- Generated certificate helper. -/
noncomputable def moves5Part2436 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, 6, -18), (-18, 6,
    1), (-6, -17, -6)), 0xd8, 0x2b10a, 0,
    0x715903c481a584a6ad03abc06bce49⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2437 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 6, 18), (18, -6,
    1), (6,
    17, -6)), 0x8d, 0x56a1, 0, 0xaaa143864c591c82a671198167dda2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2438 : MoveTable := (.node moves5Part2436 moves5Part2437)
/-- Generated certificate helper. -/
noncomputable def moves5Part2439 : MoveTable := (.leaf (⟨9, 6, (1, 0,
    0), ((1, 18, -6), (18, 1, 6), (-6, 6, 17)), 0xb1, 0x429d, 0,
    0x89883532e2435d22ccef4d975a4020⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2440 : MoveTable := (.leaf (⟨9, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2441 : MoveTable := (.node moves5Part2439 moves5Part2440)
/-- Generated certificate helper. -/
noncomputable def moves5Part2442 : MoveTable := (.node moves5Part2438 moves5Part2441)
/-- Generated certificate helper. -/
noncomputable def moves5Part2443 : MoveTable := (.node moves5Part2435 moves5Part2442)
/-- Generated certificate helper. -/
noncomputable def moves5Part2444 : MoveTable := (.leaf (⟨5, 9, (10, 0, 0), ((-17, 6, 6), (6, 18,
    -1), (-6, 1, -18)), 0x72, 0x19942, 0,
    0x2b4670cc517b1d20212b3548a85e96⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2445 : MoveTable := (.leaf (⟨2, 8, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1),
    (-6, 1, 18)), 0x8d, 0x13a21, 0, 0x100c1932037b6ce4112aa1ee5ac66b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2446 : MoveTable := (.node moves5Part2444 moves5Part2445)
/-- Generated certificate helper. -/
noncomputable def moves5Part2447 : MoveTable := (.leaf (⟨10, 8,
    (9, 0, 0), ((17, 6, -6), (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0,
    0x895679d2b751128736cf6046080a46⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2448 : MoveTable := (.leaf (⟨6, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    -1, 18),
    (6, -18, 1)), 0x4e, 0x10665, 0, 0x1dc33945303a968635f52184575814⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2449 : MoveTable := (.node moves5Part2447 moves5Part2448)
/-- Generated certificate helper. -/
noncomputable def moves5Part2450 : MoveTable := (.node moves5Part2446 moves5Part2449)
/-- Generated certificate helper. -/
noncomputable def moves5Part2451 : MoveTable := (.leaf (⟨5, 16, (14, 0, 0), ((15, 10, 6), (-10, 6,
    15), (6, -15, 10)), 0x1e, 0x3855, 0,
    0x4846a911c72d50605ed063e2b14db4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2452 : MoveTable := (.leaf (⟨7, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0, 0xb01e8188eb504b1a92933498ebb609⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2453 : MoveTable := (.node moves5Part2451 moves5Part2452)
/-- Generated certificate helper. -/
noncomputable def moves5Part2454 : MoveTable := (.leaf (⟨3, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6c695726c03ceec28a437996142890⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2455 : MoveTable := (.leaf (⟨4, 17, (14, 0, 0), ((15, -10, -6), (6,
    15, -10),
    (10, 6, 15)), 0x2d, 0x11ac4, 0, 0x2301141cab126c69ca8383ee1555cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2456 : MoveTable := (.node moves5Part2454 moves5Part2455)
/-- Generated certificate helper. -/
noncomputable def moves5Part2457 : MoveTable := (.node moves5Part2453 moves5Part2456)
/-- Generated certificate helper. -/
noncomputable def moves5Part2458 : MoveTable := (.node moves5Part2450 moves5Part2457)
/-- Generated certificate helper. -/
noncomputable def moves5Part2459 : MoveTable := (.node moves5Part2443 moves5Part2458)
/-- Generated certificate helper. -/
noncomputable def moves5Part2460 : MoveTable := (.leaf (⟨10, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15, -10)), 0x1e,
    0x3a8c, 0, 0x63d16a166e81ef19082b329241d40d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2461 : MoveTable := (.leaf (⟨7, 16, (5, 0, 0), ((-15, -6, -10),
    (10, -15, -6), (-6, -10, 15)), 0x36, 0x1832a, 0, 0x9ae8f6b05185ec035505228e172643⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2462 : MoveTable := (.node moves5Part2460 moves5Part2461)
/-- Generated certificate helper. -/
noncomputable def moves5Part2463 : MoveTable := (.leaf (⟨8, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b, 0,
    0x2410a585e690ca2bb0f3b01c9a55b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2464 : MoveTable := (.leaf (⟨2, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10),
    (-10, 6, -15)), 0xd2, 0xa8c5, 0, 0x7c037aa9ae94c74488d6612203a165⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2465 : MoveTable := (.node moves5Part2463 moves5Part2464)
/-- Generated certificate helper. -/
noncomputable def moves5Part2466 : MoveTable := (.node moves5Part2462 moves5Part2465)
/-- Generated certificate helper. -/
noncomputable def moves5Part2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2469 : MoveTable := (.node moves5Part2467 moves5Part2468)
/-- Generated certificate helper. -/
noncomputable def moves5Part2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2472 : MoveTable := (.node moves5Part2470 moves5Part2471)
/-- Generated certificate helper. -/
noncomputable def moves5Part2473 : MoveTable := (.node moves5Part2469 moves5Part2472)
/-- Generated certificate helper. -/
noncomputable def moves5Part2474 : MoveTable := (.node moves5Part2466 moves5Part2473)
/-- Generated certificate helper. -/
noncomputable def moves5Part2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2477 : MoveTable := (.node moves5Part2475 moves5Part2476)
/-- Generated certificate helper. -/
noncomputable def moves5Part2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2480 : MoveTable := (.node moves5Part2478 moves5Part2479)
/-- Generated certificate helper. -/
noncomputable def moves5Part2481 : MoveTable := (.node moves5Part2477 moves5Part2480)
/-- Generated certificate helper. -/
noncomputable def moves5Part2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2483 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2484 : MoveTable := (.node moves5Part2482 moves5Part2483)
/-- Generated certificate helper. -/
noncomputable def moves5Part2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2487 : MoveTable := (.node moves5Part2485 moves5Part2486)
/-- Generated certificate helper. -/
noncomputable def moves5Part2488 : MoveTable := (.node moves5Part2484 moves5Part2487)
/-- Generated certificate helper. -/
noncomputable def moves5Part2489 : MoveTable := (.node moves5Part2481 moves5Part2488)
/-- Generated certificate helper. -/
noncomputable def moves5Part2490 : MoveTable := (.node moves5Part2474 moves5Part2489)
/-- Generated certificate helper. -/
noncomputable def moves5Part2491 : MoveTable := (.node moves5Part2459 moves5Part2490)
/-- Generated certificate helper. -/
noncomputable def moves5Part2492 : MoveTable := (.leaf (⟨0, 1, (15, 0, 0),
    ((-3, 22, 6), (14, -3, 18), (-18, -6, 13)), 0x1e, 0x1c0a9, 0x800432aa4e8aded0988c4a267, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2493 : MoveTable := (.leaf (⟨3, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a,
    0x13131439475bc06215a194073, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2494 : MoveTable := (.node moves5Part2492 moves5Part2493)
/-- Generated certificate helper. -/
noncomputable def moves5Part2495 : MoveTable := (.leaf (⟨2, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2496 : MoveTable := (.leaf (⟨11, 23, (15, 0,
    0), ((-3, 6, -22), (14, 18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0x1bc417124b8362a4158031d33,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2497 : MoveTable := (.node moves5Part2495 moves5Part2496)
/-- Generated certificate helper. -/
noncomputable def moves5Part2498 : MoveTable := (.node moves5Part2494 moves5Part2497)
/-- Generated certificate helper. -/
noncomputable def moves5Part2499 : MoveTable := (.leaf (⟨9, 16, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (-18, -13, -6)),
    0xc9, 0x58ca, 0x315844446d4c9d3828013bc4b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2500 : MoveTable := (.leaf (⟨6, 22, (8, 0, 0), ((3, 18, 14), (-22,
    6, -3), (6, 13, -18)), 0xc9, 0x152e0, 0x501914a0b312c727c0c171da4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2501 : MoveTable := (.node moves5Part2499 moves5Part2500)
/-- Generated certificate helper. -/
noncomputable def moves5Part2502 : MoveTable := (.leaf (⟨3,
    18, (8, 0, 0), ((3, 14, -18), (6, -18, -13), (22, 3, 6)), 0x2d, 0x1d284,
    0x6a26332e493860a609ee04485, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2503 : MoveTable := (.leaf (⟨4, 16, (8, 0, 0), ((3, 22, 6), (14, 3,
    -18), (18,
    -6, 13)), 0x1e, 0x5313, 0x290cc8b50394d2e0bd4b80807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2504 : MoveTable := (.node moves5Part2502 moves5Part2503)
/-- Generated certificate helper. -/
noncomputable def moves5Part2505 : MoveTable := (.node moves5Part2501 moves5Part2504)
/-- Generated certificate helper. -/
noncomputable def moves5Part2506 : MoveTable := (.node moves5Part2498 moves5Part2505)
/-- Generated certificate helper. -/
noncomputable def moves5Part2507 : MoveTable := (.leaf (⟨0,
    10, (7, 0, 0), ((-13, 18, 6), (-6, 3, -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2508 : MoveTable := (.leaf (⟨11, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3),
    (-18, 3, 14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2509 : MoveTable := (.node moves5Part2507 moves5Part2508)
/-- Generated certificate helper. -/
noncomputable def moves5Part2510 : MoveTable := (.leaf (⟨1, 10, (7, 0,
    0), ((-13, -6, 18), (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2511 : MoveTable := (.leaf (⟨10, 14, (16, 0, 0), ((13, 18, 6), (-18,
    14, -3), (6, 3, -22)), 0x1b, 0x22343,
    0x7b08d2a8035a13134a079b841, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2512 : MoveTable := (.node moves5Part2510 moves5Part2511)
/-- Generated certificate helper. -/
noncomputable def moves5Part2513 : MoveTable := (.node moves5Part2509 moves5Part2512)
/-- Generated certificate helper. -/
noncomputable def moves5Part2514 : MoveTable := (.leaf (⟨11, 10, (7, 0, 0), ((-13, -6, -18),
    (-6, 22, -3), (18, 3, -14)), 0x1b, 0x1d811, 0x49cc28ca015a90c6b860790b3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2515 : MoveTable := (.leaf (⟨7, 14,
    (16, 0, 0), ((13, 18, -6), (-18, 14, 3), (6, 3, 22)), 0x4e, 0x1422b,
    0x1a8056b08f42e29918f074c22, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2516 : MoveTable := (.node moves5Part2514 moves5Part2515)
/-- Generated certificate helper. -/
noncomputable def moves5Part2517 : MoveTable := (.leaf (⟨4, 9, (16, 0, 0), ((13, -18, 6), (-6, 3,
    22), (18, 14, 3)), 0x8d, 0x5313, 0x154189a534bd0b38db07088c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2518 : MoveTable := (.leaf (⟨3, 11, (7, 0, 0),
    ((-13, 6, 18), (-18, 3, -14), (-6, -22, 3)), 0x72, 0x1560c, 0x3146814a7072969884ed201ec,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2519 : MoveTable := (.node moves5Part2517 moves5Part2518)
/-- Generated certificate helper. -/
noncomputable def moves5Part2520 : MoveTable := (.node moves5Part2516 moves5Part2519)
/-- Generated certificate helper. -/
noncomputable def moves5Part2521 : MoveTable := (.node moves5Part2513 moves5Part2520)
/-- Generated certificate helper. -/
noncomputable def moves5Part2522 : MoveTable := (.node moves5Part2506 moves5Part2521)
/-- Generated certificate helper. -/
noncomputable def moves5Part2523 : MoveTable := (.leaf (⟨9, 4, (15, 0, 0), ((-3, -14, -18), (-6,
    18,
    -13), (22, 3, -6)), 0xd2, 0x2340d, 0x429c7125910196f1ce5068485, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2524 : MoveTable := (.leaf (⟨1, 5, (15, 0,
    0), ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0x3410c8846773e6a91169034a2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2525 : MoveTable := (.node moves5Part2523 moves5Part2524)
/-- Generated certificate helper. -/
noncomputable def moves5Part2526 : MoveTable := (.leaf (⟨8, 16, (15, 0, 0), ((-3, -6, -22), (-14,
    18, -3), (-18, -13, 6)), 0x36,
    0x2885a, 0x6c468215869266e5402079d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2527 : MoveTable := (.leaf (⟨4, 0, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (-6, -13, -18)), 0x63, 0x21558, 0x624886866b50dc27c007348b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2528 : MoveTable := (.node moves5Part2526 moves5Part2527)
/-- Generated certificate helper. -/
noncomputable def moves5Part2529 : MoveTable := (.node moves5Part2525 moves5Part2528)
/-- Generated certificate helper. -/
noncomputable def moves5Part2530 : MoveTable := (.leaf (⟨0, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0x49513530111c84b691c7305f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2531 : MoveTable := (.leaf (⟨10, 23, (15, 0, 0), ((-3, 6, 22), (14,
    18, -3),
    (18, -13, 6)), 0x63, 0x2b214, 0x5924e0bc436c1512a00c39a69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2532 : MoveTable := (.node moves5Part2530 moves5Part2531)
/-- Generated certificate helper. -/
noncomputable def moves5Part2533 : MoveTable := (.leaf (⟨5, 19, (8, 0,
    0), ((3, -22, 6), (18, 6, 13), (-14, 3, 18)), 0x87, 0x2a318, 0x9a5e73080d5b21219221428ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2534 : MoveTable := (.leaf (⟨10, 17, (15, 0, 0), ((-3, 14, 18), (-22,
    3, -6), (6, 18, -13)), 0xb4, 0x298d0,
    0x1414b7c9278a08501873731a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2535 : MoveTable := (.node moves5Part2533 moves5Part2534)
/-- Generated certificate helper. -/
noncomputable def moves5Part2536 : MoveTable := (.node moves5Part2532 moves5Part2535)
/-- Generated certificate helper. -/
noncomputable def moves5Part2537 : MoveTable := (.node moves5Part2529 moves5Part2536)
/-- Generated certificate helper. -/
noncomputable def moves5Part2538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2539 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2540 : MoveTable := (.node moves5Part2538 moves5Part2539)
/-- Generated certificate helper. -/
noncomputable def moves5Part2541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2543 : MoveTable := (.node moves5Part2541 moves5Part2542)
/-- Generated certificate helper. -/
noncomputable def moves5Part2544 : MoveTable := (.node moves5Part2540 moves5Part2543)
/-- Generated certificate helper. -/
noncomputable def moves5Part2545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2546 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2547 : MoveTable := (.node moves5Part2545 moves5Part2546)
/-- Generated certificate helper. -/
noncomputable def moves5Part2548 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2550 : MoveTable := (.node moves5Part2548 moves5Part2549)
/-- Generated certificate helper. -/
noncomputable def moves5Part2551 : MoveTable := (.node moves5Part2547 moves5Part2550)
/-- Generated certificate helper. -/
noncomputable def moves5Part2552 : MoveTable := (.node moves5Part2544 moves5Part2551)
/-- Generated certificate helper. -/
noncomputable def moves5Part2553 : MoveTable := (.node moves5Part2537 moves5Part2552)
/-- Generated certificate helper. -/
noncomputable def moves5Part2554 : MoveTable := (.node moves5Part2522 moves5Part2553)
/-- Generated certificate helper. -/
noncomputable def moves5Part2555 : MoveTable := (.node moves5Part2491 moves5Part2554)
/-- Generated certificate helper. -/
noncomputable def moves5Part2556 : MoveTable := (.node moves5Part2428 moves5Part2555)
/-- Generated certificate helper. -/
noncomputable def moves5Part2557 : MoveTable := (.node moves5Part2301 moves5Part2556)
/-- Generated certificate helper. -/
noncomputable def moves5Part2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665,
    0x91d061308b4cdaa7ba2180065, 0xabcca2168363a4282408bb6cb09e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2559 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2560 : MoveTable := (.node moves5Part2558 moves5Part2559)
/-- Generated certificate helper. -/
noncomputable def moves5Part2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2562 : MoveTable := (.leaf (⟨2, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2563 : MoveTable := (.node moves5Part2561 moves5Part2562)
/-- Generated certificate helper. -/
noncomputable def moves5Part2564 : MoveTable := (.node moves5Part2560 moves5Part2563)
/-- Generated certificate helper. -/
noncomputable def moves5Part2565 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2567 : MoveTable := (.node moves5Part2565 moves5Part2566)
/-- Generated certificate helper. -/
noncomputable def moves5Part2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2570 : MoveTable := (.node moves5Part2568 moves5Part2569)
/-- Generated certificate helper. -/
noncomputable def moves5Part2571 : MoveTable := (.node moves5Part2567 moves5Part2570)
/-- Generated certificate helper. -/
noncomputable def moves5Part2572 : MoveTable := (.node moves5Part2564 moves5Part2571)
/-- Generated certificate helper. -/
noncomputable def moves5Part2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2575 : MoveTable := (.node moves5Part2573 moves5Part2574)
/-- Generated certificate helper. -/
noncomputable def moves5Part2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2577 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2578 : MoveTable := (.node moves5Part2576 moves5Part2577)
/-- Generated certificate helper. -/
noncomputable def moves5Part2579 : MoveTable := (.node moves5Part2575 moves5Part2578)
/-- Generated certificate helper. -/
noncomputable def moves5Part2580 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2582 : MoveTable := (.node moves5Part2580 moves5Part2581)
/-- Generated certificate helper. -/
noncomputable def moves5Part2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2585 : MoveTable := (.node moves5Part2583 moves5Part2584)
/-- Generated certificate helper. -/
noncomputable def moves5Part2586 : MoveTable := (.node moves5Part2582 moves5Part2585)
/-- Generated certificate helper. -/
noncomputable def moves5Part2587 : MoveTable := (.node moves5Part2579 moves5Part2586)
/-- Generated certificate helper. -/
noncomputable def moves5Part2588 : MoveTable := (.node moves5Part2572 moves5Part2587)
/-- Generated certificate helper. -/
noncomputable def moves5Part2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2591 : MoveTable := (.node moves5Part2589 moves5Part2590)
/-- Generated certificate helper. -/
noncomputable def moves5Part2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2594 : MoveTable := (.node moves5Part2592 moves5Part2593)
/-- Generated certificate helper. -/
noncomputable def moves5Part2595 : MoveTable := (.node moves5Part2591 moves5Part2594)
/-- Generated certificate helper. -/
noncomputable def moves5Part2596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2597 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2598 : MoveTable := (.node moves5Part2596 moves5Part2597)
/-- Generated certificate helper. -/
noncomputable def moves5Part2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2601 : MoveTable := (.node moves5Part2599 moves5Part2600)
/-- Generated certificate helper. -/
noncomputable def moves5Part2602 : MoveTable := (.node moves5Part2598 moves5Part2601)
/-- Generated certificate helper. -/
noncomputable def moves5Part2603 : MoveTable := (.node moves5Part2595 moves5Part2602)
/-- Generated certificate helper. -/
noncomputable def moves5Part2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2606 : MoveTable := (.node moves5Part2604 moves5Part2605)
/-- Generated certificate helper. -/
noncomputable def moves5Part2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2609 : MoveTable := (.node moves5Part2607 moves5Part2608)
/-- Generated certificate helper. -/
noncomputable def moves5Part2610 : MoveTable := (.node moves5Part2606 moves5Part2609)
/-- Generated certificate helper. -/
noncomputable def moves5Part2611 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2612 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2613 : MoveTable := (.node moves5Part2611 moves5Part2612)
/-- Generated certificate helper. -/
noncomputable def moves5Part2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2616 : MoveTable := (.node moves5Part2614 moves5Part2615)
/-- Generated certificate helper. -/
noncomputable def moves5Part2617 : MoveTable := (.node moves5Part2613 moves5Part2616)
/-- Generated certificate helper. -/
noncomputable def moves5Part2618 : MoveTable := (.node moves5Part2610 moves5Part2617)
/-- Generated certificate helper. -/
noncomputable def moves5Part2619 : MoveTable := (.node moves5Part2603 moves5Part2618)
/-- Generated certificate helper. -/
noncomputable def moves5Part2620 : MoveTable := (.node moves5Part2588 moves5Part2619)
/-- Generated certificate helper. -/
noncomputable def moves5Part2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0),
    ((-3, -4, 0), (0, 0, 5), (4, -3, 0)), 0x2d, 0, 0x514e220c28934067452b9be0c,
    0x25ec9934ae9855178050a2c683b2a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3), (0, 5,
    0)), 0x36, 0, 0x305043a40578a0353a6d64572, 0x5be8c01a512d6e81cdc14b542858e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2623 : MoveTable := (.node moves5Part2621 moves5Part2622)
/-- Generated certificate helper. -/
noncomputable def moves5Part2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4, 0, -3)), 0x93, 0, 0x32c64015220b8f1621f29b60a,
    0x202724056f614f7a24d68d4628354e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2626 : MoveTable := (.node moves5Part2624 moves5Part2625)
/-- Generated certificate helper. -/
noncomputable def moves5Part2627 : MoveTable := (.node moves5Part2623 moves5Part2626)
/-- Generated certificate helper. -/
noncomputable def moves5Part2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0, 0), (0, 4, -3),
    (0, 3, 4)), 0x1b, 0,
    0x308a14ad0a9ca3061c6d7100f, 0x2bda60b9825216919c0484653a56d7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0),
    ((5, 0, 0), (0, -4, -3), (0, -3, 4)), 0xb1, 0, 0x4a16a314418c27203dc41b587,
    0x8c272ad2f638c804292b794cd7044c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2630 : MoveTable := (.node moves5Part2628 moves5Part2629)
/-- Generated certificate helper. -/
noncomputable def moves5Part2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2633 : MoveTable := (.node moves5Part2631 moves5Part2632)
/-- Generated certificate helper. -/
noncomputable def moves5Part2634 : MoveTable := (.node moves5Part2630 moves5Part2633)
/-- Generated certificate helper. -/
noncomputable def moves5Part2635 : MoveTable := (.node moves5Part2627 moves5Part2634)
/-- Generated certificate helper. -/
noncomputable def moves5Part2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2638 : MoveTable := (.node moves5Part2636 moves5Part2637)
/-- Generated certificate helper. -/
noncomputable def moves5Part2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2641 : MoveTable := (.node moves5Part2639 moves5Part2640)
/-- Generated certificate helper. -/
noncomputable def moves5Part2642 : MoveTable := (.node moves5Part2638 moves5Part2641)
/-- Generated certificate helper. -/
noncomputable def moves5Part2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2645 : MoveTable := (.node moves5Part2643 moves5Part2644)
/-- Generated certificate helper. -/
noncomputable def moves5Part2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2648 : MoveTable := (.node moves5Part2646 moves5Part2647)
/-- Generated certificate helper. -/
noncomputable def moves5Part2649 : MoveTable := (.node moves5Part2645 moves5Part2648)
/-- Generated certificate helper. -/
noncomputable def moves5Part2650 : MoveTable := (.node moves5Part2642 moves5Part2649)
/-- Generated certificate helper. -/
noncomputable def moves5Part2651 : MoveTable := (.node moves5Part2635 moves5Part2650)
/-- Generated certificate helper. -/
noncomputable def moves5Part2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2654 : MoveTable := (.node moves5Part2652 moves5Part2653)
/-- Generated certificate helper. -/
noncomputable def moves5Part2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2657 : MoveTable := (.node moves5Part2655 moves5Part2656)
/-- Generated certificate helper. -/
noncomputable def moves5Part2658 : MoveTable := (.node moves5Part2654 moves5Part2657)
/-- Generated certificate helper. -/
noncomputable def moves5Part2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2661 : MoveTable := (.node moves5Part2659 moves5Part2660)
/-- Generated certificate helper. -/
noncomputable def moves5Part2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2664 : MoveTable := (.node moves5Part2662 moves5Part2663)
/-- Generated certificate helper. -/
noncomputable def moves5Part2665 : MoveTable := (.node moves5Part2661 moves5Part2664)
/-- Generated certificate helper. -/
noncomputable def moves5Part2666 : MoveTable := (.node moves5Part2658 moves5Part2665)
/-- Generated certificate helper. -/
noncomputable def moves5Part2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2669 : MoveTable := (.node moves5Part2667 moves5Part2668)
/-- Generated certificate helper. -/
noncomputable def moves5Part2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2672 : MoveTable := (.node moves5Part2670 moves5Part2671)
/-- Generated certificate helper. -/
noncomputable def moves5Part2673 : MoveTable := (.node moves5Part2669 moves5Part2672)
/-- Generated certificate helper. -/
noncomputable def moves5Part2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2676 : MoveTable := (.node moves5Part2674 moves5Part2675)
/-- Generated certificate helper. -/
noncomputable def moves5Part2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2679 : MoveTable := (.node moves5Part2677 moves5Part2678)
/-- Generated certificate helper. -/
noncomputable def moves5Part2680 : MoveTable := (.node moves5Part2676 moves5Part2679)
/-- Generated certificate helper. -/
noncomputable def moves5Part2681 : MoveTable := (.node moves5Part2673 moves5Part2680)
/-- Generated certificate helper. -/
noncomputable def moves5Part2682 : MoveTable := (.node moves5Part2666 moves5Part2681)
/-- Generated certificate helper. -/
noncomputable def moves5Part2683 : MoveTable := (.node moves5Part2651 moves5Part2682)
/-- Generated certificate helper. -/
noncomputable def moves5Part2684 : MoveTable := (.node moves5Part2620 moves5Part2683)
/-- Generated certificate helper. -/
noncomputable def moves5Part2685 : MoveTable := (.leaf (⟨4, 6, (1,
    0, 0), ((1, -18, -6), (18, -1, 6), (-6, -6, 17)), 0x1b, 0x20a99, 0,
    0xb26ab85001995e76a24e3446462857⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2686 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -18, 6), (-18, 1,
    6), (-6,
    -6, -17)), 0xe4, 0x1d811, 0, 0x9992f956e01ad0d558548c025238ec⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2687 : MoveTable := (.node moves5Part2685 moves5Part2686)
/-- Generated certificate helper. -/
noncomputable def moves5Part2688 : MoveTable := (.leaf (⟨7, 0, (1, 0,
    0), ((1, -6, -18), (-18, -6, 1), (-6, 17, -6)), 0x8d, 0x1d508, 0,
    0x7d4c09dd325b468b51422ba0c89c24⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2689 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6,
    -17, -6)), 0x27, 0x2b460, 0, 0x9227830ae50ad41a16d4ca77301f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2690 : MoveTable := (.node moves5Part2688 moves5Part2689)
/-- Generated certificate helper. -/
noncomputable def moves5Part2691 : MoveTable := (.node moves5Part2687 moves5Part2690)
/-- Generated certificate helper. -/
noncomputable def moves5Part2692 : MoveTable := (.leaf (⟨10,
    4, (18, 0, 0), ((-1, -6, 18), (-6, -17, -6), (18, -6, -1)), 0x4e, 0x2a318, 0,
    0x785d41c8e2bd4cb625408b4859c2c8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2693 : MoveTable := (.leaf (⟨3, 0, (1, 0, 0), ((1, 6, 18), (-18, 6,
    -1), (-6,
    -17, 6)), 0x72, 0x1d062, 0, 0x926f301aaf40dab12a96204f1641c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2694 : MoveTable := (.node moves5Part2692 moves5Part2693)
/-- Generated certificate helper. -/
noncomputable def moves5Part2695 : MoveTable := (.leaf (⟨1, 3, (18, 0,
    0), ((-1, -18, 6), (6, -6, -17), (-18, -1, -6)), 0x72, 0xd0d4, 0,
    0x1d2d172c577a547806486918031675⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2696 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18,
    1, -6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2697 : MoveTable := (.node moves5Part2695 moves5Part2696)
/-- Generated certificate helper. -/
noncomputable def moves5Part2698 : MoveTable := (.node moves5Part2694 moves5Part2697)
/-- Generated certificate helper. -/
noncomputable def moves5Part2699 : MoveTable := (.node moves5Part2691 moves5Part2698)
/-- Generated certificate helper. -/
noncomputable def moves5Part2700 : MoveTable := (.leaf (⟨9, 10, (9, 0, 0), ((17, -6, -6), (6, -1,
    18), (-6, -18, 1)), 0xb1, 0x10b0b, 0,
    0x82632986e342d47abdaca02ce288c4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2701 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1),
    (-6, 1, 18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2702 : MoveTable := (.node moves5Part2700 moves5Part2701)
/-- Generated certificate helper. -/
noncomputable def moves5Part2703 : MoveTable := (.leaf (⟨8, 9, (10,
    0, 0), ((-17, -6, 6), (6, -18, -1), (-6, -1, -18)), 0x27, 0xb544, 0,
    0xa9944bc2d44016963e4e694e398622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2704 : MoveTable := (.leaf (⟨4, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18),
    (6, -18, 1)), 0xe4, 0x1306c, 0, 0x91a0218181b3dcd4a144ade7459e25⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2705 : MoveTable := (.node moves5Part2703 moves5Part2704)
/-- Generated certificate helper. -/
noncomputable def moves5Part2706 : MoveTable := (.node moves5Part2702 moves5Part2705)
/-- Generated certificate helper. -/
noncomputable def moves5Part2707 : MoveTable := (.leaf (⟨10, 13, (5, 0, 0), ((-15, -10, -6), (-6,
    15, -10), (10, -6, -15)), 0x2d, 0xaa1c, 0,
    0x6ce2e3d952801f4a88855a06cb8526⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2708 : MoveTable := (.leaf (⟨10, 12, (5, 0, 0), ((-15, -6, 10), (-10,
    15, -6),
    (-6, -10, -15)), 0x63, 0x1832a, 0, 0x1c96cb42af6d2e43c426981092a84e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2709 : MoveTable := (.node moves5Part2707 moves5Part2708)
/-- Generated certificate helper. -/
noncomputable def moves5Part2710 : MoveTable := (.leaf (⟨3, 12,
    (5, 0, 0), ((-15, 6, -10), (-10, -15, 6), (-6, 10, 15)), 0xc9, 0x18561, 0,
    0x7d61662e4325e8d30627709454a013⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2711 : MoveTable := (.leaf (⟨3, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6,
    15, -10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2712 : MoveTable := (.node moves5Part2710 moves5Part2711)
/-- Generated certificate helper. -/
noncomputable def moves5Part2713 : MoveTable := (.node moves5Part2709 moves5Part2712)
/-- Generated certificate helper. -/
noncomputable def moves5Part2714 : MoveTable := (.node moves5Part2706 moves5Part2713)
/-- Generated certificate helper. -/
noncomputable def moves5Part2715 : MoveTable := (.node moves5Part2699 moves5Part2714)
/-- Generated certificate helper. -/
noncomputable def moves5Part2716 : MoveTable := (.leaf (⟨2, 13, (14, 0, 0), ((15, -10, 6), (6, 15,
    10), (-10, -6, 15)), 0xd2, 0x1181d,
    0, 0x42d830dcc9154a40428f9b5d1b1e4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2717 : MoveTable := (.leaf (⟨4, 13, (14, 0, 0), ((15, 6, 10), (6, 10,
    -15),
    (-10, 15, 6)), 0x39, 0x11163, 0, 0xb0c84aee328895a01f0b3a53534f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2718 : MoveTable := (.node moves5Part2716 moves5Part2717)
/-- Generated certificate helper. -/
noncomputable def moves5Part2719 : MoveTable := (.leaf (⟨6, 16,
    (14, 0, 0), ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0x8898d7d17305af02a2a61c92e09d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2720 : MoveTable := (.leaf (⟨9, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (6, -15, -10)), 0x4b, 0x1888d, 0, 0x6d0538ad8fb4017418b571e441a921⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2721 : MoveTable := (.node moves5Part2719 moves5Part2720)
/-- Generated certificate helper. -/
noncomputable def moves5Part2722 : MoveTable := (.node moves5Part2718 moves5Part2721)
/-- Generated certificate helper. -/
noncomputable def moves5Part2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2725 : MoveTable := (.node moves5Part2723 moves5Part2724)
/-- Generated certificate helper. -/
noncomputable def moves5Part2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2728 : MoveTable := (.node moves5Part2726 moves5Part2727)
/-- Generated certificate helper. -/
noncomputable def moves5Part2729 : MoveTable := (.node moves5Part2725 moves5Part2728)
/-- Generated certificate helper. -/
noncomputable def moves5Part2730 : MoveTable := (.node moves5Part2722 moves5Part2729)
/-- Generated certificate helper. -/
noncomputable def moves5Part2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2733 : MoveTable := (.node moves5Part2731 moves5Part2732)
/-- Generated certificate helper. -/
noncomputable def moves5Part2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2736 : MoveTable := (.node moves5Part2734 moves5Part2735)
/-- Generated certificate helper. -/
noncomputable def moves5Part2737 : MoveTable := (.node moves5Part2733 moves5Part2736)
/-- Generated certificate helper. -/
noncomputable def moves5Part2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2739 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2740 : MoveTable := (.node moves5Part2738 moves5Part2739)
/-- Generated certificate helper. -/
noncomputable def moves5Part2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2743 : MoveTable := (.node moves5Part2741 moves5Part2742)
/-- Generated certificate helper. -/
noncomputable def moves5Part2744 : MoveTable := (.node moves5Part2740 moves5Part2743)
/-- Generated certificate helper. -/
noncomputable def moves5Part2745 : MoveTable := (.node moves5Part2737 moves5Part2744)
/-- Generated certificate helper. -/
noncomputable def moves5Part2746 : MoveTable := (.node moves5Part2730 moves5Part2745)
/-- Generated certificate helper. -/
noncomputable def moves5Part2747 : MoveTable := (.node moves5Part2715 moves5Part2746)
/-- Generated certificate helper. -/
noncomputable def moves5Part2748 : MoveTable := (.leaf (⟨8, 23, (15, 0, 0),
    ((-3, 22, 6), (14, -3, 18), (18, 6, -13)), 0x4b, 0x1d062, 0x7846222dd26aa1101cb342586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2749 : MoveTable := (.leaf (⟨0, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2750 : MoveTable := (.node moves5Part2748 moves5Part2749)
/-- Generated certificate helper. -/
noncomputable def moves5Part2751 : MoveTable := (.leaf (⟨7, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6,
    3), (-6, 13, -18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2752 : MoveTable := (.leaf (⟨6, 1, (8, 0, 0),
    ((3, -6, 22), (-14, -18, -3), (18, -13, -6)), 0xc9, 0x1c445, 0x14060915ca7c5ab492613990c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2753 : MoveTable := (.node moves5Part2751 moves5Part2752)
/-- Generated certificate helper. -/
noncomputable def moves5Part2754 : MoveTable := (.node moves5Part2750 moves5Part2753)
/-- Generated certificate helper. -/
noncomputable def moves5Part2755 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)),
    0x63, 0x1ca0a, 0xe02538b25b62f620c70cc89, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2756 : MoveTable := (.leaf (⟨0, 4, (15, 0, 0), ((-3, -18, -14),
    (-6, -13, 18), (22, -6, 3)), 0xc6, 0x1c0a9, 0x48a2c520ee02ccf9346499601, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2757 : MoveTable := (.node moves5Part2755 moves5Part2756)
/-- Generated certificate helper. -/
noncomputable def moves5Part2758 : MoveTable := (.leaf (⟨7, 22, (15, 0, 0), ((-3, -14, 18), (22,
    3, 6), (-6, 18, 13)), 0xb4, 0x1560c,
    0x62a202a66818a4b719af240e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2759 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14,
    -3, 18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2760 : MoveTable := (.node moves5Part2758 moves5Part2759)
/-- Generated certificate helper. -/
noncomputable def moves5Part2761 : MoveTable := (.node moves5Part2757 moves5Part2760)
/-- Generated certificate helper. -/
noncomputable def moves5Part2762 : MoveTable := (.node moves5Part2754 moves5Part2761)
/-- Generated certificate helper. -/
noncomputable def moves5Part2763 : MoveTable := (.leaf (⟨3,
    15, (7, 0, 0), ((-13, 18, 6), (6, -3, 22), (18, 14, -3)), 0x72, 0x2046b,
    0x61dcd0116182149119f11ca65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2764 : MoveTable := (.leaf (⟨0, 15, (7, 0, 0), ((-13, 6, -18), (6, 22,
    3), (18,
    -3, -14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2765 : MoveTable := (.node moves5Part2763 moves5Part2764)
/-- Generated certificate helper. -/
noncomputable def moves5Part2766 : MoveTable := (.leaf (⟨4, 8, (7, 0, 0),
    ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2767 : MoveTable := (.leaf (⟨2, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558,
    0x63c6e124e442d520c660834a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2768 : MoveTable := (.node moves5Part2766 moves5Part2767)
/-- Generated certificate helper. -/
noncomputable def moves5Part2769 : MoveTable := (.node moves5Part2765 moves5Part2768)
/-- Generated certificate helper. -/
noncomputable def moves5Part2770 : MoveTable := (.leaf (⟨4, 12, (16, 0, 0), ((13, 6, 18),
    (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x418e36b9e052d338c8418148c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2771 : MoveTable := (.leaf (⟨11, 11,
    (16, 0, 0), ((13, 18, -6), (18, -14, -3), (6, 3, 22)), 0xe4, 0x152e0,
    0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2772 : MoveTable := (.node moves5Part2770 moves5Part2771)
/-- Generated certificate helper. -/
noncomputable def moves5Part2773 : MoveTable := (.leaf (⟨9, 11, (16, 0, 0), ((13, -18, 6), (18,
    14,
    3), (6, -3, -22)), 0x1b, 0x15119, 0x1990598a125b92a21df16040d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2774 : MoveTable := (.leaf (⟨8, 8, (7, 0, 0),
    ((-13, 6, 18), (18, -3, 14), (6, 22, -3)), 0x8d, 0xd0d4, 0x888b2c6136a50a9180e19d8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2775 : MoveTable := (.node moves5Part2773 moves5Part2774)
/-- Generated certificate helper. -/
noncomputable def moves5Part2776 : MoveTable := (.node moves5Part2772 moves5Part2775)
/-- Generated certificate helper. -/
noncomputable def moves5Part2777 : MoveTable := (.node moves5Part2769 moves5Part2776)
/-- Generated certificate helper. -/
noncomputable def moves5Part2778 : MoveTable := (.node moves5Part2762 moves5Part2777)
/-- Generated certificate helper. -/
noncomputable def moves5Part2779 : MoveTable := (.leaf (⟨3, 22, (8, 0, 0), ((3, 14, 18), (-22, -3,
    6), (6, -18,
    13)), 0xe1, 0x2a644, 0x4266502a2c10d72339ed81027, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2780 : MoveTable := (.leaf (⟨9, 23, (15, 0, 0), ((-3, -22,
    6), (14, 3, 18), (18, -6, -13)), 0xb4, 0x2b460, 0x2397278c22845aa619092cc07, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2781 : MoveTable := (.node moves5Part2779 moves5Part2780)
/-- Generated certificate helper. -/
noncomputable def moves5Part2782 : MoveTable := (.leaf (⟨10, 20, (8, 0, 0), ((3, 6, 22), (-18,
    -13, 6), (14, -18, 3)), 0x93, 0x298d0,
    0x6400a385c59a22f5c84468d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2783 : MoveTable := (.leaf (⟨7, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22,
    6, 3)), 0x39, 0x23151, 0x720ea60a29581e66c8832cc30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2784 : MoveTable := (.node moves5Part2782 moves5Part2783)
/-- Generated certificate helper. -/
noncomputable def moves5Part2785 : MoveTable := (.node moves5Part2781 moves5Part2784)
/-- Generated certificate helper. -/
noncomputable def moves5Part2786 : MoveTable := (.leaf (⟨10, 18, (8,
    0, 0), ((3, -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x59932434733c02a78184115d1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2787 : MoveTable := (.leaf (⟨7, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5,
    0x489b13cc859310e1a8d0081eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2788 : MoveTable := (.node moves5Part2786 moves5Part2787)
/-- Generated certificate helper. -/
noncomputable def moves5Part2789 : MoveTable := (.leaf (⟨3, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0x9a5e73080d5b21219221428ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2790 : MoveTable := (.leaf (⟨9, 21, (15, 0,
    0), ((-3, 14, 18), (6, 18, -13), (22, -3, 6)), 0x2d, 0x2885a, 0xc50a741649a406188f2635e5,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2791 : MoveTable := (.node moves5Part2789 moves5Part2790)
/-- Generated certificate helper. -/
noncomputable def moves5Part2792 : MoveTable := (.node moves5Part2788 moves5Part2791)
/-- Generated certificate helper. -/
noncomputable def moves5Part2793 : MoveTable := (.node moves5Part2785 moves5Part2792)
/-- Generated certificate helper. -/
noncomputable def moves5Part2794 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2795 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2796 : MoveTable := (.node moves5Part2794 moves5Part2795)
/-- Generated certificate helper. -/
noncomputable def moves5Part2797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2798 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2799 : MoveTable := (.node moves5Part2797 moves5Part2798)
/-- Generated certificate helper. -/
noncomputable def moves5Part2800 : MoveTable := (.node moves5Part2796 moves5Part2799)
/-- Generated certificate helper. -/
noncomputable def moves5Part2801 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2803 : MoveTable := (.node moves5Part2801 moves5Part2802)
/-- Generated certificate helper. -/
noncomputable def moves5Part2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2806 : MoveTable := (.node moves5Part2804 moves5Part2805)
/-- Generated certificate helper. -/
noncomputable def moves5Part2807 : MoveTable := (.node moves5Part2803 moves5Part2806)
/-- Generated certificate helper. -/
noncomputable def moves5Part2808 : MoveTable := (.node moves5Part2800 moves5Part2807)
/-- Generated certificate helper. -/
noncomputable def moves5Part2809 : MoveTable := (.node moves5Part2793 moves5Part2808)
/-- Generated certificate helper. -/
noncomputable def moves5Part2810 : MoveTable := (.node moves5Part2778 moves5Part2809)
/-- Generated certificate helper. -/
noncomputable def moves5Part2811 : MoveTable := (.node moves5Part2747 moves5Part2810)
/-- Generated certificate helper. -/
noncomputable def moves5Part2812 : MoveTable := (.node moves5Part2684 moves5Part2811)
/-- Generated certificate helper. -/
noncomputable def moves5Part2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1,
    -2, -2), (-2, -2, 1), (-2, 1, -2)), 0, 0x86ac, 0x719271ccaa4322b849a078444,
    0x1a60c94c555209433ece0ac0dbc4e5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2814 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44, 0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2815 : MoveTable := (.node moves5Part2813 moves5Part2814)
/-- Generated certificate helper. -/
noncomputable def moves5Part2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1,
    2, 2), (-2, 2, -1), (-2, -1, 2)), 0, 0x8953, 0x3a4ce516635c5882082f03650,
    0xa8a7264123a110a759e629e3768161⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2818 : MoveTable := (.node moves5Part2816 moves5Part2817)
/-- Generated certificate helper. -/
noncomputable def moves5Part2819 : MoveTable := (.node moves5Part2815 moves5Part2818)
/-- Generated certificate helper. -/
noncomputable def moves5Part2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2822 : MoveTable := (.node moves5Part2820 moves5Part2821)
/-- Generated certificate helper. -/
noncomputable def moves5Part2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2825 : MoveTable := (.node moves5Part2823 moves5Part2824)
/-- Generated certificate helper. -/
noncomputable def moves5Part2826 : MoveTable := (.node moves5Part2822 moves5Part2825)
/-- Generated certificate helper. -/
noncomputable def moves5Part2827 : MoveTable := (.node moves5Part2819 moves5Part2826)
/-- Generated certificate helper. -/
noncomputable def moves5Part2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2830 : MoveTable := (.node moves5Part2828 moves5Part2829)
/-- Generated certificate helper. -/
noncomputable def moves5Part2831 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2833 : MoveTable := (.node moves5Part2831 moves5Part2832)
/-- Generated certificate helper. -/
noncomputable def moves5Part2834 : MoveTable := (.node moves5Part2830 moves5Part2833)
/-- Generated certificate helper. -/
noncomputable def moves5Part2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2837 : MoveTable := (.node moves5Part2835 moves5Part2836)
/-- Generated certificate helper. -/
noncomputable def moves5Part2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2840 : MoveTable := (.node moves5Part2838 moves5Part2839)
/-- Generated certificate helper. -/
noncomputable def moves5Part2841 : MoveTable := (.node moves5Part2837 moves5Part2840)
/-- Generated certificate helper. -/
noncomputable def moves5Part2842 : MoveTable := (.node moves5Part2834 moves5Part2841)
/-- Generated certificate helper. -/
noncomputable def moves5Part2843 : MoveTable := (.node moves5Part2827 moves5Part2842)
/-- Generated certificate helper. -/
noncomputable def moves5Part2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2846 : MoveTable := (.node moves5Part2844 moves5Part2845)
/-- Generated certificate helper. -/
noncomputable def moves5Part2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2848 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2849 : MoveTable := (.node moves5Part2847 moves5Part2848)
/-- Generated certificate helper. -/
noncomputable def moves5Part2850 : MoveTable := (.node moves5Part2846 moves5Part2849)
/-- Generated certificate helper. -/
noncomputable def moves5Part2851 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2853 : MoveTable := (.node moves5Part2851 moves5Part2852)
/-- Generated certificate helper. -/
noncomputable def moves5Part2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2856 : MoveTable := (.node moves5Part2854 moves5Part2855)
/-- Generated certificate helper. -/
noncomputable def moves5Part2857 : MoveTable := (.node moves5Part2853 moves5Part2856)
/-- Generated certificate helper. -/
noncomputable def moves5Part2858 : MoveTable := (.node moves5Part2850 moves5Part2857)
/-- Generated certificate helper. -/
noncomputable def moves5Part2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2861 : MoveTable := (.node moves5Part2859 moves5Part2860)
/-- Generated certificate helper. -/
noncomputable def moves5Part2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2863 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2864 : MoveTable := (.node moves5Part2862 moves5Part2863)
/-- Generated certificate helper. -/
noncomputable def moves5Part2865 : MoveTable := (.node moves5Part2861 moves5Part2864)
/-- Generated certificate helper. -/
noncomputable def moves5Part2866 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2868 : MoveTable := (.node moves5Part2866 moves5Part2867)
/-- Generated certificate helper. -/
noncomputable def moves5Part2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2871 : MoveTable := (.node moves5Part2869 moves5Part2870)
/-- Generated certificate helper. -/
noncomputable def moves5Part2872 : MoveTable := (.node moves5Part2868 moves5Part2871)
/-- Generated certificate helper. -/
noncomputable def moves5Part2873 : MoveTable := (.node moves5Part2865 moves5Part2872)
/-- Generated certificate helper. -/
noncomputable def moves5Part2874 : MoveTable := (.node moves5Part2858 moves5Part2873)
/-- Generated certificate helper. -/
noncomputable def moves5Part2875 : MoveTable := (.node moves5Part2843 moves5Part2874)
/-- Generated certificate helper. -/
noncomputable def moves5Part2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911,
    0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2878 : MoveTable := (.node moves5Part2876 moves5Part2877)
/-- Generated certificate helper. -/
noncomputable def moves5Part2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0, 0x22026281271c04f92e2c6cdca, 0x8c8c0651eb45ea50ba6321ed0129a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0,
    0x11caa40464301b2641f35a62e, 0x715b24dae48a8338080f3558740d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2881 : MoveTable := (.node moves5Part2879 moves5Part2880)
/-- Generated certificate helper. -/
noncomputable def moves5Part2882 : MoveTable := (.node moves5Part2878 moves5Part2881)
/-- Generated certificate helper. -/
noncomputable def moves5Part2883 : MoveTable := (.leaf (⟨10,
    4, (0, 2, 0), ((5, 0, 0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x180e452d0973d8d894d098452,
    0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3,
    4)), 0x1b, 0, 0x5a92800c87731ed34e222ca01, 0x443214c7b4ab16bd8e552e85c269⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2885 : MoveTable := (.node moves5Part2883 moves5Part2884)
/-- Generated certificate helper. -/
noncomputable def moves5Part2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2888 : MoveTable := (.node moves5Part2886 moves5Part2887)
/-- Generated certificate helper. -/
noncomputable def moves5Part2889 : MoveTable := (.node moves5Part2885 moves5Part2888)
/-- Generated certificate helper. -/
noncomputable def moves5Part2890 : MoveTable := (.node moves5Part2882 moves5Part2889)
/-- Generated certificate helper. -/
noncomputable def moves5Part2891 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2893 : MoveTable := (.node moves5Part2891 moves5Part2892)
/-- Generated certificate helper. -/
noncomputable def moves5Part2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2895 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2896 : MoveTable := (.node moves5Part2894 moves5Part2895)
/-- Generated certificate helper. -/
noncomputable def moves5Part2897 : MoveTable := (.node moves5Part2893 moves5Part2896)
/-- Generated certificate helper. -/
noncomputable def moves5Part2898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2900 : MoveTable := (.node moves5Part2898 moves5Part2899)
/-- Generated certificate helper. -/
noncomputable def moves5Part2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2903 : MoveTable := (.node moves5Part2901 moves5Part2902)
/-- Generated certificate helper. -/
noncomputable def moves5Part2904 : MoveTable := (.node moves5Part2900 moves5Part2903)
/-- Generated certificate helper. -/
noncomputable def moves5Part2905 : MoveTable := (.node moves5Part2897 moves5Part2904)
/-- Generated certificate helper. -/
noncomputable def moves5Part2906 : MoveTable := (.node moves5Part2890 moves5Part2905)
/-- Generated certificate helper. -/
noncomputable def moves5Part2907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2909 : MoveTable := (.node moves5Part2907 moves5Part2908)
/-- Generated certificate helper. -/
noncomputable def moves5Part2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2912 : MoveTable := (.node moves5Part2910 moves5Part2911)
/-- Generated certificate helper. -/
noncomputable def moves5Part2913 : MoveTable := (.node moves5Part2909 moves5Part2912)
/-- Generated certificate helper. -/
noncomputable def moves5Part2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2916 : MoveTable := (.node moves5Part2914 moves5Part2915)
/-- Generated certificate helper. -/
noncomputable def moves5Part2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2919 : MoveTable := (.node moves5Part2917 moves5Part2918)
/-- Generated certificate helper. -/
noncomputable def moves5Part2920 : MoveTable := (.node moves5Part2916 moves5Part2919)
/-- Generated certificate helper. -/
noncomputable def moves5Part2921 : MoveTable := (.node moves5Part2913 moves5Part2920)
/-- Generated certificate helper. -/
noncomputable def moves5Part2922 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2924 : MoveTable := (.node moves5Part2922 moves5Part2923)
/-- Generated certificate helper. -/
noncomputable def moves5Part2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2927 : MoveTable := (.node moves5Part2925 moves5Part2926)
/-- Generated certificate helper. -/
noncomputable def moves5Part2928 : MoveTable := (.node moves5Part2924 moves5Part2927)
/-- Generated certificate helper. -/
noncomputable def moves5Part2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2931 : MoveTable := (.node moves5Part2929 moves5Part2930)
/-- Generated certificate helper. -/
noncomputable def moves5Part2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2933 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2934 : MoveTable := (.node moves5Part2932 moves5Part2933)
/-- Generated certificate helper. -/
noncomputable def moves5Part2935 : MoveTable := (.node moves5Part2931 moves5Part2934)
/-- Generated certificate helper. -/
noncomputable def moves5Part2936 : MoveTable := (.node moves5Part2928 moves5Part2935)
/-- Generated certificate helper. -/
noncomputable def moves5Part2937 : MoveTable := (.node moves5Part2921 moves5Part2936)
/-- Generated certificate helper. -/
noncomputable def moves5Part2938 : MoveTable := (.node moves5Part2906 moves5Part2937)
/-- Generated certificate helper. -/
noncomputable def moves5Part2939 : MoveTable := (.node moves5Part2875 moves5Part2938)
/-- Generated certificate helper. -/
noncomputable def moves5Part2940 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (-18, 1, -6)), 0xd8,
    0x2a80b, 0, 0x1b8ef1065435d7553009992d143605⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2941 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -18, 6), (-6,
    -6, -17), (-18, 1, 6)), 0xd8, 0x14a58, 0, 0xd1a8380558b1e9712e619670b2a4b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2942 : MoveTable := (.node moves5Part2940 moves5Part2941)
/-- Generated certificate helper. -/
noncomputable def moves5Part2943 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0x6c4a484d164b00aadd660be8e90c47⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2944 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6),
    (-18, -6, -1)), 0xb1, 0x2a0e1, 0, 0x11e43a382f59ab70292c45a13291b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2945 : MoveTable := (.node moves5Part2943 moves5Part2944)
/-- Generated certificate helper. -/
noncomputable def moves5Part2946 : MoveTable := (.node moves5Part2942 moves5Part2945)
/-- Generated certificate helper. -/
noncomputable def moves5Part2947 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2948 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6),
    (-18, 6, -1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2949 : MoveTable := (.node moves5Part2947 moves5Part2948)
/-- Generated certificate helper. -/
noncomputable def moves5Part2950 : MoveTable := (.leaf (⟨3, 4, (1,
    0, 0), ((1, 18, -6), (6, -6, -17), (-18, -1, -6)), 0x8d, 0x1560c, 0,
    0x24e366a0b062920b9aab70de708a92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2951 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2952 : MoveTable := (.node moves5Part2950 moves5Part2951)
/-- Generated certificate helper. -/
noncomputable def moves5Part2953 : MoveTable := (.node moves5Part2949 moves5Part2952)
/-- Generated certificate helper. -/
noncomputable def moves5Part2954 : MoveTable := (.node moves5Part2946 moves5Part2953)
/-- Generated certificate helper. -/
noncomputable def moves5Part2955 : MoveTable := (.leaf (⟨5, 8, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (-6, 1, -18)), 0x27, 0x1ab01, 0,
    0x9aeb1b96874a904b39ed80e4c30440⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2956 : MoveTable := (.leaf (⟨3, 9, (9, 0, 0), ((17, -6, 6), (-6, 1,
    18), (6,
    18, 1)), 0x1b, 0x19aa0, 0, 0x8c458b66773e4c4816881286b56ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2957 : MoveTable := (.node moves5Part2955 moves5Part2956)
/-- Generated certificate helper. -/
noncomputable def moves5Part2958 : MoveTable := (.leaf (⟨3, 9, (9, 0,
    0), ((17, 6, -6), (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0,
    0xa9944bc2d44016963e4e694e398622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2959 : MoveTable := (.leaf (⟨1, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (-6, -1, 18)), 0x27, 0x14e5, 0, 0x4c50b49141ad2a731b1394c17d497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2960 : MoveTable := (.node moves5Part2958 moves5Part2959)
/-- Generated certificate helper. -/
noncomputable def moves5Part2961 : MoveTable := (.node moves5Part2957 moves5Part2960)
/-- Generated certificate helper. -/
noncomputable def moves5Part2962 : MoveTable := (.leaf (⟨7,
    15, (14, 0, 0), ((15, 10, 6), (-10, 6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0,
    0x7deac2491198dd0b0406524eda1562⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2963 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0, 0xb01e8188eb504b1a92933498ebb609⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2964 : MoveTable := (.node moves5Part2962 moves5Part2963)
/-- Generated certificate helper. -/
noncomputable def moves5Part2965 : MoveTable := (.leaf (⟨8, 16,
    (14, 0, 0), ((15, -6, 10), (-10, -15, 6), (6, -10, -15)), 0x63, 0x3529, 0,
    0x510274b872a98a8bc0165cdf463622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2966 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2967 : MoveTable := (.node moves5Part2965 moves5Part2966)
/-- Generated certificate helper. -/
noncomputable def moves5Part2968 : MoveTable := (.node moves5Part2964 moves5Part2967)
/-- Generated certificate helper. -/
noncomputable def moves5Part2969 : MoveTable := (.node moves5Part2961 moves5Part2968)
/-- Generated certificate helper. -/
noncomputable def moves5Part2970 : MoveTable := (.node moves5Part2954 moves5Part2969)
/-- Generated certificate helper. -/
noncomputable def moves5Part2971 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6, 15)), 0x78,
    0x11ac4, 0, 0x6b93281aec99295884aa121603d86f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2972 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 6, 10),
    (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0, 0x2b4495aa873041680dd39323743c95⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2973 : MoveTable := (.node moves5Part2971 moves5Part2972)
/-- Generated certificate helper. -/
noncomputable def moves5Part2974 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (-6, 10, -15)), 0xc9, 0x1832a, 0,
    0x3d14b489a5b00269b870a91e8bc592⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2975 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (6, -15, -10)), 0x4b, 0x1888d, 0, 0x6d0538ad8fb4017418b571e441a921⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2976 : MoveTable := (.node moves5Part2974 moves5Part2975)
/-- Generated certificate helper. -/
noncomputable def moves5Part2977 : MoveTable := (.node moves5Part2973 moves5Part2976)
/-- Generated certificate helper. -/
noncomputable def moves5Part2978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2980 : MoveTable := (.node moves5Part2978 moves5Part2979)
/-- Generated certificate helper. -/
noncomputable def moves5Part2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2983 : MoveTable := (.node moves5Part2981 moves5Part2982)
/-- Generated certificate helper. -/
noncomputable def moves5Part2984 : MoveTable := (.node moves5Part2980 moves5Part2983)
/-- Generated certificate helper. -/
noncomputable def moves5Part2985 : MoveTable := (.node moves5Part2977 moves5Part2984)
/-- Generated certificate helper. -/
noncomputable def moves5Part2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2988 : MoveTable := (.node moves5Part2986 moves5Part2987)
/-- Generated certificate helper. -/
noncomputable def moves5Part2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2991 : MoveTable := (.node moves5Part2989 moves5Part2990)
/-- Generated certificate helper. -/
noncomputable def moves5Part2992 : MoveTable := (.node moves5Part2988 moves5Part2991)
/-- Generated certificate helper. -/
noncomputable def moves5Part2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2994 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2995 : MoveTable := (.node moves5Part2993 moves5Part2994)
/-- Generated certificate helper. -/
noncomputable def moves5Part2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part2998 : MoveTable := (.node moves5Part2996 moves5Part2997)
/-- Generated certificate helper. -/
noncomputable def moves5Part2999 : MoveTable := (.node moves5Part2995 moves5Part2998)
/-- Generated certificate helper. -/
noncomputable def moves5Part3000 : MoveTable := (.node moves5Part2992 moves5Part2999)
/-- Generated certificate helper. -/
noncomputable def moves5Part3001 : MoveTable := (.node moves5Part2985 moves5Part3000)
/-- Generated certificate helper. -/
noncomputable def moves5Part3002 : MoveTable := (.node moves5Part2970 moves5Part3001)
/-- Generated certificate helper. -/
noncomputable def moves5Part3003 : MoveTable := (.leaf (⟨7, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3004 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a,
    0x13131439475bc06215a194073, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3005 : MoveTable := (.node moves5Part3003 moves5Part3004)
/-- Generated certificate helper. -/
noncomputable def moves5Part3006 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3, 18, 14), (6, -13,
    18), (-22, -6, 3)), 0x6c, 0x454b, 0x7c8aa681696050734c50191d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3007 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0),
    ((-3, 6, -22), (18, -13, -6), (14, 18, 3)), 0x6c, 0x140cd, 0x34804985eb6c18941e221954e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3008 : MoveTable := (.node moves5Part3006 moves5Part3007)
/-- Generated certificate helper. -/
noncomputable def moves5Part3009 : MoveTable := (.node moves5Part3005 moves5Part3008)
/-- Generated certificate helper. -/
noncomputable def moves5Part3010 : MoveTable := (.leaf (⟨1, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)), 0x9c,
    0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3011 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 18, 14), (22, -6,
    3),
    (6, 13, -18)), 0x63, 0x1422b, 0x41a0e5a86f224ad9b00788642, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3012 : MoveTable := (.node moves5Part3010 moves5Part3011)
/-- Generated certificate helper. -/
noncomputable def moves5Part3013 : MoveTable := (.leaf (⟨7, 18, (8, 0,
    0), ((3, 14, -18), (6, -18, -13), (22, 3, 6)), 0x2d, 0x1d284, 0x6a26332e493860a609ee04485,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3014 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741,
    0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3015 : MoveTable := (.node moves5Part3013 moves5Part3014)
/-- Generated certificate helper. -/
noncomputable def moves5Part3016 : MoveTable := (.node moves5Part3012 moves5Part3015)
/-- Generated certificate helper. -/
noncomputable def moves5Part3017 : MoveTable := (.node moves5Part3009 moves5Part3016)
/-- Generated certificate helper. -/
noncomputable def moves5Part3018 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -18,
    -6), (-6, 3, -22), (18, 14, -3)), 0x27, 0x282a3, 0x99a51095407a56819e0d13984, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3019 : MoveTable := (.leaf (⟨5,
    15, (16, 0, 0), ((13, -6, 18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5,
    0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3020 : MoveTable := (.node moves5Part3018 moves5Part3019)
/-- Generated certificate helper. -/
noncomputable def moves5Part3021 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, -6, 18), (-6,
    22,
    3), (-18, -3, -14)), 0x1b, 0x23a42, 0x39ed198e85aa69944222c184, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3022 : MoveTable := (.leaf (⟨10, 13, (16, 0,
    0), ((13, 18, 6), (18, -14, 3), (-6, -3, 22)), 0xe4, 0x21558, 0x63c6e124e442d520c660834a6,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3023 : MoveTable := (.node moves5Part3021 moves5Part3022)
/-- Generated certificate helper. -/
noncomputable def moves5Part3024 : MoveTable := (.node moves5Part3020 moves5Part3023)
/-- Generated certificate helper. -/
noncomputable def moves5Part3025 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13, 6, 18), (18, 3,
    -14), (-6, 22, -3)),
    0xd8, 0xca83, 0x488877b1c3429729c0258980d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3026 : MoveTable := (.leaf (⟨5, 8, (16, 0, 0), ((13, 18, -6),
    (-18, 14, 3), (-6, -3, -22)), 0x1b, 0xd423, 0x12c248ccb04a9a871ccf93003, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3027 : MoveTable := (.node moves5Part3025 moves5Part3026)
/-- Generated certificate helper. -/
noncomputable def moves5Part3028 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350,
    0x30d07701af5cd490964c89050, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3029 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3),
    (18, -3, 14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3030 : MoveTable := (.node moves5Part3028 moves5Part3029)
/-- Generated certificate helper. -/
noncomputable def moves5Part3031 : MoveTable := (.node moves5Part3027 moves5Part3030)
/-- Generated certificate helper. -/
noncomputable def moves5Part3032 : MoveTable := (.node moves5Part3024 moves5Part3031)
/-- Generated certificate helper. -/
noncomputable def moves5Part3033 : MoveTable := (.node moves5Part3017 moves5Part3032)
/-- Generated certificate helper. -/
noncomputable def moves5Part3034 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b, 0x2205d,
    0x52de3321d02152d04672608e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3035 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, -22, 6), (18, -6,
    -13),
    (14, 3, 18)), 0x78, 0x22629, 0xcd6f918806b20988d0a3b845, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3036 : MoveTable := (.node moves5Part3034 moves5Part3035)
/-- Generated certificate helper. -/
noncomputable def moves5Part3037 : MoveTable := (.leaf (⟨0, 2, (15, 0,
    0), ((-3, -6, -22), (18, 13, -6), (14, -18, 3)), 0xc6, 0x22ac8, 0x9bc2b30244625b05386588907,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3038 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151,
    0x720ea60a29581e66c8832cc30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3039 : MoveTable := (.node moves5Part3037 moves5Part3038)
/-- Generated certificate helper. -/
noncomputable def moves5Part3040 : MoveTable := (.node moves5Part3036 moves5Part3039)
/-- Generated certificate helper. -/
noncomputable def moves5Part3041 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3, -18, 14),
    (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x59932434733c02a78184115d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3042 : MoveTable := (.leaf (⟨7, 2,
    (15, 0, 0), ((-3, 6, 22), (18, -13, 6), (14, 18, -3)), 0x93, 0x2205d,
    0x585f3248068352c3a05128dca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3043 : MoveTable := (.node moves5Part3041 moves5Part3042)
/-- Generated certificate helper. -/
noncomputable def moves5Part3044 : MoveTable := (.leaf (⟨1, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503, 0x82980094ee43e7120e465a44d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3045 : MoveTable := (.leaf (⟨9, 3, (15, 0,
    0), ((-3, 14, 18), (6, 18, -13), (-22, 3, -6)), 0x78, 0x20a99, 0x352b93d456202710cce9c604,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3046 : MoveTable := (.node moves5Part3044 moves5Part3045)
/-- Generated certificate helper. -/
noncomputable def moves5Part3047 : MoveTable := (.node moves5Part3043 moves5Part3046)
/-- Generated certificate helper. -/
noncomputable def moves5Part3048 : MoveTable := (.node moves5Part3040 moves5Part3047)
/-- Generated certificate helper. -/
noncomputable def moves5Part3049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3051 : MoveTable := (.node moves5Part3049 moves5Part3050)
/-- Generated certificate helper. -/
noncomputable def moves5Part3052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3053 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3054 : MoveTable := (.node moves5Part3052 moves5Part3053)
/-- Generated certificate helper. -/
noncomputable def moves5Part3055 : MoveTable := (.node moves5Part3051 moves5Part3054)
/-- Generated certificate helper. -/
noncomputable def moves5Part3056 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3058 : MoveTable := (.node moves5Part3056 moves5Part3057)
/-- Generated certificate helper. -/
noncomputable def moves5Part3059 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3061 : MoveTable := (.node moves5Part3059 moves5Part3060)
/-- Generated certificate helper. -/
noncomputable def moves5Part3062 : MoveTable := (.node moves5Part3058 moves5Part3061)
/-- Generated certificate helper. -/
noncomputable def moves5Part3063 : MoveTable := (.node moves5Part3055 moves5Part3062)
/-- Generated certificate helper. -/
noncomputable def moves5Part3064 : MoveTable := (.node moves5Part3048 moves5Part3063)
/-- Generated certificate helper. -/
noncomputable def moves5Part3065 : MoveTable := (.node moves5Part3033 moves5Part3064)
/-- Generated certificate helper. -/
noncomputable def moves5Part3066 : MoveTable := (.node moves5Part3002 moves5Part3065)
/-- Generated certificate helper. -/
noncomputable def moves5Part3067 : MoveTable := (.node moves5Part2939 moves5Part3066)
/-- Generated certificate helper. -/
noncomputable def moves5Part3068 : MoveTable := (.node moves5Part2812 moves5Part3067)
/-- Generated certificate helper. -/
noncomputable def moves5Part3069 : MoveTable := (.node moves5Part2557 moves5Part3068)
/-- Generated certificate helper. -/
noncomputable def moves5Part3070 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3072 : MoveTable := (.node moves5Part3070 moves5Part3071)
/-- Generated certificate helper. -/
noncomputable def moves5Part3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3075 : MoveTable := (.node moves5Part3073 moves5Part3074)
/-- Generated certificate helper. -/
noncomputable def moves5Part3076 : MoveTable := (.node moves5Part3072 moves5Part3075)
/-- Generated certificate helper. -/
noncomputable def moves5Part3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3079 : MoveTable := (.node moves5Part3077 moves5Part3078)
/-- Generated certificate helper. -/
noncomputable def moves5Part3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3081 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3082 : MoveTable := (.node moves5Part3080 moves5Part3081)
/-- Generated certificate helper. -/
noncomputable def moves5Part3083 : MoveTable := (.node moves5Part3079 moves5Part3082)
/-- Generated certificate helper. -/
noncomputable def moves5Part3084 : MoveTable := (.node moves5Part3076 moves5Part3083)
/-- Generated certificate helper. -/
noncomputable def moves5Part3085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3087 : MoveTable := (.node moves5Part3085 moves5Part3086)
/-- Generated certificate helper. -/
noncomputable def moves5Part3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3090 : MoveTable := (.node moves5Part3088 moves5Part3089)
/-- Generated certificate helper. -/
noncomputable def moves5Part3091 : MoveTable := (.node moves5Part3087 moves5Part3090)
/-- Generated certificate helper. -/
noncomputable def moves5Part3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3094 : MoveTable := (.node moves5Part3092 moves5Part3093)
/-- Generated certificate helper. -/
noncomputable def moves5Part3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3096 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3097 : MoveTable := (.node moves5Part3095 moves5Part3096)
/-- Generated certificate helper. -/
noncomputable def moves5Part3098 : MoveTable := (.node moves5Part3094 moves5Part3097)
/-- Generated certificate helper. -/
noncomputable def moves5Part3099 : MoveTable := (.node moves5Part3091 moves5Part3098)
/-- Generated certificate helper. -/
noncomputable def moves5Part3100 : MoveTable := (.node moves5Part3084 moves5Part3099)
/-- Generated certificate helper. -/
noncomputable def moves5Part3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3103 : MoveTable := (.node moves5Part3101 moves5Part3102)
/-- Generated certificate helper. -/
noncomputable def moves5Part3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3106 : MoveTable := (.node moves5Part3104 moves5Part3105)
/-- Generated certificate helper. -/
noncomputable def moves5Part3107 : MoveTable := (.node moves5Part3103 moves5Part3106)
/-- Generated certificate helper. -/
noncomputable def moves5Part3108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3110 : MoveTable := (.node moves5Part3108 moves5Part3109)
/-- Generated certificate helper. -/
noncomputable def moves5Part3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3112 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3113 : MoveTable := (.node moves5Part3111 moves5Part3112)
/-- Generated certificate helper. -/
noncomputable def moves5Part3114 : MoveTable := (.node moves5Part3110 moves5Part3113)
/-- Generated certificate helper. -/
noncomputable def moves5Part3115 : MoveTable := (.node moves5Part3107 moves5Part3114)
/-- Generated certificate helper. -/
noncomputable def moves5Part3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3118 : MoveTable := (.node moves5Part3116 moves5Part3117)
/-- Generated certificate helper. -/
noncomputable def moves5Part3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3121 : MoveTable := (.node moves5Part3119 moves5Part3120)
/-- Generated certificate helper. -/
noncomputable def moves5Part3122 : MoveTable := (.node moves5Part3118 moves5Part3121)
/-- Generated certificate helper. -/
noncomputable def moves5Part3123 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3125 : MoveTable := (.node moves5Part3123 moves5Part3124)
/-- Generated certificate helper. -/
noncomputable def moves5Part3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3127 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3128 : MoveTable := (.node moves5Part3126 moves5Part3127)
/-- Generated certificate helper. -/
noncomputable def moves5Part3129 : MoveTable := (.node moves5Part3125 moves5Part3128)
/-- Generated certificate helper. -/
noncomputable def moves5Part3130 : MoveTable := (.node moves5Part3122 moves5Part3129)
/-- Generated certificate helper. -/
noncomputable def moves5Part3131 : MoveTable := (.node moves5Part3115 moves5Part3130)
/-- Generated certificate helper. -/
noncomputable def moves5Part3132 : MoveTable := (.node moves5Part3100 moves5Part3131)
/-- Generated certificate helper. -/
noncomputable def moves5Part3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3135 : MoveTable := (.node moves5Part3133 moves5Part3134)
/-- Generated certificate helper. -/
noncomputable def moves5Part3136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3138 : MoveTable := (.node moves5Part3136 moves5Part3137)
/-- Generated certificate helper. -/
noncomputable def moves5Part3139 : MoveTable := (.node moves5Part3135 moves5Part3138)
/-- Generated certificate helper. -/
noncomputable def moves5Part3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3142 : MoveTable := (.node moves5Part3140 moves5Part3141)
/-- Generated certificate helper. -/
noncomputable def moves5Part3143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3145 : MoveTable := (.node moves5Part3143 moves5Part3144)
/-- Generated certificate helper. -/
noncomputable def moves5Part3146 : MoveTable := (.node moves5Part3142 moves5Part3145)
/-- Generated certificate helper. -/
noncomputable def moves5Part3147 : MoveTable := (.node moves5Part3139 moves5Part3146)
/-- Generated certificate helper. -/
noncomputable def moves5Part3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3150 : MoveTable := (.node moves5Part3148 moves5Part3149)
/-- Generated certificate helper. -/
noncomputable def moves5Part3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3153 : MoveTable := (.node moves5Part3151 moves5Part3152)
/-- Generated certificate helper. -/
noncomputable def moves5Part3154 : MoveTable := (.node moves5Part3150 moves5Part3153)
/-- Generated certificate helper. -/
noncomputable def moves5Part3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3157 : MoveTable := (.node moves5Part3155 moves5Part3156)
/-- Generated certificate helper. -/
noncomputable def moves5Part3158 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3160 : MoveTable := (.node moves5Part3158 moves5Part3159)
/-- Generated certificate helper. -/
noncomputable def moves5Part3161 : MoveTable := (.node moves5Part3157 moves5Part3160)
/-- Generated certificate helper. -/
noncomputable def moves5Part3162 : MoveTable := (.node moves5Part3154 moves5Part3161)
/-- Generated certificate helper. -/
noncomputable def moves5Part3163 : MoveTable := (.node moves5Part3147 moves5Part3162)
/-- Generated certificate helper. -/
noncomputable def moves5Part3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3166 : MoveTable := (.node moves5Part3164 moves5Part3165)
/-- Generated certificate helper. -/
noncomputable def moves5Part3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3168 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3169 : MoveTable := (.node moves5Part3167 moves5Part3168)
/-- Generated certificate helper. -/
noncomputable def moves5Part3170 : MoveTable := (.node moves5Part3166 moves5Part3169)
/-- Generated certificate helper. -/
noncomputable def moves5Part3171 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3173 : MoveTable := (.node moves5Part3171 moves5Part3172)
/-- Generated certificate helper. -/
noncomputable def moves5Part3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3176 : MoveTable := (.node moves5Part3174 moves5Part3175)
/-- Generated certificate helper. -/
noncomputable def moves5Part3177 : MoveTable := (.node moves5Part3173 moves5Part3176)
/-- Generated certificate helper. -/
noncomputable def moves5Part3178 : MoveTable := (.node moves5Part3170 moves5Part3177)
/-- Generated certificate helper. -/
noncomputable def moves5Part3179 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3181 : MoveTable := (.node moves5Part3179 moves5Part3180)
/-- Generated certificate helper. -/
noncomputable def moves5Part3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3183 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3184 : MoveTable := (.node moves5Part3182 moves5Part3183)
/-- Generated certificate helper. -/
noncomputable def moves5Part3185 : MoveTable := (.node moves5Part3181 moves5Part3184)
/-- Generated certificate helper. -/
noncomputable def moves5Part3186 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3188 : MoveTable := (.node moves5Part3186 moves5Part3187)
/-- Generated certificate helper. -/
noncomputable def moves5Part3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3191 : MoveTable := (.node moves5Part3189 moves5Part3190)
/-- Generated certificate helper. -/
noncomputable def moves5Part3192 : MoveTable := (.node moves5Part3188 moves5Part3191)
/-- Generated certificate helper. -/
noncomputable def moves5Part3193 : MoveTable := (.node moves5Part3185 moves5Part3192)
/-- Generated certificate helper. -/
noncomputable def moves5Part3194 : MoveTable := (.node moves5Part3178 moves5Part3193)
/-- Generated certificate helper. -/
noncomputable def moves5Part3195 : MoveTable := (.node moves5Part3163 moves5Part3194)
/-- Generated certificate helper. -/
noncomputable def moves5Part3196 : MoveTable := (.node moves5Part3132 moves5Part3195)
/-- Generated certificate helper. -/
noncomputable def moves5Part3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3198 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3199 : MoveTable := (.node moves5Part3197 moves5Part3198)
/-- Generated certificate helper. -/
noncomputable def moves5Part3200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3202 : MoveTable := (.node moves5Part3200 moves5Part3201)
/-- Generated certificate helper. -/
noncomputable def moves5Part3203 : MoveTable := (.node moves5Part3199 moves5Part3202)
/-- Generated certificate helper. -/
noncomputable def moves5Part3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3205 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3206 : MoveTable := (.node moves5Part3204 moves5Part3205)
/-- Generated certificate helper. -/
noncomputable def moves5Part3207 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3209 : MoveTable := (.node moves5Part3207 moves5Part3208)
/-- Generated certificate helper. -/
noncomputable def moves5Part3210 : MoveTable := (.node moves5Part3206 moves5Part3209)
/-- Generated certificate helper. -/
noncomputable def moves5Part3211 : MoveTable := (.node moves5Part3203 moves5Part3210)
/-- Generated certificate helper. -/
noncomputable def moves5Part3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3214 : MoveTable := (.node moves5Part3212 moves5Part3213)
/-- Generated certificate helper. -/
noncomputable def moves5Part3215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3217 : MoveTable := (.node moves5Part3215 moves5Part3216)
/-- Generated certificate helper. -/
noncomputable def moves5Part3218 : MoveTable := (.node moves5Part3214 moves5Part3217)
/-- Generated certificate helper. -/
noncomputable def moves5Part3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3220 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3221 : MoveTable := (.node moves5Part3219 moves5Part3220)
/-- Generated certificate helper. -/
noncomputable def moves5Part3222 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3224 : MoveTable := (.node moves5Part3222 moves5Part3223)
/-- Generated certificate helper. -/
noncomputable def moves5Part3225 : MoveTable := (.node moves5Part3221 moves5Part3224)
/-- Generated certificate helper. -/
noncomputable def moves5Part3226 : MoveTable := (.node moves5Part3218 moves5Part3225)
/-- Generated certificate helper. -/
noncomputable def moves5Part3227 : MoveTable := (.node moves5Part3211 moves5Part3226)
/-- Generated certificate helper. -/
noncomputable def moves5Part3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3230 : MoveTable := (.node moves5Part3228 moves5Part3229)
/-- Generated certificate helper. -/
noncomputable def moves5Part3231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3233 : MoveTable := (.node moves5Part3231 moves5Part3232)
/-- Generated certificate helper. -/
noncomputable def moves5Part3234 : MoveTable := (.node moves5Part3230 moves5Part3233)
/-- Generated certificate helper. -/
noncomputable def moves5Part3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3237 : MoveTable := (.node moves5Part3235 moves5Part3236)
/-- Generated certificate helper. -/
noncomputable def moves5Part3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3240 : MoveTable := (.node moves5Part3238 moves5Part3239)
/-- Generated certificate helper. -/
noncomputable def moves5Part3241 : MoveTable := (.node moves5Part3237 moves5Part3240)
/-- Generated certificate helper. -/
noncomputable def moves5Part3242 : MoveTable := (.node moves5Part3234 moves5Part3241)
/-- Generated certificate helper. -/
noncomputable def moves5Part3243 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3245 : MoveTable := (.node moves5Part3243 moves5Part3244)
/-- Generated certificate helper. -/
noncomputable def moves5Part3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3248 : MoveTable := (.node moves5Part3246 moves5Part3247)
/-- Generated certificate helper. -/
noncomputable def moves5Part3249 : MoveTable := (.node moves5Part3245 moves5Part3248)
/-- Generated certificate helper. -/
noncomputable def moves5Part3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3252 : MoveTable := (.node moves5Part3250 moves5Part3251)
/-- Generated certificate helper. -/
noncomputable def moves5Part3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3255 : MoveTable := (.node moves5Part3253 moves5Part3254)
/-- Generated certificate helper. -/
noncomputable def moves5Part3256 : MoveTable := (.node moves5Part3252 moves5Part3255)
/-- Generated certificate helper. -/
noncomputable def moves5Part3257 : MoveTable := (.node moves5Part3249 moves5Part3256)
/-- Generated certificate helper. -/
noncomputable def moves5Part3258 : MoveTable := (.node moves5Part3242 moves5Part3257)
/-- Generated certificate helper. -/
noncomputable def moves5Part3259 : MoveTable := (.node moves5Part3227 moves5Part3258)
/-- Generated certificate helper. -/
noncomputable def moves5Part3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3261 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3262 : MoveTable := (.node moves5Part3260 moves5Part3261)
/-- Generated certificate helper. -/
noncomputable def moves5Part3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3265 : MoveTable := (.node moves5Part3263 moves5Part3264)
/-- Generated certificate helper. -/
noncomputable def moves5Part3266 : MoveTable := (.node moves5Part3262 moves5Part3265)
/-- Generated certificate helper. -/
noncomputable def moves5Part3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3268 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3269 : MoveTable := (.node moves5Part3267 moves5Part3268)
/-- Generated certificate helper. -/
noncomputable def moves5Part3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3272 : MoveTable := (.node moves5Part3270 moves5Part3271)
/-- Generated certificate helper. -/
noncomputable def moves5Part3273 : MoveTable := (.node moves5Part3269 moves5Part3272)
/-- Generated certificate helper. -/
noncomputable def moves5Part3274 : MoveTable := (.node moves5Part3266 moves5Part3273)
/-- Generated certificate helper. -/
noncomputable def moves5Part3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3276 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3277 : MoveTable := (.node moves5Part3275 moves5Part3276)
/-- Generated certificate helper. -/
noncomputable def moves5Part3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3280 : MoveTable := (.node moves5Part3278 moves5Part3279)
/-- Generated certificate helper. -/
noncomputable def moves5Part3281 : MoveTable := (.node moves5Part3277 moves5Part3280)
/-- Generated certificate helper. -/
noncomputable def moves5Part3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3284 : MoveTable := (.node moves5Part3282 moves5Part3283)
/-- Generated certificate helper. -/
noncomputable def moves5Part3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3287 : MoveTable := (.node moves5Part3285 moves5Part3286)
/-- Generated certificate helper. -/
noncomputable def moves5Part3288 : MoveTable := (.node moves5Part3284 moves5Part3287)
/-- Generated certificate helper. -/
noncomputable def moves5Part3289 : MoveTable := (.node moves5Part3281 moves5Part3288)
/-- Generated certificate helper. -/
noncomputable def moves5Part3290 : MoveTable := (.node moves5Part3274 moves5Part3289)
/-- Generated certificate helper. -/
noncomputable def moves5Part3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3292 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3293 : MoveTable := (.node moves5Part3291 moves5Part3292)
/-- Generated certificate helper. -/
noncomputable def moves5Part3294 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3296 : MoveTable := (.node moves5Part3294 moves5Part3295)
/-- Generated certificate helper. -/
noncomputable def moves5Part3297 : MoveTable := (.node moves5Part3293 moves5Part3296)
/-- Generated certificate helper. -/
noncomputable def moves5Part3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3299 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3300 : MoveTable := (.node moves5Part3298 moves5Part3299)
/-- Generated certificate helper. -/
noncomputable def moves5Part3301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3303 : MoveTable := (.node moves5Part3301 moves5Part3302)
/-- Generated certificate helper. -/
noncomputable def moves5Part3304 : MoveTable := (.node moves5Part3300 moves5Part3303)
/-- Generated certificate helper. -/
noncomputable def moves5Part3305 : MoveTable := (.node moves5Part3297 moves5Part3304)
/-- Generated certificate helper. -/
noncomputable def moves5Part3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3307 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3308 : MoveTable := (.node moves5Part3306 moves5Part3307)
/-- Generated certificate helper. -/
noncomputable def moves5Part3309 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3311 : MoveTable := (.node moves5Part3309 moves5Part3310)
/-- Generated certificate helper. -/
noncomputable def moves5Part3312 : MoveTable := (.node moves5Part3308 moves5Part3311)
/-- Generated certificate helper. -/
noncomputable def moves5Part3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3314 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3315 : MoveTable := (.node moves5Part3313 moves5Part3314)
/-- Generated certificate helper. -/
noncomputable def moves5Part3316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3318 : MoveTable := (.node moves5Part3316 moves5Part3317)
/-- Generated certificate helper. -/
noncomputable def moves5Part3319 : MoveTable := (.node moves5Part3315 moves5Part3318)
/-- Generated certificate helper. -/
noncomputable def moves5Part3320 : MoveTable := (.node moves5Part3312 moves5Part3319)
/-- Generated certificate helper. -/
noncomputable def moves5Part3321 : MoveTable := (.node moves5Part3305 moves5Part3320)
/-- Generated certificate helper. -/
noncomputable def moves5Part3322 : MoveTable := (.node moves5Part3290 moves5Part3321)
/-- Generated certificate helper. -/
noncomputable def moves5Part3323 : MoveTable := (.node moves5Part3259 moves5Part3322)
/-- Generated certificate helper. -/
noncomputable def moves5Part3324 : MoveTable := (.node moves5Part3196 moves5Part3323)
/-- Generated certificate helper. -/
noncomputable def moves5Part3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3326 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3327 : MoveTable := (.node moves5Part3325 moves5Part3326)
/-- Generated certificate helper. -/
noncomputable def moves5Part3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3330 : MoveTable := (.node moves5Part3328 moves5Part3329)
/-- Generated certificate helper. -/
noncomputable def moves5Part3331 : MoveTable := (.node moves5Part3327 moves5Part3330)
/-- Generated certificate helper. -/
noncomputable def moves5Part3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3334 : MoveTable := (.node moves5Part3332 moves5Part3333)
/-- Generated certificate helper. -/
noncomputable def moves5Part3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3337 : MoveTable := (.node moves5Part3335 moves5Part3336)
/-- Generated certificate helper. -/
noncomputable def moves5Part3338 : MoveTable := (.node moves5Part3334 moves5Part3337)
/-- Generated certificate helper. -/
noncomputable def moves5Part3339 : MoveTable := (.node moves5Part3331 moves5Part3338)
/-- Generated certificate helper. -/
noncomputable def moves5Part3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3342 : MoveTable := (.node moves5Part3340 moves5Part3341)
/-- Generated certificate helper. -/
noncomputable def moves5Part3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3345 : MoveTable := (.node moves5Part3343 moves5Part3344)
/-- Generated certificate helper. -/
noncomputable def moves5Part3346 : MoveTable := (.node moves5Part3342 moves5Part3345)
/-- Generated certificate helper. -/
noncomputable def moves5Part3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3348 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3349 : MoveTable := (.node moves5Part3347 moves5Part3348)
/-- Generated certificate helper. -/
noncomputable def moves5Part3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3352 : MoveTable := (.node moves5Part3350 moves5Part3351)
/-- Generated certificate helper. -/
noncomputable def moves5Part3353 : MoveTable := (.node moves5Part3349 moves5Part3352)
/-- Generated certificate helper. -/
noncomputable def moves5Part3354 : MoveTable := (.node moves5Part3346 moves5Part3353)
/-- Generated certificate helper. -/
noncomputable def moves5Part3355 : MoveTable := (.node moves5Part3339 moves5Part3354)
/-- Generated certificate helper. -/
noncomputable def moves5Part3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3358 : MoveTable := (.node moves5Part3356 moves5Part3357)
/-- Generated certificate helper. -/
noncomputable def moves5Part3359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3361 : MoveTable := (.node moves5Part3359 moves5Part3360)
/-- Generated certificate helper. -/
noncomputable def moves5Part3362 : MoveTable := (.node moves5Part3358 moves5Part3361)
/-- Generated certificate helper. -/
noncomputable def moves5Part3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3364 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3365 : MoveTable := (.node moves5Part3363 moves5Part3364)
/-- Generated certificate helper. -/
noncomputable def moves5Part3366 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3368 : MoveTable := (.node moves5Part3366 moves5Part3367)
/-- Generated certificate helper. -/
noncomputable def moves5Part3369 : MoveTable := (.node moves5Part3365 moves5Part3368)
/-- Generated certificate helper. -/
noncomputable def moves5Part3370 : MoveTable := (.node moves5Part3362 moves5Part3369)
/-- Generated certificate helper. -/
noncomputable def moves5Part3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3373 : MoveTable := (.node moves5Part3371 moves5Part3372)
/-- Generated certificate helper. -/
noncomputable def moves5Part3374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3376 : MoveTable := (.node moves5Part3374 moves5Part3375)
/-- Generated certificate helper. -/
noncomputable def moves5Part3377 : MoveTable := (.node moves5Part3373 moves5Part3376)
/-- Generated certificate helper. -/
noncomputable def moves5Part3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3379 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3380 : MoveTable := (.node moves5Part3378 moves5Part3379)
/-- Generated certificate helper. -/
noncomputable def moves5Part3381 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3383 : MoveTable := (.node moves5Part3381 moves5Part3382)
/-- Generated certificate helper. -/
noncomputable def moves5Part3384 : MoveTable := (.node moves5Part3380 moves5Part3383)
/-- Generated certificate helper. -/
noncomputable def moves5Part3385 : MoveTable := (.node moves5Part3377 moves5Part3384)
/-- Generated certificate helper. -/
noncomputable def moves5Part3386 : MoveTable := (.node moves5Part3370 moves5Part3385)
/-- Generated certificate helper. -/
noncomputable def moves5Part3387 : MoveTable := (.node moves5Part3355 moves5Part3386)
/-- Generated certificate helper. -/
noncomputable def moves5Part3388 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3390 : MoveTable := (.node moves5Part3388 moves5Part3389)
/-- Generated certificate helper. -/
noncomputable def moves5Part3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3393 : MoveTable := (.node moves5Part3391 moves5Part3392)
/-- Generated certificate helper. -/
noncomputable def moves5Part3394 : MoveTable := (.node moves5Part3390 moves5Part3393)
/-- Generated certificate helper. -/
noncomputable def moves5Part3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3397 : MoveTable := (.node moves5Part3395 moves5Part3396)
/-- Generated certificate helper. -/
noncomputable def moves5Part3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3400 : MoveTable := (.node moves5Part3398 moves5Part3399)
/-- Generated certificate helper. -/
noncomputable def moves5Part3401 : MoveTable := (.node moves5Part3397 moves5Part3400)
/-- Generated certificate helper. -/
noncomputable def moves5Part3402 : MoveTable := (.node moves5Part3394 moves5Part3401)
/-- Generated certificate helper. -/
noncomputable def moves5Part3403 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3405 : MoveTable := (.node moves5Part3403 moves5Part3404)
/-- Generated certificate helper. -/
noncomputable def moves5Part3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3408 : MoveTable := (.node moves5Part3406 moves5Part3407)
/-- Generated certificate helper. -/
noncomputable def moves5Part3409 : MoveTable := (.node moves5Part3405 moves5Part3408)
/-- Generated certificate helper. -/
noncomputable def moves5Part3410 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3412 : MoveTable := (.node moves5Part3410 moves5Part3411)
/-- Generated certificate helper. -/
noncomputable def moves5Part3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3415 : MoveTable := (.node moves5Part3413 moves5Part3414)
/-- Generated certificate helper. -/
noncomputable def moves5Part3416 : MoveTable := (.node moves5Part3412 moves5Part3415)
/-- Generated certificate helper. -/
noncomputable def moves5Part3417 : MoveTable := (.node moves5Part3409 moves5Part3416)
/-- Generated certificate helper. -/
noncomputable def moves5Part3418 : MoveTable := (.node moves5Part3402 moves5Part3417)
/-- Generated certificate helper. -/
noncomputable def moves5Part3419 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3421 : MoveTable := (.node moves5Part3419 moves5Part3420)
/-- Generated certificate helper. -/
noncomputable def moves5Part3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3424 : MoveTable := (.node moves5Part3422 moves5Part3423)
/-- Generated certificate helper. -/
noncomputable def moves5Part3425 : MoveTable := (.node moves5Part3421 moves5Part3424)
/-- Generated certificate helper. -/
noncomputable def moves5Part3426 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3428 : MoveTable := (.node moves5Part3426 moves5Part3427)
/-- Generated certificate helper. -/
noncomputable def moves5Part3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3430 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3431 : MoveTable := (.node moves5Part3429 moves5Part3430)
/-- Generated certificate helper. -/
noncomputable def moves5Part3432 : MoveTable := (.node moves5Part3428 moves5Part3431)
/-- Generated certificate helper. -/
noncomputable def moves5Part3433 : MoveTable := (.node moves5Part3425 moves5Part3432)
/-- Generated certificate helper. -/
noncomputable def moves5Part3434 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3436 : MoveTable := (.node moves5Part3434 moves5Part3435)
/-- Generated certificate helper. -/
noncomputable def moves5Part3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3439 : MoveTable := (.node moves5Part3437 moves5Part3438)
/-- Generated certificate helper. -/
noncomputable def moves5Part3440 : MoveTable := (.node moves5Part3436 moves5Part3439)
/-- Generated certificate helper. -/
noncomputable def moves5Part3441 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3443 : MoveTable := (.node moves5Part3441 moves5Part3442)
/-- Generated certificate helper. -/
noncomputable def moves5Part3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3445 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3446 : MoveTable := (.node moves5Part3444 moves5Part3445)
/-- Generated certificate helper. -/
noncomputable def moves5Part3447 : MoveTable := (.node moves5Part3443 moves5Part3446)
/-- Generated certificate helper. -/
noncomputable def moves5Part3448 : MoveTable := (.node moves5Part3440 moves5Part3447)
/-- Generated certificate helper. -/
noncomputable def moves5Part3449 : MoveTable := (.node moves5Part3433 moves5Part3448)
/-- Generated certificate helper. -/
noncomputable def moves5Part3450 : MoveTable := (.node moves5Part3418 moves5Part3449)
/-- Generated certificate helper. -/
noncomputable def moves5Part3451 : MoveTable := (.node moves5Part3387 moves5Part3450)
/-- Generated certificate helper. -/
noncomputable def moves5Part3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3454 : MoveTable := (.node moves5Part3452 moves5Part3453)
/-- Generated certificate helper. -/
noncomputable def moves5Part3455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3457 : MoveTable := (.node moves5Part3455 moves5Part3456)
/-- Generated certificate helper. -/
noncomputable def moves5Part3458 : MoveTable := (.node moves5Part3454 moves5Part3457)
/-- Generated certificate helper. -/
noncomputable def moves5Part3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3460 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3461 : MoveTable := (.node moves5Part3459 moves5Part3460)
/-- Generated certificate helper. -/
noncomputable def moves5Part3462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3464 : MoveTable := (.node moves5Part3462 moves5Part3463)
/-- Generated certificate helper. -/
noncomputable def moves5Part3465 : MoveTable := (.node moves5Part3461 moves5Part3464)
/-- Generated certificate helper. -/
noncomputable def moves5Part3466 : MoveTable := (.node moves5Part3458 moves5Part3465)
/-- Generated certificate helper. -/
noncomputable def moves5Part3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3469 : MoveTable := (.node moves5Part3467 moves5Part3468)
/-- Generated certificate helper. -/
noncomputable def moves5Part3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3472 : MoveTable := (.node moves5Part3470 moves5Part3471)
/-- Generated certificate helper. -/
noncomputable def moves5Part3473 : MoveTable := (.node moves5Part3469 moves5Part3472)
/-- Generated certificate helper. -/
noncomputable def moves5Part3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3476 : MoveTable := (.node moves5Part3474 moves5Part3475)
/-- Generated certificate helper. -/
noncomputable def moves5Part3477 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3479 : MoveTable := (.node moves5Part3477 moves5Part3478)
/-- Generated certificate helper. -/
noncomputable def moves5Part3480 : MoveTable := (.node moves5Part3476 moves5Part3479)
/-- Generated certificate helper. -/
noncomputable def moves5Part3481 : MoveTable := (.node moves5Part3473 moves5Part3480)
/-- Generated certificate helper. -/
noncomputable def moves5Part3482 : MoveTable := (.node moves5Part3466 moves5Part3481)
/-- Generated certificate helper. -/
noncomputable def moves5Part3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3485 : MoveTable := (.node moves5Part3483 moves5Part3484)
/-- Generated certificate helper. -/
noncomputable def moves5Part3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3487 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3488 : MoveTable := (.node moves5Part3486 moves5Part3487)
/-- Generated certificate helper. -/
noncomputable def moves5Part3489 : MoveTable := (.node moves5Part3485 moves5Part3488)
/-- Generated certificate helper. -/
noncomputable def moves5Part3490 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3492 : MoveTable := (.node moves5Part3490 moves5Part3491)
/-- Generated certificate helper. -/
noncomputable def moves5Part3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3495 : MoveTable := (.node moves5Part3493 moves5Part3494)
/-- Generated certificate helper. -/
noncomputable def moves5Part3496 : MoveTable := (.node moves5Part3492 moves5Part3495)
/-- Generated certificate helper. -/
noncomputable def moves5Part3497 : MoveTable := (.node moves5Part3489 moves5Part3496)
/-- Generated certificate helper. -/
noncomputable def moves5Part3498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3500 : MoveTable := (.node moves5Part3498 moves5Part3499)
/-- Generated certificate helper. -/
noncomputable def moves5Part3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3502 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3503 : MoveTable := (.node moves5Part3501 moves5Part3502)
/-- Generated certificate helper. -/
noncomputable def moves5Part3504 : MoveTable := (.node moves5Part3500 moves5Part3503)
/-- Generated certificate helper. -/
noncomputable def moves5Part3505 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3507 : MoveTable := (.node moves5Part3505 moves5Part3506)
/-- Generated certificate helper. -/
noncomputable def moves5Part3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3510 : MoveTable := (.node moves5Part3508 moves5Part3509)
/-- Generated certificate helper. -/
noncomputable def moves5Part3511 : MoveTable := (.node moves5Part3507 moves5Part3510)
/-- Generated certificate helper. -/
noncomputable def moves5Part3512 : MoveTable := (.node moves5Part3504 moves5Part3511)
/-- Generated certificate helper. -/
noncomputable def moves5Part3513 : MoveTable := (.node moves5Part3497 moves5Part3512)
/-- Generated certificate helper. -/
noncomputable def moves5Part3514 : MoveTable := (.node moves5Part3482 moves5Part3513)
/-- Generated certificate helper. -/
noncomputable def moves5Part3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3516 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3517 : MoveTable := (.node moves5Part3515 moves5Part3516)
/-- Generated certificate helper. -/
noncomputable def moves5Part3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3520 : MoveTable := (.node moves5Part3518 moves5Part3519)
/-- Generated certificate helper. -/
noncomputable def moves5Part3521 : MoveTable := (.node moves5Part3517 moves5Part3520)
/-- Generated certificate helper. -/
noncomputable def moves5Part3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3523 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3524 : MoveTable := (.node moves5Part3522 moves5Part3523)
/-- Generated certificate helper. -/
noncomputable def moves5Part3525 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3527 : MoveTable := (.node moves5Part3525 moves5Part3526)
/-- Generated certificate helper. -/
noncomputable def moves5Part3528 : MoveTable := (.node moves5Part3524 moves5Part3527)
/-- Generated certificate helper. -/
noncomputable def moves5Part3529 : MoveTable := (.node moves5Part3521 moves5Part3528)
/-- Generated certificate helper. -/
noncomputable def moves5Part3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3532 : MoveTable := (.node moves5Part3530 moves5Part3531)
/-- Generated certificate helper. -/
noncomputable def moves5Part3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3535 : MoveTable := (.node moves5Part3533 moves5Part3534)
/-- Generated certificate helper. -/
noncomputable def moves5Part3536 : MoveTable := (.node moves5Part3532 moves5Part3535)
/-- Generated certificate helper. -/
noncomputable def moves5Part3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3538 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3539 : MoveTable := (.node moves5Part3537 moves5Part3538)
/-- Generated certificate helper. -/
noncomputable def moves5Part3540 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3542 : MoveTable := (.node moves5Part3540 moves5Part3541)
/-- Generated certificate helper. -/
noncomputable def moves5Part3543 : MoveTable := (.node moves5Part3539 moves5Part3542)
/-- Generated certificate helper. -/
noncomputable def moves5Part3544 : MoveTable := (.node moves5Part3536 moves5Part3543)
/-- Generated certificate helper. -/
noncomputable def moves5Part3545 : MoveTable := (.node moves5Part3529 moves5Part3544)
/-- Generated certificate helper. -/
noncomputable def moves5Part3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3547 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3548 : MoveTable := (.node moves5Part3546 moves5Part3547)
/-- Generated certificate helper. -/
noncomputable def moves5Part3549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3551 : MoveTable := (.node moves5Part3549 moves5Part3550)
/-- Generated certificate helper. -/
noncomputable def moves5Part3552 : MoveTable := (.node moves5Part3548 moves5Part3551)
/-- Generated certificate helper. -/
noncomputable def moves5Part3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3555 : MoveTable := (.node moves5Part3553 moves5Part3554)
/-- Generated certificate helper. -/
noncomputable def moves5Part3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3558 : MoveTable := (.node moves5Part3556 moves5Part3557)
/-- Generated certificate helper. -/
noncomputable def moves5Part3559 : MoveTable := (.node moves5Part3555 moves5Part3558)
/-- Generated certificate helper. -/
noncomputable def moves5Part3560 : MoveTable := (.node moves5Part3552 moves5Part3559)
/-- Generated certificate helper. -/
noncomputable def moves5Part3561 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3562 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3563 : MoveTable := (.node moves5Part3561 moves5Part3562)
/-- Generated certificate helper. -/
noncomputable def moves5Part3564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3566 : MoveTable := (.node moves5Part3564 moves5Part3565)
/-- Generated certificate helper. -/
noncomputable def moves5Part3567 : MoveTable := (.node moves5Part3563 moves5Part3566)
/-- Generated certificate helper. -/
noncomputable def moves5Part3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3570 : MoveTable := (.node moves5Part3568 moves5Part3569)
/-- Generated certificate helper. -/
noncomputable def moves5Part3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3573 : MoveTable := (.node moves5Part3571 moves5Part3572)
/-- Generated certificate helper. -/
noncomputable def moves5Part3574 : MoveTable := (.node moves5Part3570 moves5Part3573)
/-- Generated certificate helper. -/
noncomputable def moves5Part3575 : MoveTable := (.node moves5Part3567 moves5Part3574)
/-- Generated certificate helper. -/
noncomputable def moves5Part3576 : MoveTable := (.node moves5Part3560 moves5Part3575)
/-- Generated certificate helper. -/
noncomputable def moves5Part3577 : MoveTable := (.node moves5Part3545 moves5Part3576)
/-- Generated certificate helper. -/
noncomputable def moves5Part3578 : MoveTable := (.node moves5Part3514 moves5Part3577)
/-- Generated certificate helper. -/
noncomputable def moves5Part3579 : MoveTable := (.node moves5Part3451 moves5Part3578)
/-- Generated certificate helper. -/
noncomputable def moves5Part3580 : MoveTable := (.node moves5Part3324 moves5Part3579)
/-- Generated certificate helper. -/
noncomputable def moves5Part3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3583 : MoveTable := (.node moves5Part3581 moves5Part3582)
/-- Generated certificate helper. -/
noncomputable def moves5Part3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3586 : MoveTable := (.node moves5Part3584 moves5Part3585)
/-- Generated certificate helper. -/
noncomputable def moves5Part3587 : MoveTable := (.node moves5Part3583 moves5Part3586)
/-- Generated certificate helper. -/
noncomputable def moves5Part3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3590 : MoveTable := (.node moves5Part3588 moves5Part3589)
/-- Generated certificate helper. -/
noncomputable def moves5Part3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3593 : MoveTable := (.node moves5Part3591 moves5Part3592)
/-- Generated certificate helper. -/
noncomputable def moves5Part3594 : MoveTable := (.node moves5Part3590 moves5Part3593)
/-- Generated certificate helper. -/
noncomputable def moves5Part3595 : MoveTable := (.node moves5Part3587 moves5Part3594)
/-- Generated certificate helper. -/
noncomputable def moves5Part3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3598 : MoveTable := (.node moves5Part3596 moves5Part3597)
/-- Generated certificate helper. -/
noncomputable def moves5Part3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3600 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3601 : MoveTable := (.node moves5Part3599 moves5Part3600)
/-- Generated certificate helper. -/
noncomputable def moves5Part3602 : MoveTable := (.node moves5Part3598 moves5Part3601)
/-- Generated certificate helper. -/
noncomputable def moves5Part3603 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3605 : MoveTable := (.node moves5Part3603 moves5Part3604)
/-- Generated certificate helper. -/
noncomputable def moves5Part3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3608 : MoveTable := (.node moves5Part3606 moves5Part3607)
/-- Generated certificate helper. -/
noncomputable def moves5Part3609 : MoveTable := (.node moves5Part3605 moves5Part3608)
/-- Generated certificate helper. -/
noncomputable def moves5Part3610 : MoveTable := (.node moves5Part3602 moves5Part3609)
/-- Generated certificate helper. -/
noncomputable def moves5Part3611 : MoveTable := (.node moves5Part3595 moves5Part3610)
/-- Generated certificate helper. -/
noncomputable def moves5Part3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3614 : MoveTable := (.node moves5Part3612 moves5Part3613)
/-- Generated certificate helper. -/
noncomputable def moves5Part3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3617 : MoveTable := (.node moves5Part3615 moves5Part3616)
/-- Generated certificate helper. -/
noncomputable def moves5Part3618 : MoveTable := (.node moves5Part3614 moves5Part3617)
/-- Generated certificate helper. -/
noncomputable def moves5Part3619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3621 : MoveTable := (.node moves5Part3619 moves5Part3620)
/-- Generated certificate helper. -/
noncomputable def moves5Part3622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3624 : MoveTable := (.node moves5Part3622 moves5Part3623)
/-- Generated certificate helper. -/
noncomputable def moves5Part3625 : MoveTable := (.node moves5Part3621 moves5Part3624)
/-- Generated certificate helper. -/
noncomputable def moves5Part3626 : MoveTable := (.node moves5Part3618 moves5Part3625)
/-- Generated certificate helper. -/
noncomputable def moves5Part3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3629 : MoveTable := (.node moves5Part3627 moves5Part3628)
/-- Generated certificate helper. -/
noncomputable def moves5Part3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3631 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3632 : MoveTable := (.node moves5Part3630 moves5Part3631)
/-- Generated certificate helper. -/
noncomputable def moves5Part3633 : MoveTable := (.node moves5Part3629 moves5Part3632)
/-- Generated certificate helper. -/
noncomputable def moves5Part3634 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3636 : MoveTable := (.node moves5Part3634 moves5Part3635)
/-- Generated certificate helper. -/
noncomputable def moves5Part3637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3639 : MoveTable := (.node moves5Part3637 moves5Part3638)
/-- Generated certificate helper. -/
noncomputable def moves5Part3640 : MoveTable := (.node moves5Part3636 moves5Part3639)
/-- Generated certificate helper. -/
noncomputable def moves5Part3641 : MoveTable := (.node moves5Part3633 moves5Part3640)
/-- Generated certificate helper. -/
noncomputable def moves5Part3642 : MoveTable := (.node moves5Part3626 moves5Part3641)
/-- Generated certificate helper. -/
noncomputable def moves5Part3643 : MoveTable := (.node moves5Part3611 moves5Part3642)
/-- Generated certificate helper. -/
noncomputable def moves5Part3644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3646 : MoveTable := (.node moves5Part3644 moves5Part3645)
/-- Generated certificate helper. -/
noncomputable def moves5Part3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3649 : MoveTable := (.node moves5Part3647 moves5Part3648)
/-- Generated certificate helper. -/
noncomputable def moves5Part3650 : MoveTable := (.node moves5Part3646 moves5Part3649)
/-- Generated certificate helper. -/
noncomputable def moves5Part3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3652 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3653 : MoveTable := (.node moves5Part3651 moves5Part3652)
/-- Generated certificate helper. -/
noncomputable def moves5Part3654 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3656 : MoveTable := (.node moves5Part3654 moves5Part3655)
/-- Generated certificate helper. -/
noncomputable def moves5Part3657 : MoveTable := (.node moves5Part3653 moves5Part3656)
/-- Generated certificate helper. -/
noncomputable def moves5Part3658 : MoveTable := (.node moves5Part3650 moves5Part3657)
/-- Generated certificate helper. -/
noncomputable def moves5Part3659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3661 : MoveTable := (.node moves5Part3659 moves5Part3660)
/-- Generated certificate helper. -/
noncomputable def moves5Part3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3664 : MoveTable := (.node moves5Part3662 moves5Part3663)
/-- Generated certificate helper. -/
noncomputable def moves5Part3665 : MoveTable := (.node moves5Part3661 moves5Part3664)
/-- Generated certificate helper. -/
noncomputable def moves5Part3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3667 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3668 : MoveTable := (.node moves5Part3666 moves5Part3667)
/-- Generated certificate helper. -/
noncomputable def moves5Part3669 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3671 : MoveTable := (.node moves5Part3669 moves5Part3670)
/-- Generated certificate helper. -/
noncomputable def moves5Part3672 : MoveTable := (.node moves5Part3668 moves5Part3671)
/-- Generated certificate helper. -/
noncomputable def moves5Part3673 : MoveTable := (.node moves5Part3665 moves5Part3672)
/-- Generated certificate helper. -/
noncomputable def moves5Part3674 : MoveTable := (.node moves5Part3658 moves5Part3673)
/-- Generated certificate helper. -/
noncomputable def moves5Part3675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3677 : MoveTable := (.node moves5Part3675 moves5Part3676)
/-- Generated certificate helper. -/
noncomputable def moves5Part3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3680 : MoveTable := (.node moves5Part3678 moves5Part3679)
/-- Generated certificate helper. -/
noncomputable def moves5Part3681 : MoveTable := (.node moves5Part3677 moves5Part3680)
/-- Generated certificate helper. -/
noncomputable def moves5Part3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3684 : MoveTable := (.node moves5Part3682 moves5Part3683)
/-- Generated certificate helper. -/
noncomputable def moves5Part3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3686 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3687 : MoveTable := (.node moves5Part3685 moves5Part3686)
/-- Generated certificate helper. -/
noncomputable def moves5Part3688 : MoveTable := (.node moves5Part3684 moves5Part3687)
/-- Generated certificate helper. -/
noncomputable def moves5Part3689 : MoveTable := (.node moves5Part3681 moves5Part3688)
/-- Generated certificate helper. -/
noncomputable def moves5Part3690 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3692 : MoveTable := (.node moves5Part3690 moves5Part3691)
/-- Generated certificate helper. -/
noncomputable def moves5Part3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3695 : MoveTable := (.node moves5Part3693 moves5Part3694)
/-- Generated certificate helper. -/
noncomputable def moves5Part3696 : MoveTable := (.node moves5Part3692 moves5Part3695)
/-- Generated certificate helper. -/
noncomputable def moves5Part3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3699 : MoveTable := (.node moves5Part3697 moves5Part3698)
/-- Generated certificate helper. -/
noncomputable def moves5Part3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3701 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3702 : MoveTable := (.node moves5Part3700 moves5Part3701)
/-- Generated certificate helper. -/
noncomputable def moves5Part3703 : MoveTable := (.node moves5Part3699 moves5Part3702)
/-- Generated certificate helper. -/
noncomputable def moves5Part3704 : MoveTable := (.node moves5Part3696 moves5Part3703)
/-- Generated certificate helper. -/
noncomputable def moves5Part3705 : MoveTable := (.node moves5Part3689 moves5Part3704)
/-- Generated certificate helper. -/
noncomputable def moves5Part3706 : MoveTable := (.node moves5Part3674 moves5Part3705)
/-- Generated certificate helper. -/
noncomputable def moves5Part3707 : MoveTable := (.node moves5Part3643 moves5Part3706)
/-- Generated certificate helper. -/
noncomputable def moves5Part3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3709 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3710 : MoveTable := (.node moves5Part3708 moves5Part3709)
/-- Generated certificate helper. -/
noncomputable def moves5Part3711 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3713 : MoveTable := (.node moves5Part3711 moves5Part3712)
/-- Generated certificate helper. -/
noncomputable def moves5Part3714 : MoveTable := (.node moves5Part3710 moves5Part3713)
/-- Generated certificate helper. -/
noncomputable def moves5Part3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3717 : MoveTable := (.node moves5Part3715 moves5Part3716)
/-- Generated certificate helper. -/
noncomputable def moves5Part3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3720 : MoveTable := (.node moves5Part3718 moves5Part3719)
/-- Generated certificate helper. -/
noncomputable def moves5Part3721 : MoveTable := (.node moves5Part3717 moves5Part3720)
/-- Generated certificate helper. -/
noncomputable def moves5Part3722 : MoveTable := (.node moves5Part3714 moves5Part3721)
/-- Generated certificate helper. -/
noncomputable def moves5Part3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3724 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3725 : MoveTable := (.node moves5Part3723 moves5Part3724)
/-- Generated certificate helper. -/
noncomputable def moves5Part3726 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3728 : MoveTable := (.node moves5Part3726 moves5Part3727)
/-- Generated certificate helper. -/
noncomputable def moves5Part3729 : MoveTable := (.node moves5Part3725 moves5Part3728)
/-- Generated certificate helper. -/
noncomputable def moves5Part3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3732 : MoveTable := (.node moves5Part3730 moves5Part3731)
/-- Generated certificate helper. -/
noncomputable def moves5Part3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3735 : MoveTable := (.node moves5Part3733 moves5Part3734)
/-- Generated certificate helper. -/
noncomputable def moves5Part3736 : MoveTable := (.node moves5Part3732 moves5Part3735)
/-- Generated certificate helper. -/
noncomputable def moves5Part3737 : MoveTable := (.node moves5Part3729 moves5Part3736)
/-- Generated certificate helper. -/
noncomputable def moves5Part3738 : MoveTable := (.node moves5Part3722 moves5Part3737)
/-- Generated certificate helper. -/
noncomputable def moves5Part3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3741 : MoveTable := (.node moves5Part3739 moves5Part3740)
/-- Generated certificate helper. -/
noncomputable def moves5Part3742 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3744 : MoveTable := (.node moves5Part3742 moves5Part3743)
/-- Generated certificate helper. -/
noncomputable def moves5Part3745 : MoveTable := (.node moves5Part3741 moves5Part3744)
/-- Generated certificate helper. -/
noncomputable def moves5Part3746 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3748 : MoveTable := (.node moves5Part3746 moves5Part3747)
/-- Generated certificate helper. -/
noncomputable def moves5Part3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3751 : MoveTable := (.node moves5Part3749 moves5Part3750)
/-- Generated certificate helper. -/
noncomputable def moves5Part3752 : MoveTable := (.node moves5Part3748 moves5Part3751)
/-- Generated certificate helper. -/
noncomputable def moves5Part3753 : MoveTable := (.node moves5Part3745 moves5Part3752)
/-- Generated certificate helper. -/
noncomputable def moves5Part3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3756 : MoveTable := (.node moves5Part3754 moves5Part3755)
/-- Generated certificate helper. -/
noncomputable def moves5Part3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3759 : MoveTable := (.node moves5Part3757 moves5Part3758)
/-- Generated certificate helper. -/
noncomputable def moves5Part3760 : MoveTable := (.node moves5Part3756 moves5Part3759)
/-- Generated certificate helper. -/
noncomputable def moves5Part3761 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3763 : MoveTable := (.node moves5Part3761 moves5Part3762)
/-- Generated certificate helper. -/
noncomputable def moves5Part3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3766 : MoveTable := (.node moves5Part3764 moves5Part3765)
/-- Generated certificate helper. -/
noncomputable def moves5Part3767 : MoveTable := (.node moves5Part3763 moves5Part3766)
/-- Generated certificate helper. -/
noncomputable def moves5Part3768 : MoveTable := (.node moves5Part3760 moves5Part3767)
/-- Generated certificate helper. -/
noncomputable def moves5Part3769 : MoveTable := (.node moves5Part3753 moves5Part3768)
/-- Generated certificate helper. -/
noncomputable def moves5Part3770 : MoveTable := (.node moves5Part3738 moves5Part3769)
/-- Generated certificate helper. -/
noncomputable def moves5Part3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3773 : MoveTable := (.node moves5Part3771 moves5Part3772)
/-- Generated certificate helper. -/
noncomputable def moves5Part3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3776 : MoveTable := (.node moves5Part3774 moves5Part3775)
/-- Generated certificate helper. -/
noncomputable def moves5Part3777 : MoveTable := (.node moves5Part3773 moves5Part3776)
/-- Generated certificate helper. -/
noncomputable def moves5Part3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3779 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3780 : MoveTable := (.node moves5Part3778 moves5Part3779)
/-- Generated certificate helper. -/
noncomputable def moves5Part3781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3783 : MoveTable := (.node moves5Part3781 moves5Part3782)
/-- Generated certificate helper. -/
noncomputable def moves5Part3784 : MoveTable := (.node moves5Part3780 moves5Part3783)
/-- Generated certificate helper. -/
noncomputable def moves5Part3785 : MoveTable := (.node moves5Part3777 moves5Part3784)
/-- Generated certificate helper. -/
noncomputable def moves5Part3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3788 : MoveTable := (.node moves5Part3786 moves5Part3787)
/-- Generated certificate helper. -/
noncomputable def moves5Part3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3791 : MoveTable := (.node moves5Part3789 moves5Part3790)
/-- Generated certificate helper. -/
noncomputable def moves5Part3792 : MoveTable := (.node moves5Part3788 moves5Part3791)
/-- Generated certificate helper. -/
noncomputable def moves5Part3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3794 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3795 : MoveTable := (.node moves5Part3793 moves5Part3794)
/-- Generated certificate helper. -/
noncomputable def moves5Part3796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3798 : MoveTable := (.node moves5Part3796 moves5Part3797)
/-- Generated certificate helper. -/
noncomputable def moves5Part3799 : MoveTable := (.node moves5Part3795 moves5Part3798)
/-- Generated certificate helper. -/
noncomputable def moves5Part3800 : MoveTable := (.node moves5Part3792 moves5Part3799)
/-- Generated certificate helper. -/
noncomputable def moves5Part3801 : MoveTable := (.node moves5Part3785 moves5Part3800)
/-- Generated certificate helper. -/
noncomputable def moves5Part3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3804 : MoveTable := (.node moves5Part3802 moves5Part3803)
/-- Generated certificate helper. -/
noncomputable def moves5Part3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3807 : MoveTable := (.node moves5Part3805 moves5Part3806)
/-- Generated certificate helper. -/
noncomputable def moves5Part3808 : MoveTable := (.node moves5Part3804 moves5Part3807)
/-- Generated certificate helper. -/
noncomputable def moves5Part3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3810 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3811 : MoveTable := (.node moves5Part3809 moves5Part3810)
/-- Generated certificate helper. -/
noncomputable def moves5Part3812 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3814 : MoveTable := (.node moves5Part3812 moves5Part3813)
/-- Generated certificate helper. -/
noncomputable def moves5Part3815 : MoveTable := (.node moves5Part3811 moves5Part3814)
/-- Generated certificate helper. -/
noncomputable def moves5Part3816 : MoveTable := (.node moves5Part3808 moves5Part3815)
/-- Generated certificate helper. -/
noncomputable def moves5Part3817 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3819 : MoveTable := (.node moves5Part3817 moves5Part3818)
/-- Generated certificate helper. -/
noncomputable def moves5Part3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3822 : MoveTable := (.node moves5Part3820 moves5Part3821)
/-- Generated certificate helper. -/
noncomputable def moves5Part3823 : MoveTable := (.node moves5Part3819 moves5Part3822)
/-- Generated certificate helper. -/
noncomputable def moves5Part3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3825 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3826 : MoveTable := (.node moves5Part3824 moves5Part3825)
/-- Generated certificate helper. -/
noncomputable def moves5Part3827 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3829 : MoveTable := (.node moves5Part3827 moves5Part3828)
/-- Generated certificate helper. -/
noncomputable def moves5Part3830 : MoveTable := (.node moves5Part3826 moves5Part3829)
/-- Generated certificate helper. -/
noncomputable def moves5Part3831 : MoveTable := (.node moves5Part3823 moves5Part3830)
/-- Generated certificate helper. -/
noncomputable def moves5Part3832 : MoveTable := (.node moves5Part3816 moves5Part3831)
/-- Generated certificate helper. -/
noncomputable def moves5Part3833 : MoveTable := (.node moves5Part3801 moves5Part3832)
/-- Generated certificate helper. -/
noncomputable def moves5Part3834 : MoveTable := (.node moves5Part3770 moves5Part3833)
/-- Generated certificate helper. -/
noncomputable def moves5Part3835 : MoveTable := (.node moves5Part3707 moves5Part3834)
/-- Generated certificate helper. -/
noncomputable def moves5Part3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3837 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3838 : MoveTable := (.node moves5Part3836 moves5Part3837)
/-- Generated certificate helper. -/
noncomputable def moves5Part3839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3841 : MoveTable := (.node moves5Part3839 moves5Part3840)
/-- Generated certificate helper. -/
noncomputable def moves5Part3842 : MoveTable := (.node moves5Part3838 moves5Part3841)
/-- Generated certificate helper. -/
noncomputable def moves5Part3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3845 : MoveTable := (.node moves5Part3843 moves5Part3844)
/-- Generated certificate helper. -/
noncomputable def moves5Part3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3848 : MoveTable := (.node moves5Part3846 moves5Part3847)
/-- Generated certificate helper. -/
noncomputable def moves5Part3849 : MoveTable := (.node moves5Part3845 moves5Part3848)
/-- Generated certificate helper. -/
noncomputable def moves5Part3850 : MoveTable := (.node moves5Part3842 moves5Part3849)
/-- Generated certificate helper. -/
noncomputable def moves5Part3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3852 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3853 : MoveTable := (.node moves5Part3851 moves5Part3852)
/-- Generated certificate helper. -/
noncomputable def moves5Part3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3856 : MoveTable := (.node moves5Part3854 moves5Part3855)
/-- Generated certificate helper. -/
noncomputable def moves5Part3857 : MoveTable := (.node moves5Part3853 moves5Part3856)
/-- Generated certificate helper. -/
noncomputable def moves5Part3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3860 : MoveTable := (.node moves5Part3858 moves5Part3859)
/-- Generated certificate helper. -/
noncomputable def moves5Part3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3863 : MoveTable := (.node moves5Part3861 moves5Part3862)
/-- Generated certificate helper. -/
noncomputable def moves5Part3864 : MoveTable := (.node moves5Part3860 moves5Part3863)
/-- Generated certificate helper. -/
noncomputable def moves5Part3865 : MoveTable := (.node moves5Part3857 moves5Part3864)
/-- Generated certificate helper. -/
noncomputable def moves5Part3866 : MoveTable := (.node moves5Part3850 moves5Part3865)
/-- Generated certificate helper. -/
noncomputable def moves5Part3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3868 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3869 : MoveTable := (.node moves5Part3867 moves5Part3868)
/-- Generated certificate helper. -/
noncomputable def moves5Part3870 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3872 : MoveTable := (.node moves5Part3870 moves5Part3871)
/-- Generated certificate helper. -/
noncomputable def moves5Part3873 : MoveTable := (.node moves5Part3869 moves5Part3872)
/-- Generated certificate helper. -/
noncomputable def moves5Part3874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3876 : MoveTable := (.node moves5Part3874 moves5Part3875)
/-- Generated certificate helper. -/
noncomputable def moves5Part3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3879 : MoveTable := (.node moves5Part3877 moves5Part3878)
/-- Generated certificate helper. -/
noncomputable def moves5Part3880 : MoveTable := (.node moves5Part3876 moves5Part3879)
/-- Generated certificate helper. -/
noncomputable def moves5Part3881 : MoveTable := (.node moves5Part3873 moves5Part3880)
/-- Generated certificate helper. -/
noncomputable def moves5Part3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3883 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3884 : MoveTable := (.node moves5Part3882 moves5Part3883)
/-- Generated certificate helper. -/
noncomputable def moves5Part3885 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3887 : MoveTable := (.node moves5Part3885 moves5Part3886)
/-- Generated certificate helper. -/
noncomputable def moves5Part3888 : MoveTable := (.node moves5Part3884 moves5Part3887)
/-- Generated certificate helper. -/
noncomputable def moves5Part3889 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3891 : MoveTable := (.node moves5Part3889 moves5Part3890)
/-- Generated certificate helper. -/
noncomputable def moves5Part3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3894 : MoveTable := (.node moves5Part3892 moves5Part3893)
/-- Generated certificate helper. -/
noncomputable def moves5Part3895 : MoveTable := (.node moves5Part3891 moves5Part3894)
/-- Generated certificate helper. -/
noncomputable def moves5Part3896 : MoveTable := (.node moves5Part3888 moves5Part3895)
/-- Generated certificate helper. -/
noncomputable def moves5Part3897 : MoveTable := (.node moves5Part3881 moves5Part3896)
/-- Generated certificate helper. -/
noncomputable def moves5Part3898 : MoveTable := (.node moves5Part3866 moves5Part3897)
/-- Generated certificate helper. -/
noncomputable def moves5Part3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3901 : MoveTable := (.node moves5Part3899 moves5Part3900)
/-- Generated certificate helper. -/
noncomputable def moves5Part3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3904 : MoveTable := (.node moves5Part3902 moves5Part3903)
/-- Generated certificate helper. -/
noncomputable def moves5Part3905 : MoveTable := (.node moves5Part3901 moves5Part3904)
/-- Generated certificate helper. -/
noncomputable def moves5Part3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3908 : MoveTable := (.node moves5Part3906 moves5Part3907)
/-- Generated certificate helper. -/
noncomputable def moves5Part3909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3911 : MoveTable := (.node moves5Part3909 moves5Part3910)
/-- Generated certificate helper. -/
noncomputable def moves5Part3912 : MoveTable := (.node moves5Part3908 moves5Part3911)
/-- Generated certificate helper. -/
noncomputable def moves5Part3913 : MoveTable := (.node moves5Part3905 moves5Part3912)
/-- Generated certificate helper. -/
noncomputable def moves5Part3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3916 : MoveTable := (.node moves5Part3914 moves5Part3915)
/-- Generated certificate helper. -/
noncomputable def moves5Part3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3919 : MoveTable := (.node moves5Part3917 moves5Part3918)
/-- Generated certificate helper. -/
noncomputable def moves5Part3920 : MoveTable := (.node moves5Part3916 moves5Part3919)
/-- Generated certificate helper. -/
noncomputable def moves5Part3921 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3923 : MoveTable := (.node moves5Part3921 moves5Part3922)
/-- Generated certificate helper. -/
noncomputable def moves5Part3924 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3926 : MoveTable := (.node moves5Part3924 moves5Part3925)
/-- Generated certificate helper. -/
noncomputable def moves5Part3927 : MoveTable := (.node moves5Part3923 moves5Part3926)
/-- Generated certificate helper. -/
noncomputable def moves5Part3928 : MoveTable := (.node moves5Part3920 moves5Part3927)
/-- Generated certificate helper. -/
noncomputable def moves5Part3929 : MoveTable := (.node moves5Part3913 moves5Part3928)
/-- Generated certificate helper. -/
noncomputable def moves5Part3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3932 : MoveTable := (.node moves5Part3930 moves5Part3931)
/-- Generated certificate helper. -/
noncomputable def moves5Part3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3934 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3935 : MoveTable := (.node moves5Part3933 moves5Part3934)
/-- Generated certificate helper. -/
noncomputable def moves5Part3936 : MoveTable := (.node moves5Part3932 moves5Part3935)
/-- Generated certificate helper. -/
noncomputable def moves5Part3937 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3939 : MoveTable := (.node moves5Part3937 moves5Part3938)
/-- Generated certificate helper. -/
noncomputable def moves5Part3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3942 : MoveTable := (.node moves5Part3940 moves5Part3941)
/-- Generated certificate helper. -/
noncomputable def moves5Part3943 : MoveTable := (.node moves5Part3939 moves5Part3942)
/-- Generated certificate helper. -/
noncomputable def moves5Part3944 : MoveTable := (.node moves5Part3936 moves5Part3943)
/-- Generated certificate helper. -/
noncomputable def moves5Part3945 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3947 : MoveTable := (.node moves5Part3945 moves5Part3946)
/-- Generated certificate helper. -/
noncomputable def moves5Part3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3949 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3950 : MoveTable := (.node moves5Part3948 moves5Part3949)
/-- Generated certificate helper. -/
noncomputable def moves5Part3951 : MoveTable := (.node moves5Part3947 moves5Part3950)
/-- Generated certificate helper. -/
noncomputable def moves5Part3952 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3954 : MoveTable := (.node moves5Part3952 moves5Part3953)
/-- Generated certificate helper. -/
noncomputable def moves5Part3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3957 : MoveTable := (.node moves5Part3955 moves5Part3956)
/-- Generated certificate helper. -/
noncomputable def moves5Part3958 : MoveTable := (.node moves5Part3954 moves5Part3957)
/-- Generated certificate helper. -/
noncomputable def moves5Part3959 : MoveTable := (.node moves5Part3951 moves5Part3958)
/-- Generated certificate helper. -/
noncomputable def moves5Part3960 : MoveTable := (.node moves5Part3944 moves5Part3959)
/-- Generated certificate helper. -/
noncomputable def moves5Part3961 : MoveTable := (.node moves5Part3929 moves5Part3960)
/-- Generated certificate helper. -/
noncomputable def moves5Part3962 : MoveTable := (.node moves5Part3898 moves5Part3961)
/-- Generated certificate helper. -/
noncomputable def moves5Part3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3964 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3965 : MoveTable := (.node moves5Part3963 moves5Part3964)
/-- Generated certificate helper. -/
noncomputable def moves5Part3966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3968 : MoveTable := (.node moves5Part3966 moves5Part3967)
/-- Generated certificate helper. -/
noncomputable def moves5Part3969 : MoveTable := (.node moves5Part3965 moves5Part3968)
/-- Generated certificate helper. -/
noncomputable def moves5Part3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3971 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3972 : MoveTable := (.node moves5Part3970 moves5Part3971)
/-- Generated certificate helper. -/
noncomputable def moves5Part3973 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3975 : MoveTable := (.node moves5Part3973 moves5Part3974)
/-- Generated certificate helper. -/
noncomputable def moves5Part3976 : MoveTable := (.node moves5Part3972 moves5Part3975)
/-- Generated certificate helper. -/
noncomputable def moves5Part3977 : MoveTable := (.node moves5Part3969 moves5Part3976)
/-- Generated certificate helper. -/
noncomputable def moves5Part3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3980 : MoveTable := (.node moves5Part3978 moves5Part3979)
/-- Generated certificate helper. -/
noncomputable def moves5Part3981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3983 : MoveTable := (.node moves5Part3981 moves5Part3982)
/-- Generated certificate helper. -/
noncomputable def moves5Part3984 : MoveTable := (.node moves5Part3980 moves5Part3983)
/-- Generated certificate helper. -/
noncomputable def moves5Part3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3986 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3987 : MoveTable := (.node moves5Part3985 moves5Part3986)
/-- Generated certificate helper. -/
noncomputable def moves5Part3988 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3990 : MoveTable := (.node moves5Part3988 moves5Part3989)
/-- Generated certificate helper. -/
noncomputable def moves5Part3991 : MoveTable := (.node moves5Part3987 moves5Part3990)
/-- Generated certificate helper. -/
noncomputable def moves5Part3992 : MoveTable := (.node moves5Part3984 moves5Part3991)
/-- Generated certificate helper. -/
noncomputable def moves5Part3993 : MoveTable := (.node moves5Part3977 moves5Part3992)
/-- Generated certificate helper. -/
noncomputable def moves5Part3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3996 : MoveTable := (.node moves5Part3994 moves5Part3995)
/-- Generated certificate helper. -/
noncomputable def moves5Part3997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part3999 : MoveTable := (.node moves5Part3997 moves5Part3998)
/-- Generated certificate helper. -/
noncomputable def moves5Part4000 : MoveTable := (.node moves5Part3996 moves5Part3999)
/-- Generated certificate helper. -/
noncomputable def moves5Part4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4003 : MoveTable := (.node moves5Part4001 moves5Part4002)
/-- Generated certificate helper. -/
noncomputable def moves5Part4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4006 : MoveTable := (.node moves5Part4004 moves5Part4005)
/-- Generated certificate helper. -/
noncomputable def moves5Part4007 : MoveTable := (.node moves5Part4003 moves5Part4006)
/-- Generated certificate helper. -/
noncomputable def moves5Part4008 : MoveTable := (.node moves5Part4000 moves5Part4007)
/-- Generated certificate helper. -/
noncomputable def moves5Part4009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4011 : MoveTable := (.node moves5Part4009 moves5Part4010)
/-- Generated certificate helper. -/
noncomputable def moves5Part4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4014 : MoveTable := (.node moves5Part4012 moves5Part4013)
/-- Generated certificate helper. -/
noncomputable def moves5Part4015 : MoveTable := (.node moves5Part4011 moves5Part4014)
/-- Generated certificate helper. -/
noncomputable def moves5Part4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4018 : MoveTable := (.node moves5Part4016 moves5Part4017)
/-- Generated certificate helper. -/
noncomputable def moves5Part4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4021 : MoveTable := (.node moves5Part4019 moves5Part4020)
/-- Generated certificate helper. -/
noncomputable def moves5Part4022 : MoveTable := (.node moves5Part4018 moves5Part4021)
/-- Generated certificate helper. -/
noncomputable def moves5Part4023 : MoveTable := (.node moves5Part4015 moves5Part4022)
/-- Generated certificate helper. -/
noncomputable def moves5Part4024 : MoveTable := (.node moves5Part4008 moves5Part4023)
/-- Generated certificate helper. -/
noncomputable def moves5Part4025 : MoveTable := (.node moves5Part3993 moves5Part4024)
/-- Generated certificate helper. -/
noncomputable def moves5Part4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4027 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4028 : MoveTable := (.node moves5Part4026 moves5Part4027)
/-- Generated certificate helper. -/
noncomputable def moves5Part4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4031 : MoveTable := (.node moves5Part4029 moves5Part4030)
/-- Generated certificate helper. -/
noncomputable def moves5Part4032 : MoveTable := (.node moves5Part4028 moves5Part4031)
/-- Generated certificate helper. -/
noncomputable def moves5Part4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4035 : MoveTable := (.node moves5Part4033 moves5Part4034)
/-- Generated certificate helper. -/
noncomputable def moves5Part4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4038 : MoveTable := (.node moves5Part4036 moves5Part4037)
/-- Generated certificate helper. -/
noncomputable def moves5Part4039 : MoveTable := (.node moves5Part4035 moves5Part4038)
/-- Generated certificate helper. -/
noncomputable def moves5Part4040 : MoveTable := (.node moves5Part4032 moves5Part4039)
/-- Generated certificate helper. -/
noncomputable def moves5Part4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4042 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4043 : MoveTable := (.node moves5Part4041 moves5Part4042)
/-- Generated certificate helper. -/
noncomputable def moves5Part4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4046 : MoveTable := (.node moves5Part4044 moves5Part4045)
/-- Generated certificate helper. -/
noncomputable def moves5Part4047 : MoveTable := (.node moves5Part4043 moves5Part4046)
/-- Generated certificate helper. -/
noncomputable def moves5Part4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4050 : MoveTable := (.node moves5Part4048 moves5Part4049)
/-- Generated certificate helper. -/
noncomputable def moves5Part4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4053 : MoveTable := (.node moves5Part4051 moves5Part4052)
/-- Generated certificate helper. -/
noncomputable def moves5Part4054 : MoveTable := (.node moves5Part4050 moves5Part4053)
/-- Generated certificate helper. -/
noncomputable def moves5Part4055 : MoveTable := (.node moves5Part4047 moves5Part4054)
/-- Generated certificate helper. -/
noncomputable def moves5Part4056 : MoveTable := (.node moves5Part4040 moves5Part4055)
/-- Generated certificate helper. -/
noncomputable def moves5Part4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4059 : MoveTable := (.node moves5Part4057 moves5Part4058)
/-- Generated certificate helper. -/
noncomputable def moves5Part4060 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4062 : MoveTable := (.node moves5Part4060 moves5Part4061)
/-- Generated certificate helper. -/
noncomputable def moves5Part4063 : MoveTable := (.node moves5Part4059 moves5Part4062)
/-- Generated certificate helper. -/
noncomputable def moves5Part4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4066 : MoveTable := (.node moves5Part4064 moves5Part4065)
/-- Generated certificate helper. -/
noncomputable def moves5Part4067 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4069 : MoveTable := (.node moves5Part4067 moves5Part4068)
/-- Generated certificate helper. -/
noncomputable def moves5Part4070 : MoveTable := (.node moves5Part4066 moves5Part4069)
/-- Generated certificate helper. -/
noncomputable def moves5Part4071 : MoveTable := (.node moves5Part4063 moves5Part4070)
/-- Generated certificate helper. -/
noncomputable def moves5Part4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4074 : MoveTable := (.node moves5Part4072 moves5Part4073)
/-- Generated certificate helper. -/
noncomputable def moves5Part4075 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4077 : MoveTable := (.node moves5Part4075 moves5Part4076)
/-- Generated certificate helper. -/
noncomputable def moves5Part4078 : MoveTable := (.node moves5Part4074 moves5Part4077)
/-- Generated certificate helper. -/
noncomputable def moves5Part4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4081 : MoveTable := (.node moves5Part4079 moves5Part4080)
/-- Generated certificate helper. -/
noncomputable def moves5Part4082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5Part4084 : MoveTable := (.node moves5Part4082 moves5Part4083)
/-- Generated certificate helper. -/
noncomputable def moves5Part4085 : MoveTable := (.node moves5Part4081 moves5Part4084)
/-- Generated certificate helper. -/
noncomputable def moves5Part4086 : MoveTable := (.node moves5Part4078 moves5Part4085)
/-- Generated certificate helper. -/
noncomputable def moves5Part4087 : MoveTable := (.node moves5Part4071 moves5Part4086)
/-- Generated certificate helper. -/
noncomputable def moves5Part4088 : MoveTable := (.node moves5Part4056 moves5Part4087)
/-- Generated certificate helper. -/
noncomputable def moves5Part4089 : MoveTable := (.node moves5Part4025 moves5Part4088)
/-- Generated certificate helper. -/
noncomputable def moves5Part4090 : MoveTable := (.node moves5Part3962 moves5Part4089)
/-- Generated certificate helper. -/
noncomputable def moves5Part4091 : MoveTable := (.node moves5Part3835 moves5Part4090)
/-- Generated certificate helper. -/
noncomputable def moves5Part4092 : MoveTable := (.node moves5Part3580 moves5Part4091)
/-- Generated certificate helper. -/
noncomputable def moves5Part4093 : MoveTable := (.node moves5Part3069 moves5Part4092)
/-- Generated certificate helper. -/
noncomputable def moves5Part4094 : MoveTable := (.node moves5Part2046 moves5Part4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves5Part4094
private theorem moves_x0 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 0 k l (moves.get 11 (0 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x1 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 1 k l (moves.get 11 (1 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x2 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 2 k l (moves.get 11 (2 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x3 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 3 k l (moves.get 11 (3 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x4 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 4 k l (moves.get 11 (4 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x5 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 5 k l (moves.get 11 (5 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x6 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 6 k l (moves.get 11 (6 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x7 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 7 k l (moves.get 11 (7 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x8 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 8 k l (moves.get 11 (8 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x9 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 9 k l (moves.get 11 (9 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x10 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 10 k l (moves.get 11 (10 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x11 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs23
  k).length).all (fun l => validMove 19 23 dirs19 dirs23 11 k l (moves.get 11 (11 * 128 + k * 32 +
  l)))) = true := by decide +kernel

theorem moves_ok : validMoveTable 19 23 dirs19 dirs23 moves = true := by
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

end Sun273568.Quad.Prune5
