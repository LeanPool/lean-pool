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
noncomputable def moves5_part_0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x98d45338e94458b6be0291001,
    0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x270d, 0x5b08231d129a54d73c31040a3, 0x8cc27b2eed022099098ea0c8532aaf⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0002 : MoveTable := (.node moves5_part_0000 moves5_part_0001)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1118b920e66a93319600885ee, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0),
    ((-1, -2, -2), (2, 1, -2), (2, -2, 1)), 0, 0x1b1a, 0x2a87349dc65b22808092141ed,
    0x5c27595b1359ee51114848624d593⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0005 : MoveTable := (.node moves5_part_0003 moves5_part_0004)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0006 : MoveTable := (.node moves5_part_0002 moves5_part_0005)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0009 : MoveTable := (.node moves5_part_0007 moves5_part_0008)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0012 : MoveTable := (.node moves5_part_0010 moves5_part_0011)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0013 : MoveTable := (.node moves5_part_0009 moves5_part_0012)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0014 : MoveTable := (.node moves5_part_0006 moves5_part_0013)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0017 : MoveTable := (.node moves5_part_0015 moves5_part_0016)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0018 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0020 : MoveTable := (.node moves5_part_0018 moves5_part_0019)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0021 : MoveTable := (.node moves5_part_0017 moves5_part_0020)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0024 : MoveTable := (.node moves5_part_0022 moves5_part_0023)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0027 : MoveTable := (.node moves5_part_0025 moves5_part_0026)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0028 : MoveTable := (.node moves5_part_0024 moves5_part_0027)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0029 : MoveTable := (.node moves5_part_0021 moves5_part_0028)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0030 : MoveTable := (.node moves5_part_0014 moves5_part_0029)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0033 : MoveTable := (.node moves5_part_0031 moves5_part_0032)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0035 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0036 : MoveTable := (.node moves5_part_0034 moves5_part_0035)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0037 : MoveTable := (.node moves5_part_0033 moves5_part_0036)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0038 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0040 : MoveTable := (.node moves5_part_0038 moves5_part_0039)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0043 : MoveTable := (.node moves5_part_0041 moves5_part_0042)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0044 : MoveTable := (.node moves5_part_0040 moves5_part_0043)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0045 : MoveTable := (.node moves5_part_0037 moves5_part_0044)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0048 : MoveTable := (.node moves5_part_0046 moves5_part_0047)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0050 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0051 : MoveTable := (.node moves5_part_0049 moves5_part_0050)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0052 : MoveTable := (.node moves5_part_0048 moves5_part_0051)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0053 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0055 : MoveTable := (.node moves5_part_0053 moves5_part_0054)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0058 : MoveTable := (.node moves5_part_0056 moves5_part_0057)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0059 : MoveTable := (.node moves5_part_0055 moves5_part_0058)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0060 : MoveTable := (.node moves5_part_0052 moves5_part_0059)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0061 : MoveTable := (.node moves5_part_0045 moves5_part_0060)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0062 : MoveTable := (.node moves5_part_0030 moves5_part_0061)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90, 0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x1152022c66706274324f6cd50,
    0x53a0d18a3535a893dd855bd019c880⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0065 : MoveTable := (.node moves5_part_0063 moves5_part_0064)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4, 0, 3)), 0x39, 0, 0x24a230d643c42e82a6d7c988, 0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0067 : MoveTable := (.leaf (⟨7, 2, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (4, 3, 0)), 0xd2, 0, 0x2046851ca201a4d8326f4add1,
    0x5d10361cd503e020ce2ab91366c9c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0068 : MoveTable := (.node moves5_part_0066 moves5_part_0067)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0069 : MoveTable := (.node moves5_part_0065 moves5_part_0068)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0, 0), (0,
    -4, 3), (0, 3, 4)), 0x4e, 0, 0x38c804292b639af9985191430, 0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0,
    0x52d09088a694e113b1a3239e0, 0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0072 : MoveTable := (.node moves5_part_0070 moves5_part_0071)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0073 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0075 : MoveTable := (.node moves5_part_0073 moves5_part_0074)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0076 : MoveTable := (.node moves5_part_0072 moves5_part_0075)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0077 : MoveTable := (.node moves5_part_0069 moves5_part_0076)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0080 : MoveTable := (.node moves5_part_0078 moves5_part_0079)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0083 : MoveTable := (.node moves5_part_0081 moves5_part_0082)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0084 : MoveTable := (.node moves5_part_0080 moves5_part_0083)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0087 : MoveTable := (.node moves5_part_0085 moves5_part_0086)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0090 : MoveTable := (.node moves5_part_0088 moves5_part_0089)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0091 : MoveTable := (.node moves5_part_0087 moves5_part_0090)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0092 : MoveTable := (.node moves5_part_0084 moves5_part_0091)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0093 : MoveTable := (.node moves5_part_0077 moves5_part_0092)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0096 : MoveTable := (.node moves5_part_0094 moves5_part_0095)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0099 : MoveTable := (.node moves5_part_0097 moves5_part_0098)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0100 : MoveTable := (.node moves5_part_0096 moves5_part_0099)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0103 : MoveTable := (.node moves5_part_0101 moves5_part_0102)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0106 : MoveTable := (.node moves5_part_0104 moves5_part_0105)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0107 : MoveTable := (.node moves5_part_0103 moves5_part_0106)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0108 : MoveTable := (.node moves5_part_0100 moves5_part_0107)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0109 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0111 : MoveTable := (.node moves5_part_0109 moves5_part_0110)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0114 : MoveTable := (.node moves5_part_0112 moves5_part_0113)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0115 : MoveTable := (.node moves5_part_0111 moves5_part_0114)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0118 : MoveTable := (.node moves5_part_0116 moves5_part_0117)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0121 : MoveTable := (.node moves5_part_0119 moves5_part_0120)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0122 : MoveTable := (.node moves5_part_0118 moves5_part_0121)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0123 : MoveTable := (.node moves5_part_0115 moves5_part_0122)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0124 : MoveTable := (.node moves5_part_0108 moves5_part_0123)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0125 : MoveTable := (.node moves5_part_0093 moves5_part_0124)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0126 : MoveTable := (.node moves5_part_0062 moves5_part_0125)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0127 : MoveTable := (.leaf (⟨3, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x8aa48bcce6a098072ead0d8837a4b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0128 : MoveTable := (.leaf (⟨0, 6, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6), (6,
    6, 17)), 0x4e, 0x4ad1, 0, 0x15d8a190d1939a879e6500614aaec9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0129 : MoveTable := (.node moves5_part_0127 moves5_part_0128)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0130 : MoveTable := (.leaf (⟨4, 7, (18, 0,
    0), ((-1, 6, 18), (-18, -6, 1), (-6, 17, -6)), 0x72, 0x5313, 0,
    0x64827a41554388b8cd25136efb00c3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0131 : MoveTable := (.leaf (⟨11, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0132 : MoveTable := (.node moves5_part_0130 moves5_part_0131)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0133 : MoveTable := (.node moves5_part_0129 moves5_part_0132)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0134 : MoveTable := (.leaf (⟨11, 7, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (6, 17, 6)), 0x27, 0x28711, 0,
    0x689f7058669c4a972164930e1852aa⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0135 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 6, 18), (18, -6,
    1), (6,
    17, -6)), 0x8d, 0x56a1, 0, 0xaaa143864c591c82a671198167dda2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0136 : MoveTable := (.node moves5_part_0134 moves5_part_0135)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0137 : MoveTable := (.leaf (⟨0, 1, (18, 0,
    0), ((-1, -18, 6), (18, 1, 6), (-6, 6, 17)), 0x4e, 0x1c445, 0,
    0xb04644be055b9b51500c545129dcc7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0138 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((-1, -18, -6), (18, 1,
    -6),
    (-6, 6, -17)), 0x1b, 0x2340d, 0, 0x31e7744951030546d56e8152f192c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0139 : MoveTable := (.node moves5_part_0137 moves5_part_0138)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0140 : MoveTable := (.node moves5_part_0136 moves5_part_0139)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0141 : MoveTable := (.node moves5_part_0133 moves5_part_0140)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0142 : MoveTable := (.leaf (⟨7, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0143 : MoveTable := (.leaf (⟨8, 8, (10, 0, 0), ((-17, 6, -6), (6, -1,
    -18),
    (6, 18, 1)), 0x4e, 0x1a868, 0, 0xbd6933acb14248a7d9ae3485000c2c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0144 : MoveTable := (.node moves5_part_0142 moves5_part_0143)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0145 : MoveTable := (.leaf (⟨8, 8, (9,
    0, 0), ((17, 6, -6), (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0,
    0x895679d2b751128736cf6046080a46⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0146 : MoveTable := (.leaf (⟨7, 11, (9, 0, 0), ((17, 6, 6), (6, 1,
    -18), (6,
    -18, 1)), 0x1b, 0x86ac, 0, 0xa86e521de68b1ae52d2394293402c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0147 : MoveTable := (.node moves5_part_0145 moves5_part_0146)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0148 : MoveTable := (.node moves5_part_0144 moves5_part_0147)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0149 : MoveTable := (.leaf (⟨5, 12,
    (5, 0, 0), ((-15, -10, -6), (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x6424f1d576a11b7898e14a80e98905⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0150 : MoveTable := (.leaf (⟨6, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x93, 0x11163, 0, 0x89d8b214084985690e740d5ed83aea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0151 : MoveTable := (.node moves5_part_0149 moves5_part_0150)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0152 : MoveTable := (.leaf (⟨6, 17,
    (14, 0, 0), ((15, -6, 10), (6, -10, -15), (10, 15, -6)), 0xc6, 0x11728, 0,
    0x400a45b0f1b08c9a4c7255dd06bea1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0153 : MoveTable := (.leaf (⟨5, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15),
    (6, 15, -10)), 0x1e, 0x1888d, 0, 0xb2ea37ca0cbb49409cd12a05370149⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0154 : MoveTable := (.node moves5_part_0152 moves5_part_0153)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0155 : MoveTable := (.node moves5_part_0151 moves5_part_0154)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0156 : MoveTable := (.node moves5_part_0148 moves5_part_0155)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0157 : MoveTable := (.node moves5_part_0141 moves5_part_0156)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0158 : MoveTable := (.leaf (⟨3, 19, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (-6, -15, -10)), 0x1e, 0x3a8c,
    0, 0x63d16a166e81ef19082b329241d40d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0159 : MoveTable := (.leaf (⟨2, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15,
    -6), (-6, -10, 15)), 0x36, 0x1832a, 0, 0x9ae8f6b05185ec035505228e172643⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0160 : MoveTable := (.node moves5_part_0158 moves5_part_0159)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0161 : MoveTable := (.leaf (⟨2,
    16, (14, 0, 0), ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0x8898d7d17305af02a2a61c92e09d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0162 : MoveTable := (.leaf (⟨3, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15),
    (6, -15, -10)), 0xb4, 0x3855, 0, 0x74cb4b21ec8dcf058452682a322546⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0163 : MoveTable := (.node moves5_part_0161 moves5_part_0162)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0164 : MoveTable := (.node moves5_part_0160 moves5_part_0163)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0167 : MoveTable := (.node moves5_part_0165 moves5_part_0166)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0169 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0170 : MoveTable := (.node moves5_part_0168 moves5_part_0169)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0171 : MoveTable := (.node moves5_part_0167 moves5_part_0170)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0172 : MoveTable := (.node moves5_part_0164 moves5_part_0171)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0175 : MoveTable := (.node moves5_part_0173 moves5_part_0174)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0178 : MoveTable := (.node moves5_part_0176 moves5_part_0177)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0179 : MoveTable := (.node moves5_part_0175 moves5_part_0178)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0181 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0182 : MoveTable := (.node moves5_part_0180 moves5_part_0181)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0185 : MoveTable := (.node moves5_part_0183 moves5_part_0184)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0186 : MoveTable := (.node moves5_part_0182 moves5_part_0185)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0187 : MoveTable := (.node moves5_part_0179 moves5_part_0186)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0188 : MoveTable := (.node moves5_part_0172 moves5_part_0187)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0189 : MoveTable := (.node moves5_part_0157 moves5_part_0188)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0190 : MoveTable := (.leaf (⟨8, 19, (8, 0, 0),
    ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0x688063a5f362e5020c31521c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0191 : MoveTable := (.leaf (⟨9, 0, (15, 0, 0), ((-3, 14, -18), (22,
    -3, -6), (6, 18, 13)), 0x4b, 0xca83,
    0xb5734b10453862019e5844f2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0192 : MoveTable := (.node moves5_part_0190 moves5_part_0191)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0193 : MoveTable := (.leaf (⟨11, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6,
    3), (-6, 13, -18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0194 : MoveTable := (.leaf (⟨10, 5, (8, 0,
    0), ((3, -6, 22), (18, -13, -6), (14, 18, 3)), 0x93, 0xc615, 0xc4e38198874dea582452092d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0195 : MoveTable := (.node moves5_part_0193 moves5_part_0194)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0196 : MoveTable := (.node moves5_part_0192 moves5_part_0195)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0197 : MoveTable := (.leaf (⟨10, 5, (15, 0, 0), ((-3, -6, 22), (-18,
    -13, -6), (-14, 18, 3)),
    0xc6, 0xca83, 0x19e21430d053e6e6a4442c80b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0198 : MoveTable := (.leaf (⟨11, 7, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (6, 13, -18)), 0x63, 0x1422b, 0x41a0e5a86f224ad9b00788642, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0199 : MoveTable := (.node moves5_part_0197 moves5_part_0198)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0200 : MoveTable := (.leaf (⟨9, 0,
    (8, 0, 0), ((3, 14, -18), (-22, -3, -6), (-6, 18, 13)), 0xe1, 0xc615,
    0x9ada12218910dca91e302bcc0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0201 : MoveTable := (.leaf (⟨8, 19, (15, 0, 0), ((-3, -22, -6), (-18,
    6, -13),
    (14, 3, -18)), 0x78, 0x15119, 0x3004d9bd278496c2b90a88464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0202 : MoveTable := (.node moves5_part_0200 moves5_part_0201)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0203 : MoveTable := (.node moves5_part_0199 moves5_part_0202)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0204 : MoveTable := (.node moves5_part_0196 moves5_part_0203)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0205 : MoveTable := (.leaf (⟨7, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0206 : MoveTable := (.leaf (⟨9, 8, (16, 0, 0), ((13, -6, 18), (-18, 3,
    14), (-6,
    -22, -3)), 0x27, 0x2909c, 0x9c605588814b548349c038dec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0207 : MoveTable := (.node moves5_part_0205 moves5_part_0206)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0208 : MoveTable := (.leaf (⟨9, 8, (7, 0, 0),
    ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0209 : MoveTable := (.leaf (⟨7, 10, (16, 0, 0), ((13, 18, 6), (6, 3,
    -22), (-18, 14, -3)), 0x27, 0x2b10a,
    0x944303a4465a14c1bda574c04, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0210 : MoveTable := (.node moves5_part_0208 moves5_part_0209)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0211 : MoveTable := (.node moves5_part_0207 moves5_part_0210)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0212 : MoveTable := (.leaf (⟨10, 9, (16, 0, 0), ((13, 6, 18),
    (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0x50025946664256f7348760c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0213 : MoveTable := (.leaf (⟨0, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0214 : MoveTable := (.node moves5_part_0212 moves5_part_0213)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0215 : MoveTable := (.leaf (⟨0, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14,
    3), (-6, 3, 22)), 0xb1, 0x14741, 0x281437918d4c5681066e81cd2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0216 : MoveTable := (.leaf (⟨10, 9, (7, 0, 0),
    ((-13, 6, 18), (6, 22, -3), (-18, 3, -14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0217 : MoveTable := (.node moves5_part_0215 moves5_part_0216)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0218 : MoveTable := (.node moves5_part_0214 moves5_part_0217)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0219 : MoveTable := (.node moves5_part_0211 moves5_part_0218)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0220 : MoveTable := (.node moves5_part_0204 moves5_part_0219)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0221 : MoveTable := (.leaf (⟨4, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13),
    (-22, -3, 6)), 0x78, 0x284cc, 0x5222122e0e301332bdac91c43, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0222 : MoveTable := (.leaf (⟨9, 20, (8, 0, 0),
    ((3, 22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0223 : MoveTable := (.node moves5_part_0221 moves5_part_0222)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0224 : MoveTable := (.leaf (⟨10, 1, (15, 0, 0), ((-3, -6, -22), (14,
    -18, 3), (-18, -13, 6)), 0x9c,
    0x23a42, 0x938aa10e006adf1430e698524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0225 : MoveTable := (.leaf (⟨4, 3, (15, 0, 0), ((-3, -18, 14), (6, 13,
    18), (-22, 6, 3)), 0xc6, 0x2074a, 0x6ac097964a41d8174464140d3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0226 : MoveTable := (.node moves5_part_0224 moves5_part_0225)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0227 : MoveTable := (.node moves5_part_0223 moves5_part_0226)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0228 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((3, -18, 14), (-6, 13,
    18), (22, 6, 3)), 0x93, 0x2046b,
    0x4816d548af0b0e899a0220e2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0229 : MoveTable := (.leaf (⟨10, 1, (8, 0, 0), ((3, -6, -22), (-14,
    -18, 3),
    (18, -13, 6)), 0x36, 0x2340d, 0x515d2040628bd6d2243331d88, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0230 : MoveTable := (.node moves5_part_0228 moves5_part_0229)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0231 : MoveTable := (.leaf (⟨9, 20, (15,
    0, 0), ((-3, 22, -6), (18, 6, 13), (-14, 3, 18)), 0x78, 0x29503, 0x82980094ee43e7120e465a44d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0232 : MoveTable := (.leaf (⟨4, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a,
    0xc50a741649a406188f2635e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0233 : MoveTable := (.node moves5_part_0231 moves5_part_0232)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0234 : MoveTable := (.node moves5_part_0230 moves5_part_0233)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0235 : MoveTable := (.node moves5_part_0227 moves5_part_0234)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0237 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0238 : MoveTable := (.node moves5_part_0236 moves5_part_0237)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0240 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0241 : MoveTable := (.node moves5_part_0239 moves5_part_0240)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0242 : MoveTable := (.node moves5_part_0238 moves5_part_0241)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0244 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0245 : MoveTable := (.node moves5_part_0243 moves5_part_0244)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0246 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0248 : MoveTable := (.node moves5_part_0246 moves5_part_0247)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0249 : MoveTable := (.node moves5_part_0245 moves5_part_0248)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0250 : MoveTable := (.node moves5_part_0242 moves5_part_0249)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0251 : MoveTable := (.node moves5_part_0235 moves5_part_0250)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0252 : MoveTable := (.node moves5_part_0220 moves5_part_0251)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0253 : MoveTable := (.node moves5_part_0189 moves5_part_0252)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0254 : MoveTable := (.node moves5_part_0126 moves5_part_0253)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x68540240495be489c5c7618a3, 0x22aefad0b24ac730b22d320ee85802⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0256 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0),
    ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x5b08231d129a54d73c31040a3,
    0x8cc27b2eed022099098ea0c8532aaf⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0257 : MoveTable := (.node moves5_part_0255 moves5_part_0256)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0, 0x28de88ac017255020a679198d, 0x7411101a9655d676bcb56492110c93⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0260 : MoveTable := (.node moves5_part_0258 moves5_part_0259)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0261 : MoveTable := (.node moves5_part_0257 moves5_part_0260)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0262 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0264 : MoveTable := (.node moves5_part_0262 moves5_part_0263)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0267 : MoveTable := (.node moves5_part_0265 moves5_part_0266)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0268 : MoveTable := (.node moves5_part_0264 moves5_part_0267)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0269 : MoveTable := (.node moves5_part_0261 moves5_part_0268)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0272 : MoveTable := (.node moves5_part_0270 moves5_part_0271)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0274 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0275 : MoveTable := (.node moves5_part_0273 moves5_part_0274)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0276 : MoveTable := (.node moves5_part_0272 moves5_part_0275)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0277 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0279 : MoveTable := (.node moves5_part_0277 moves5_part_0278)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0282 : MoveTable := (.node moves5_part_0280 moves5_part_0281)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0283 : MoveTable := (.node moves5_part_0279 moves5_part_0282)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0284 : MoveTable := (.node moves5_part_0276 moves5_part_0283)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0285 : MoveTable := (.node moves5_part_0269 moves5_part_0284)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0288 : MoveTable := (.node moves5_part_0286 moves5_part_0287)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0291 : MoveTable := (.node moves5_part_0289 moves5_part_0290)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0292 : MoveTable := (.node moves5_part_0288 moves5_part_0291)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0294 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0295 : MoveTable := (.node moves5_part_0293 moves5_part_0294)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0298 : MoveTable := (.node moves5_part_0296 moves5_part_0297)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0299 : MoveTable := (.node moves5_part_0295 moves5_part_0298)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0300 : MoveTable := (.node moves5_part_0292 moves5_part_0299)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0303 : MoveTable := (.node moves5_part_0301 moves5_part_0302)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0305 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0306 : MoveTable := (.node moves5_part_0304 moves5_part_0305)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0307 : MoveTable := (.node moves5_part_0303 moves5_part_0306)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0308 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0309 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0310 : MoveTable := (.node moves5_part_0308 moves5_part_0309)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0313 : MoveTable := (.node moves5_part_0311 moves5_part_0312)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0314 : MoveTable := (.node moves5_part_0310 moves5_part_0313)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0315 : MoveTable := (.node moves5_part_0307 moves5_part_0314)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0316 : MoveTable := (.node moves5_part_0300 moves5_part_0315)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0317 : MoveTable := (.node moves5_part_0285 moves5_part_0316)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0),
    ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2,
    0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5,
    0)), 0xc9, 0, 0x9963028e2616644b60e7c911, 0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0320 : MoveTable := (.node moves5_part_0318 moves5_part_0319)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0, 0x1acc111d4024cac8a24f741a9,
    0xb54277cd885c24233684182372a5ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0322 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0,
    5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0, 0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0323 : MoveTable := (.node moves5_part_0321 moves5_part_0322)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0324 : MoveTable := (.node moves5_part_0320 moves5_part_0323)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0, 0), (0, -3,
    -4), (0, 4, -3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0),
    ((-5, 0, 0), (0, -4, -3), (0, -3, 4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0,
    0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0327 : MoveTable := (.node moves5_part_0325 moves5_part_0326)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0330 : MoveTable := (.node moves5_part_0328 moves5_part_0329)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0331 : MoveTable := (.node moves5_part_0327 moves5_part_0330)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0332 : MoveTable := (.node moves5_part_0324 moves5_part_0331)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0335 : MoveTable := (.node moves5_part_0333 moves5_part_0334)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0338 : MoveTable := (.node moves5_part_0336 moves5_part_0337)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0339 : MoveTable := (.node moves5_part_0335 moves5_part_0338)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0342 : MoveTable := (.node moves5_part_0340 moves5_part_0341)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0345 : MoveTable := (.node moves5_part_0343 moves5_part_0344)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0346 : MoveTable := (.node moves5_part_0342 moves5_part_0345)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0347 : MoveTable := (.node moves5_part_0339 moves5_part_0346)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0348 : MoveTable := (.node moves5_part_0332 moves5_part_0347)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0351 : MoveTable := (.node moves5_part_0349 moves5_part_0350)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0354 : MoveTable := (.node moves5_part_0352 moves5_part_0353)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0355 : MoveTable := (.node moves5_part_0351 moves5_part_0354)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0358 : MoveTable := (.node moves5_part_0356 moves5_part_0357)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0361 : MoveTable := (.node moves5_part_0359 moves5_part_0360)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0362 : MoveTable := (.node moves5_part_0358 moves5_part_0361)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0363 : MoveTable := (.node moves5_part_0355 moves5_part_0362)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0366 : MoveTable := (.node moves5_part_0364 moves5_part_0365)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0369 : MoveTable := (.node moves5_part_0367 moves5_part_0368)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0370 : MoveTable := (.node moves5_part_0366 moves5_part_0369)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0373 : MoveTable := (.node moves5_part_0371 moves5_part_0372)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0376 : MoveTable := (.node moves5_part_0374 moves5_part_0375)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0377 : MoveTable := (.node moves5_part_0373 moves5_part_0376)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0378 : MoveTable := (.node moves5_part_0370 moves5_part_0377)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0379 : MoveTable := (.node moves5_part_0363 moves5_part_0378)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0380 : MoveTable := (.node moves5_part_0348 moves5_part_0379)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0381 : MoveTable := (.node moves5_part_0317 moves5_part_0380)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0382 : MoveTable := (.leaf (⟨2, 3, (18,
    0, 0), ((-1, 18, 6), (6, 6, -17), (-18, 1, -6)), 0x27, 0x298d0, 0,
    0x2340c29ab30c1124bceaa0e365bae2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0383 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6),
    (-6, -6, -17)), 0x4e, 0x4ad1, 0, 0x15d8a190d1939a879e6500614aaec9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0384 : MoveTable := (.node moves5_part_0382 moves5_part_0383)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0385 : MoveTable := (.leaf (⟨2, 3,
    (18, 0, 0), ((-1, 6, 18), (6, -17, 6), (-18, -6, 1)), 0x1b, 0xd702, 0,
    0x75843bd17153ce9941013326da90a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0386 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (6, -17, -6)), 0x8d, 0x2046b, 0, 0x854160a68b7cce5935c860c46bc544⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0387 : MoveTable := (.node moves5_part_0385 moves5_part_0386)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0388 : MoveTable := (.node moves5_part_0384 moves5_part_0387)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0389 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (-6, -17, -6)), 0x72, 0x2074a, 0,
    0x5d121b02b029e6f439b222a373086c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0390 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 6, 18), (-6, -17,
    6), (18,
    -6, 1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0391 : MoveTable := (.node moves5_part_0389 moves5_part_0390)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0392 : MoveTable := (.leaf (⟨10, 6, (18, 0,
    0), ((-1, -18, 6), (-18, -1, -6), (6, -6, -17)), 0xb1, 0x429d, 0,
    0x89883532e2435d22ccef4d975a4020⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0393 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18,
    1, -6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0394 : MoveTable := (.node moves5_part_0392 moves5_part_0393)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0395 : MoveTable := (.node moves5_part_0391 moves5_part_0394)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0396 : MoveTable := (.node moves5_part_0388 moves5_part_0395)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0397 : MoveTable := (.leaf (⟨11, 11, (9, 0, 0), ((17, -6, -6), (6, 18,
    -1), (6, -1, 18)), 0xd8, 0x1b1a, 0,
    0xa225680a60525638b58eb92af098a7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0398 : MoveTable := (.leaf (⟨1, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (-6,
    1, 18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0399 : MoveTable := (.node moves5_part_0397 moves5_part_0398)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0400 : MoveTable := (.leaf (⟨1, 10, (10, 0,
    0), ((-17, -6, 6), (-6, 18, 1), (6, 1, 18)), 0xd8, 0x1035c, 0,
    0x9052385e3359d0a7b2ad70804a1ac5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0401 : MoveTable := (.leaf (⟨11, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (-6, -1, 18)), 0x27, 0x14e5, 0, 0x4c50b49141ad2a731b1394c17d497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0402 : MoveTable := (.node moves5_part_0400 moves5_part_0401)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0403 : MoveTable := (.node moves5_part_0399 moves5_part_0402)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0404 : MoveTable := (.leaf (⟨7,
    14, (5, 0, 0), ((-15, -10, -6), (6, -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4, 0,
    0x752cd04535b9d939146242c8f81941⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0405 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, -6, 10), (10,
    -15, 6),
    (-6, -10, -15)), 0xc9, 0x3362, 0, 0x90dc93848a414d5b0217145aca3e6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0406 : MoveTable := (.node moves5_part_0404 moves5_part_0405)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0407 : MoveTable := (.leaf (⟨4, 16,
    (14, 0, 0), ((15, -6, 10), (-10, -15, 6), (6, -10, -15)), 0x63, 0x3529, 0,
    0x510274b872a98a8bc0165cdf463622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0408 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -10, -6), (-6,
    -15, 10),
    (10, 6, 15)), 0x87, 0x1181d, 0, 0xaa6206da8e9b0f710cb20a8d079168⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0409 : MoveTable := (.node moves5_part_0407 moves5_part_0408)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0410 : MoveTable := (.node moves5_part_0406 moves5_part_0409)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0411 : MoveTable := (.node moves5_part_0403 moves5_part_0410)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0412 : MoveTable := (.node moves5_part_0396 moves5_part_0411)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0413 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15), (-6, -15, -10)), 0xe1,
    0x18a54, 0, 0x7b17198a8db8216a94c80a543248ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0414 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -6, -10),
    (6, 10, -15), (-10, 15, 6)), 0xc6, 0xa760, 0, 0x33c2b522041147299d978b6b44b816⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0415 : MoveTable := (.node moves5_part_0413 moves5_part_0414)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0416 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -6, -10), (-6,
    10, -15), (10, 15, 6)), 0x93, 0xa12b, 0,
    0x2410a585e690ca2bb0f3b01c9a55b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0417 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (6, -15, -10)), 0x4b, 0x1888d, 0, 0x6d0538ad8fb4017418b571e441a921⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0418 : MoveTable := (.node moves5_part_0416 moves5_part_0417)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0419 : MoveTable := (.node moves5_part_0415 moves5_part_0418)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0422 : MoveTable := (.node moves5_part_0420 moves5_part_0421)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0424 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0425 : MoveTable := (.node moves5_part_0423 moves5_part_0424)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0426 : MoveTable := (.node moves5_part_0422 moves5_part_0425)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0427 : MoveTable := (.node moves5_part_0419 moves5_part_0426)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0430 : MoveTable := (.node moves5_part_0428 moves5_part_0429)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0433 : MoveTable := (.node moves5_part_0431 moves5_part_0432)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0434 : MoveTable := (.node moves5_part_0430 moves5_part_0433)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0436 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0437 : MoveTable := (.node moves5_part_0435 moves5_part_0436)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0440 : MoveTable := (.node moves5_part_0438 moves5_part_0439)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0441 : MoveTable := (.node moves5_part_0437 moves5_part_0440)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0442 : MoveTable := (.node moves5_part_0434 moves5_part_0441)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0443 : MoveTable := (.node moves5_part_0427 moves5_part_0442)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0444 : MoveTable := (.node moves5_part_0412 moves5_part_0443)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0445 : MoveTable := (.leaf (⟨5, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0446 : MoveTable := (.leaf (⟨11, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a,
    0x13131439475bc06215a194073, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0447 : MoveTable := (.node moves5_part_0445 moves5_part_0446)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0448 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (-6, 13, -18)), 0x9c, 0xd702, 0x93ce98096a891051b80d3066c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0449 : MoveTable := (.leaf (⟨4, 20, (15, 0,
    0), ((-3, 6, -22), (18, -13, -6), (-14, -18, -3)), 0x39, 0xd0d4, 0x3b8256020a8be68499a311172,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0450 : MoveTable := (.node moves5_part_0448 moves5_part_0449)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0451 : MoveTable := (.node moves5_part_0447 moves5_part_0450)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0452 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0), ((3, 6, -22), (-18,
    -13, -6), (14, -18, -3)),
    0x6c, 0xd898, 0x285c75400c44df192c821b4c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0453 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -18, -14),
    (-22, 6, -3), (6, 13, -18)), 0x36, 0xd423, 0x49df252c502a09164c26681c3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0454 : MoveTable := (.node moves5_part_0452 moves5_part_0453)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0455 : MoveTable := (.leaf (⟨11, 4, (15, 0, 0), ((-3, -14, 18), (-6,
    18, 13), (22, 3, 6)), 0x78, 0x1c445,
    0x8a5823a9c8301eb98e120b4a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0456 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14,
    -3, 18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0457 : MoveTable := (.node moves5_part_0455 moves5_part_0456)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0458 : MoveTable := (.node moves5_part_0454 moves5_part_0457)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0459 : MoveTable := (.node moves5_part_0451 moves5_part_0458)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0460 : MoveTable := (.leaf (⟨6,
    13, (16, 0, 0), ((13, -18, -6), (18, 14, -3), (-6, 3, -22)), 0x1b, 0x210ea,
    0x70dec21d2292968315b004e21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0461 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, -6, 18), (6, 22,
    3), (-18,
    3, 14)), 0xb1, 0x2b214, 0x8c241498e24316a2cde4181ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0462 : MoveTable := (.node moves5_part_0460 moves5_part_0461)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0463 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0),
    ((-13, -6, 18), (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0464 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558,
    0x63c6e124e442d520c660834a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0465 : MoveTable := (.node moves5_part_0463 moves5_part_0464)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0466 : MoveTable := (.node moves5_part_0462 moves5_part_0465)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0467 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -6, -18),
    (-18, -3, 14), (6, -22, 3)), 0xd8, 0xca83, 0x488877b1c3429729c0258980d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0468 : MoveTable := (.leaf (⟨9, 10,
    (16, 0, 0), ((13, 18, -6), (6, 3, 22), (-18, 14, 3)), 0x8d, 0x1d062,
    0x324478443242d8a78cad9b880, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0469 : MoveTable := (.node moves5_part_0467 moves5_part_0468)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0470 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (18, 14, 3)), 0x72, 0x1d508, 0x389269063053168011d36946f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0471 : MoveTable := (.leaf (⟨6, 13, (16, 0,
    0), ((13, -6, -18), (18, -3, 14), (-6, -22, 3)), 0x27, 0xc615, 0x390491b98f92d48680d128613,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0472 : MoveTable := (.node moves5_part_0470 moves5_part_0471)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0473 : MoveTable := (.node moves5_part_0469 moves5_part_0472)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0474 : MoveTable := (.node moves5_part_0466 moves5_part_0473)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0475 : MoveTable := (.node moves5_part_0459 moves5_part_0474)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0476 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -14, -18), (-22,
    -3,
    6), (6, -18, 13)), 0x1e, 0x2909c, 0x5aa023a64f291110b58e98cc0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0477 : MoveTable := (.leaf (⟨4, 20, (15, 0,
    0), ((-3, -22, 6), (18, -6, -13), (-14, -3, -18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0478 : MoveTable := (.node moves5_part_0476 moves5_part_0477)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0479 : MoveTable := (.leaf (⟨5, 23, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (-18, -13, 6)), 0xc9,
    0x2b881, 0x7488b189e18aa0d4ccc760105, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0480 : MoveTable := (.leaf (⟨11, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6,
    3), (6, 13, 18)), 0x36, 0x2a318, 0x9a0a98818a58a4383c263b88d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0481 : MoveTable := (.node moves5_part_0479 moves5_part_0480)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0482 : MoveTable := (.node moves5_part_0478 moves5_part_0481)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0483 : MoveTable := (.leaf (⟨11, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0x49513530111c84b691c7305f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0484 : MoveTable := (.leaf (⟨5, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18,
    -13, 6)), 0x63, 0x2b214, 0x5924e0bc436c1512a00c39a69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0485 : MoveTable := (.node moves5_part_0483 moves5_part_0484)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0486 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0),
    ((3, -22, 6), (-18, -6, -13), (14, -3, -18)), 0x78, 0x29503, 0x82980094ee43e7120e465a44d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0487 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -14, -18), (22,
    -3, 6), (-6, -18, 13)), 0xb4, 0x298d0,
    0x1414b7c9278a08501873731a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0488 : MoveTable := (.node moves5_part_0486 moves5_part_0487)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0489 : MoveTable := (.node moves5_part_0485 moves5_part_0488)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0490 : MoveTable := (.node moves5_part_0482 moves5_part_0489)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0492 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0493 : MoveTable := (.node moves5_part_0491 moves5_part_0492)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0495 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0496 : MoveTable := (.node moves5_part_0494 moves5_part_0495)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0497 : MoveTable := (.node moves5_part_0493 moves5_part_0496)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0499 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0500 : MoveTable := (.node moves5_part_0498 moves5_part_0499)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0501 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0503 : MoveTable := (.node moves5_part_0501 moves5_part_0502)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0504 : MoveTable := (.node moves5_part_0500 moves5_part_0503)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0505 : MoveTable := (.node moves5_part_0497 moves5_part_0504)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0506 : MoveTable := (.node moves5_part_0490 moves5_part_0505)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0507 : MoveTable := (.node moves5_part_0475 moves5_part_0506)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0508 : MoveTable := (.node moves5_part_0444 moves5_part_0507)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0509 : MoveTable := (.node moves5_part_0381 moves5_part_0508)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0510 : MoveTable := (.node moves5_part_0254 moves5_part_0509)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0512 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x4c0440054d7ad128ccee33065,
    0xa163b8c88b42c1cd2b2cab4bbc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0513 : MoveTable := (.node moves5_part_0511 moves5_part_0512)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2),
    (-2, 2, 1)), 0, 0x8ae2, 0x31dc99a86562d1100644809af, 0x64d3518a12451447b8d66c56509c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0515 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0516 : MoveTable := (.node moves5_part_0514 moves5_part_0515)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0517 : MoveTable := (.node moves5_part_0513 moves5_part_0516)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0518 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0520 : MoveTable := (.node moves5_part_0518 moves5_part_0519)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0523 : MoveTable := (.node moves5_part_0521 moves5_part_0522)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0524 : MoveTable := (.node moves5_part_0520 moves5_part_0523)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0525 : MoveTable := (.node moves5_part_0517 moves5_part_0524)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0528 : MoveTable := (.node moves5_part_0526 moves5_part_0527)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0530 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0531 : MoveTable := (.node moves5_part_0529 moves5_part_0530)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0532 : MoveTable := (.node moves5_part_0528 moves5_part_0531)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0533 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0535 : MoveTable := (.node moves5_part_0533 moves5_part_0534)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0538 : MoveTable := (.node moves5_part_0536 moves5_part_0537)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0539 : MoveTable := (.node moves5_part_0535 moves5_part_0538)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0540 : MoveTable := (.node moves5_part_0532 moves5_part_0539)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0541 : MoveTable := (.node moves5_part_0525 moves5_part_0540)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0544 : MoveTable := (.node moves5_part_0542 moves5_part_0543)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0547 : MoveTable := (.node moves5_part_0545 moves5_part_0546)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0548 : MoveTable := (.node moves5_part_0544 moves5_part_0547)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0550 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0551 : MoveTable := (.node moves5_part_0549 moves5_part_0550)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0554 : MoveTable := (.node moves5_part_0552 moves5_part_0553)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0555 : MoveTable := (.node moves5_part_0551 moves5_part_0554)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0556 : MoveTable := (.node moves5_part_0548 moves5_part_0555)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0559 : MoveTable := (.node moves5_part_0557 moves5_part_0558)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0562 : MoveTable := (.node moves5_part_0560 moves5_part_0561)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0563 : MoveTable := (.node moves5_part_0559 moves5_part_0562)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0565 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0566 : MoveTable := (.node moves5_part_0564 moves5_part_0565)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0569 : MoveTable := (.node moves5_part_0567 moves5_part_0568)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0570 : MoveTable := (.node moves5_part_0566 moves5_part_0569)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0571 : MoveTable := (.node moves5_part_0563 moves5_part_0570)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0572 : MoveTable := (.node moves5_part_0556 moves5_part_0571)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0573 : MoveTable := (.node moves5_part_0541 moves5_part_0572)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0,
    3)), 0x39, 0, 0x191012a847901a64cdd08b16f, 0x620cbad0e38004f885536a5d729256⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0576 : MoveTable := (.node moves5_part_0574 moves5_part_0575)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0, 0x24a230d643c42e82a6d7c988,
    0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0578 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (4, 3,
    0)), 0x2d, 0, 0x1988b480453862e9be0c521b2, 0x44d64780323b2e5352c980d51755a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0579 : MoveTable := (.node moves5_part_0577 moves5_part_0578)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0580 : MoveTable := (.node moves5_part_0576 moves5_part_0579)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x21c034a16a6b1ee90833818b1, 0xbad53a25106b1eeb56511100609c65⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0),
    ((5, 0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x4ad0a200e37b9ac2c6060ce42,
    0x208c0384a3ada32635cf5de6a4d208⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0583 : MoveTable := (.node moves5_part_0581 moves5_part_0582)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0586 : MoveTable := (.node moves5_part_0584 moves5_part_0585)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0587 : MoveTable := (.node moves5_part_0583 moves5_part_0586)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0588 : MoveTable := (.node moves5_part_0580 moves5_part_0587)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0591 : MoveTable := (.node moves5_part_0589 moves5_part_0590)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0594 : MoveTable := (.node moves5_part_0592 moves5_part_0593)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0595 : MoveTable := (.node moves5_part_0591 moves5_part_0594)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0598 : MoveTable := (.node moves5_part_0596 moves5_part_0597)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0601 : MoveTable := (.node moves5_part_0599 moves5_part_0600)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0602 : MoveTable := (.node moves5_part_0598 moves5_part_0601)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0603 : MoveTable := (.node moves5_part_0595 moves5_part_0602)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0604 : MoveTable := (.node moves5_part_0588 moves5_part_0603)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0607 : MoveTable := (.node moves5_part_0605 moves5_part_0606)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0610 : MoveTable := (.node moves5_part_0608 moves5_part_0609)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0611 : MoveTable := (.node moves5_part_0607 moves5_part_0610)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0613 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0614 : MoveTable := (.node moves5_part_0612 moves5_part_0613)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0617 : MoveTable := (.node moves5_part_0615 moves5_part_0616)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0618 : MoveTable := (.node moves5_part_0614 moves5_part_0617)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0619 : MoveTable := (.node moves5_part_0611 moves5_part_0618)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0622 : MoveTable := (.node moves5_part_0620 moves5_part_0621)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0625 : MoveTable := (.node moves5_part_0623 moves5_part_0624)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0626 : MoveTable := (.node moves5_part_0622 moves5_part_0625)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0628 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0629 : MoveTable := (.node moves5_part_0627 moves5_part_0628)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0632 : MoveTable := (.node moves5_part_0630 moves5_part_0631)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0633 : MoveTable := (.node moves5_part_0629 moves5_part_0632)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0634 : MoveTable := (.node moves5_part_0626 moves5_part_0633)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0635 : MoveTable := (.node moves5_part_0619 moves5_part_0634)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0636 : MoveTable := (.node moves5_part_0604 moves5_part_0635)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0637 : MoveTable := (.node moves5_part_0573 moves5_part_0636)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0638 : MoveTable := (.leaf (⟨4, 1, (1,
    0, 0), ((1, -18, -6), (-18, 1, -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x8aa48bcce6a098072ead0d8837a4b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0639 : MoveTable := (.leaf (⟨2, 7, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (6,
    6, 17)), 0x1b, 0x58ca, 0, 0xa054caca072216e4c4b3b5cc21b40f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0640 : MoveTable := (.node moves5_part_0638 moves5_part_0639)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0641 : MoveTable := (.leaf (⟨7, 4, (1, 0,
    0), ((1, -6, -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0x6c4a484d164b00aadd660be8e90c47⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0642 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6,
    -17, -6)), 0x27, 0x2b460, 0, 0x9227830ae50ad41a16d4ca77301f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0643 : MoveTable := (.node moves5_part_0641 moves5_part_0642)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0644 : MoveTable := (.node moves5_part_0640 moves5_part_0643)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0645 : MoveTable := (.leaf (⟨7, 4,
    (1, 0, 0), ((1, 6, -18), (6, 17, 6), (-18, 6, 1)), 0x4e, 0x2a318, 0,
    0x785d41c8e2bd4cb625408b4859c2c8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0646 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0), ((-1, -6, -18), (18,
    -6, 1),
    (6, 17, -6)), 0x72, 0x1d062, 0, 0x926f301aaf40dab12a96204f1641c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0647 : MoveTable := (.node moves5_part_0645 moves5_part_0646)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0648 : MoveTable := (.leaf (⟨4, 1, (1,
    0, 0), ((1, 18, -6), (-18, -1, -6), (6, -6, -17)), 0x4e, 0x1c445, 0,
    0xb04644be055b9b51500c545129dcc7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0649 : MoveTable := (.leaf (⟨2, 1, (1, 0, 0), ((1, 18, 6), (-18, -1,
    6), (6,
    -6, 17)), 0x1b, 0x2340d, 0, 0x31e7744951030546d56e8152f192c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0650 : MoveTable := (.node moves5_part_0648 moves5_part_0649)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0651 : MoveTable := (.node moves5_part_0647 moves5_part_0650)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0652 : MoveTable := (.node moves5_part_0644 moves5_part_0651)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0653 : MoveTable := (.leaf (⟨9, 9, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (6, -1, 18)), 0x72, 0x19942, 0,
    0x2b4670cc517b1d20212b3548a85e96⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0654 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6,
    -1, -18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0655 : MoveTable := (.node moves5_part_0653 moves5_part_0654)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0656 : MoveTable := (.leaf (⟨9, 9, (9, 0,
    0), ((17, 6, -6), (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0,
    0xa9944bc2d44016963e4e694e398622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0657 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, 6, 6), (-6, 18,
    -1), (6,
    1, -18)), 0x8d, 0x1942c, 0, 0x88a6138da59398f5a500b52f0512a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0658 : MoveTable := (.node moves5_part_0656 moves5_part_0657)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0659 : MoveTable := (.node moves5_part_0655 moves5_part_0658)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0660 : MoveTable := (.leaf (⟨0,
    18, (14, 0, 0), ((15, 10, 6), (-6, 15, -10), (-10, 6, 15)), 0x87, 0xa8c5, 0,
    0x4080bb1de30c54524eb47364934197⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0661 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, 6, -10), (-10,
    15, -6),
    (6, 10, 15)), 0xc9, 0x3362, 0, 0x90dc93848a414d5b0217145aca3e6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0662 : MoveTable := (.node moves5_part_0660 moves5_part_0661)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0663 : MoveTable := (.leaf (⟨9, 19, (5,
    0, 0), ((-15, 6, -10), (-10, -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0,
    0x48cc0534959044b85cf1451937bac5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0664 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0665 : MoveTable := (.node moves5_part_0663 moves5_part_0664)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0666 : MoveTable := (.node moves5_part_0662 moves5_part_0665)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0667 : MoveTable := (.node moves5_part_0659 moves5_part_0666)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0668 : MoveTable := (.node moves5_part_0652 moves5_part_0667)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0669 : MoveTable := (.leaf (⟨0, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10, -6, 15)), 0x87,
    0xaa1c, 0, 0x73555b860fa0e72b18492ad070448c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0670 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0), ((-15, -6, -10),
    (-10, 15, 6), (6, 10, -15)), 0xc9, 0x3529, 0, 0xa226c73cb6bc2270c9621a4066aaa4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0671 : MoveTable := (.node moves5_part_0669 moves5_part_0670)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0672 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0x8898d7d17305af02a2a61c92e09d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0673 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (-6, 15, 10)), 0x1e, 0x18a54, 0, 0x58a853b54901ac17426344492ab1f7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0674 : MoveTable := (.node moves5_part_0672 moves5_part_0673)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0675 : MoveTable := (.node moves5_part_0671 moves5_part_0674)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0678 : MoveTable := (.node moves5_part_0676 moves5_part_0677)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0680 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0681 : MoveTable := (.node moves5_part_0679 moves5_part_0680)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0682 : MoveTable := (.node moves5_part_0678 moves5_part_0681)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0683 : MoveTable := (.node moves5_part_0675 moves5_part_0682)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0684 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0686 : MoveTable := (.node moves5_part_0684 moves5_part_0685)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0689 : MoveTable := (.node moves5_part_0687 moves5_part_0688)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0690 : MoveTable := (.node moves5_part_0686 moves5_part_0689)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0692 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0693 : MoveTable := (.node moves5_part_0691 moves5_part_0692)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0696 : MoveTable := (.node moves5_part_0694 moves5_part_0695)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0697 : MoveTable := (.node moves5_part_0693 moves5_part_0696)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0698 : MoveTable := (.node moves5_part_0690 moves5_part_0697)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0699 : MoveTable := (.node moves5_part_0683 moves5_part_0698)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0700 : MoveTable := (.node moves5_part_0668 moves5_part_0699)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0701 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0702 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0703 : MoveTable := (.node moves5_part_0701 moves5_part_0702)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0704 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (6, -13, 18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0705 : MoveTable := (.leaf (⟨6, 5, (8, 0, 0),
    ((3, -6, 22), (18, -13, -6), (14, 18, 3)), 0x93, 0xc615, 0xc4e38198874dea582452092d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0706 : MoveTable := (.node moves5_part_0704 moves5_part_0705)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0707 : MoveTable := (.node moves5_part_0703 moves5_part_0706)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0708 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (14, -18, -3)), 0xc6,
    0xca83, 0x19e21430d053e6e6a4442c80b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0709 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, 18, 14), (-22, 6,
    -3), (-6, -13, 18)), 0x9c, 0xc4e8, 0x5866d4248c1a84e83ce091a25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0710 : MoveTable := (.node moves5_part_0708 moves5_part_0709)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0711 : MoveTable := (.leaf (⟨8, 4,
    (8, 0, 0), ((3, 14, -18), (6, -18, -13), (-22, -3, -6)), 0x78, 0x1c445,
    0x8a5823a9c8301eb98e120b4a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0712 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13),
    (14, 3, -18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0713 : MoveTable := (.node moves5_part_0711 moves5_part_0712)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0714 : MoveTable := (.node moves5_part_0710 moves5_part_0713)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0715 : MoveTable := (.node moves5_part_0707 moves5_part_0714)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0716 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)), 0x4e, 0x2a0e1,
    0x90a132990372d493922f0b1a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0717 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13, -6, 18), (-18,
    3, 14), (6,
    22, 3)), 0x72, 0x2205d, 0x635e450ca0445693ba4130a13, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0718 : MoveTable := (.node moves5_part_0716 moves5_part_0717)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0719 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0),
    ((13, 6, -18), (-6, 22, 3), (18, 3, 14)), 0xb1, 0x2885a, 0x346722802a4a1eb6b8e41b202, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0720 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, -18, -6), (18,
    -14, 3), (-6, -3, 22)), 0x1b, 0x22343,
    0x7b08d2a8035a13134a079b841, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0721 : MoveTable := (.node moves5_part_0719 moves5_part_0720)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0722 : MoveTable := (.node moves5_part_0718 moves5_part_0721)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0723 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13, 6, 18),
    (-18, -3, 14), (6, -22, 3)), 0x27, 0x14a58, 0x5146063da45a51184cc2904ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0724 : MoveTable := (.leaf (⟨10, 11,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (-6, -3, -22)), 0xe4, 0x152e0,
    0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0725 : MoveTable := (.node moves5_part_0723 moves5_part_0724)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0726 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14,
    3), (-6, 3, 22)), 0xb1, 0x14741, 0x281437918d4c5681066e81cd2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0727 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0),
    ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0728 : MoveTable := (.node moves5_part_0726 moves5_part_0727)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0729 : MoveTable := (.node moves5_part_0725 moves5_part_0728)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0730 : MoveTable := (.node moves5_part_0722 moves5_part_0729)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0731 : MoveTable := (.node moves5_part_0715 moves5_part_0730)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0732 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, 14, 18), (6, -18,
    13),
    (22, 3, -6)), 0x87, 0x2b214, 0x4ae461a26d09d50131cf880a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0733 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0),
    ((-3, -22, 6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0xcd6f918806b20988d0a3b845, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0734 : MoveTable := (.node moves5_part_0732 moves5_part_0733)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0735 : MoveTable := (.leaf (⟨6, 20, (8, 0, 0), ((3, 6, 22), (-18, -13,
    6), (14, -18, 3)), 0x93, 0x298d0,
    0x6400a385c59a22f5c84468d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0736 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6,
    13, 18)), 0x9c, 0x22343, 0x7a86b71a08491a564ce00c452, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0737 : MoveTable := (.node moves5_part_0735 moves5_part_0736)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0738 : MoveTable := (.node moves5_part_0734 moves5_part_0737)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0739 : MoveTable := (.leaf (⟨3, 0, (8,
    0, 0), ((3, -18, 14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea,
    0x4112c5cc2d1386a896463820f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0740 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14,
    18, -3)), 0x6c, 0x21685, 0x419901c4e19b94f02cb2111a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0741 : MoveTable := (.node moves5_part_0739 moves5_part_0740)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0742 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0),
    ((-3, 22, -6), (18, 6, 13), (14, -3, -18)), 0x2d, 0x22343, 0x7ae61010d24c18d289c752071, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0743 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42,
    0x3b9488b1227acc02902d84a63, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0744 : MoveTable := (.node moves5_part_0742 moves5_part_0743)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0745 : MoveTable := (.node moves5_part_0741 moves5_part_0744)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0746 : MoveTable := (.node moves5_part_0738 moves5_part_0745)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0748 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0749 : MoveTable := (.node moves5_part_0747 moves5_part_0748)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0751 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0752 : MoveTable := (.node moves5_part_0750 moves5_part_0751)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0753 : MoveTable := (.node moves5_part_0749 moves5_part_0752)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0755 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0756 : MoveTable := (.node moves5_part_0754 moves5_part_0755)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0757 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0759 : MoveTable := (.node moves5_part_0757 moves5_part_0758)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0760 : MoveTable := (.node moves5_part_0756 moves5_part_0759)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0761 : MoveTable := (.node moves5_part_0753 moves5_part_0760)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0762 : MoveTable := (.node moves5_part_0746 moves5_part_0761)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0763 : MoveTable := (.node moves5_part_0731 moves5_part_0762)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0764 : MoveTable := (.node moves5_part_0700 moves5_part_0763)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0765 : MoveTable := (.node moves5_part_0637 moves5_part_0764)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0x811220b40a5c9e87326588ce6, 0xb384801a076b2219ac69a3e4a292b7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0),
    ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0768 : MoveTable := (.node moves5_part_0766 moves5_part_0767)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0, 0x28de88ac017255020a679198d, 0x7411101a9655d676bcb56492110c93⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0770 : MoveTable := (.leaf (⟨7, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0771 : MoveTable := (.node moves5_part_0769 moves5_part_0770)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0772 : MoveTable := (.node moves5_part_0768 moves5_part_0771)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0773 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0775 : MoveTable := (.node moves5_part_0773 moves5_part_0774)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0778 : MoveTable := (.node moves5_part_0776 moves5_part_0777)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0779 : MoveTable := (.node moves5_part_0775 moves5_part_0778)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0780 : MoveTable := (.node moves5_part_0772 moves5_part_0779)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0783 : MoveTable := (.node moves5_part_0781 moves5_part_0782)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0785 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0786 : MoveTable := (.node moves5_part_0784 moves5_part_0785)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0787 : MoveTable := (.node moves5_part_0783 moves5_part_0786)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0788 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0790 : MoveTable := (.node moves5_part_0788 moves5_part_0789)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0793 : MoveTable := (.node moves5_part_0791 moves5_part_0792)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0794 : MoveTable := (.node moves5_part_0790 moves5_part_0793)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0795 : MoveTable := (.node moves5_part_0787 moves5_part_0794)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0796 : MoveTable := (.node moves5_part_0780 moves5_part_0795)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0799 : MoveTable := (.node moves5_part_0797 moves5_part_0798)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0802 : MoveTable := (.node moves5_part_0800 moves5_part_0801)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0803 : MoveTable := (.node moves5_part_0799 moves5_part_0802)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0805 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0806 : MoveTable := (.node moves5_part_0804 moves5_part_0805)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0809 : MoveTable := (.node moves5_part_0807 moves5_part_0808)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0810 : MoveTable := (.node moves5_part_0806 moves5_part_0809)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0811 : MoveTable := (.node moves5_part_0803 moves5_part_0810)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0814 : MoveTable := (.node moves5_part_0812 moves5_part_0813)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0816 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0817 : MoveTable := (.node moves5_part_0815 moves5_part_0816)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0818 : MoveTable := (.node moves5_part_0814 moves5_part_0817)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0819 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0820 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0821 : MoveTable := (.node moves5_part_0819 moves5_part_0820)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0824 : MoveTable := (.node moves5_part_0822 moves5_part_0823)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0825 : MoveTable := (.node moves5_part_0821 moves5_part_0824)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0826 : MoveTable := (.node moves5_part_0818 moves5_part_0825)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0827 : MoveTable := (.node moves5_part_0811 moves5_part_0826)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0828 : MoveTable := (.node moves5_part_0796 moves5_part_0827)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0,
    -3)), 0x39, 0, 0x191012a847901a64cdd08b16f, 0x620cbad0e38004f885536a5d729256⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0831 : MoveTable := (.node moves5_part_0829 moves5_part_0830)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0, 0x128e0199612b0936a5d093e28,
    0xef14954e6989482c52ad8e19bd0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0834 : MoveTable := (.node moves5_part_0832 moves5_part_0833)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0835 : MoveTable := (.node moves5_part_0831 moves5_part_0834)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0837 : MoveTable := (.leaf (⟨3, 5, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0838 : MoveTable := (.node moves5_part_0836 moves5_part_0837)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0841 : MoveTable := (.node moves5_part_0839 moves5_part_0840)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0842 : MoveTable := (.node moves5_part_0838 moves5_part_0841)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0843 : MoveTable := (.node moves5_part_0835 moves5_part_0842)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0846 : MoveTable := (.node moves5_part_0844 moves5_part_0845)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0849 : MoveTable := (.node moves5_part_0847 moves5_part_0848)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0850 : MoveTable := (.node moves5_part_0846 moves5_part_0849)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0853 : MoveTable := (.node moves5_part_0851 moves5_part_0852)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0856 : MoveTable := (.node moves5_part_0854 moves5_part_0855)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0857 : MoveTable := (.node moves5_part_0853 moves5_part_0856)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0858 : MoveTable := (.node moves5_part_0850 moves5_part_0857)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0859 : MoveTable := (.node moves5_part_0843 moves5_part_0858)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0862 : MoveTable := (.node moves5_part_0860 moves5_part_0861)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0865 : MoveTable := (.node moves5_part_0863 moves5_part_0864)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0866 : MoveTable := (.node moves5_part_0862 moves5_part_0865)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0869 : MoveTable := (.node moves5_part_0867 moves5_part_0868)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0872 : MoveTable := (.node moves5_part_0870 moves5_part_0871)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0873 : MoveTable := (.node moves5_part_0869 moves5_part_0872)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0874 : MoveTable := (.node moves5_part_0866 moves5_part_0873)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0877 : MoveTable := (.node moves5_part_0875 moves5_part_0876)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0880 : MoveTable := (.node moves5_part_0878 moves5_part_0879)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0881 : MoveTable := (.node moves5_part_0877 moves5_part_0880)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0884 : MoveTable := (.node moves5_part_0882 moves5_part_0883)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0887 : MoveTable := (.node moves5_part_0885 moves5_part_0886)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0888 : MoveTable := (.node moves5_part_0884 moves5_part_0887)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0889 : MoveTable := (.node moves5_part_0881 moves5_part_0888)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0890 : MoveTable := (.node moves5_part_0874 moves5_part_0889)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0891 : MoveTable := (.node moves5_part_0859 moves5_part_0890)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0892 : MoveTable := (.node moves5_part_0828 moves5_part_0891)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0893 : MoveTable := (.leaf (⟨10, 5, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (18, -1, 6)), 0x8d, 0x21a13, 0,
    0xaa229a5c82805a362acf2c80772cd3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0894 : MoveTable := (.leaf (⟨0, 7, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6),
    (-6, -6, -17)), 0x1b, 0x58ca, 0, 0xa054caca072216e4c4b3b5cc21b40f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0895 : MoveTable := (.node moves5_part_0893 moves5_part_0894)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0896 : MoveTable := (.leaf (⟨5, 1,
    (1, 0, 0), ((1, -6, -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0,
    0x48e16285e46aeae009949a0ca3c6f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0897 : MoveTable := (.leaf (⟨4, 5, (18, 0, 0), ((-1, 6, -18), (-6, 17,
    6),
    (-18, -6, -1)), 0xe4, 0x210ea, 0, 0xa4495122e96c061b31ea700c59c967⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0898 : MoveTable := (.node moves5_part_0896 moves5_part_0897)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0899 : MoveTable := (.node moves5_part_0895 moves5_part_0898)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0900 : MoveTable := (.leaf (⟨11, 6, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (-6, -17, -6)), 0x72, 0x2074a, 0,
    0x5d121b02b029e6f439b222a373086c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0901 : MoveTable := (.leaf (⟨3, 5, (1, 0, 0), ((1, 6, 18), (6, 17,
    -6), (18,
    -6, 1)), 0x4e, 0xc4e8, 0, 0x38a694ceb6594f834238d2a440937⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0902 : MoveTable := (.node moves5_part_0900 moves5_part_0901)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0903 : MoveTable := (.leaf (⟨6, 0, (1, 0, 0),
    ((1, 18, -6), (-18, -1, -6), (-6, 6, 17)), 0x1b, 0x1d284, 0,
    0x5eb27a4d36a163a0aca61dc428611⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0904 : MoveTable := (.leaf (⟨5, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (18, 1, -6)), 0x8d, 0x2205d, 0, 0x28e1355972238d76452fa050d01ea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0905 : MoveTable := (.node moves5_part_0903 moves5_part_0904)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0906 : MoveTable := (.node moves5_part_0902 moves5_part_0905)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0907 : MoveTable := (.node moves5_part_0899 moves5_part_0906)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0908 : MoveTable := (.leaf (⟨3, 8, (10, 0, 0), ((-17, 6, 6), (6, 18,
    -1), (6, -1, 18)), 0x27, 0x1ab01, 0,
    0x9aeb1b96874a904b39ed80e4c30440⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0909 : MoveTable := (.leaf (⟨11, 10, (9, 0, 0), ((17, -6, 6), (6, 18,
    1), (-6,
    1, 18)), 0x27, 0x108e9, 0, 0x9c6f01a432520eb6d58f2d8d42004e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0910 : MoveTable := (.node moves5_part_0908 moves5_part_0909)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0911 : MoveTable := (.leaf (⟨4, 9, (9, 0,
    0), ((17, 6, -6), (-6, -1, -18), (6, -18, -1)), 0xe4, 0x19115, 0,
    0x3cdb128861649ee42c0955eb635090⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0912 : MoveTable := (.leaf (⟨7, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18),
    (6, -18, 1)), 0xe4, 0x1306c, 0, 0x91a0218181b3dcd4a144ade7459e25⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0913 : MoveTable := (.node moves5_part_0911 moves5_part_0912)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0914 : MoveTable := (.node moves5_part_0910 moves5_part_0913)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0915 : MoveTable := (.leaf (⟨10, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4, 0,
    0x752cd04535b9d939146242c8f81941⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0916 : MoveTable := (.leaf (⟨7, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x93, 0x11163, 0, 0x89d8b214084985690e740d5ed83aea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0917 : MoveTable := (.node moves5_part_0915 moves5_part_0916)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0918 : MoveTable := (.leaf (⟨9, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6c695726c03ceec28a437996142890⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0919 : MoveTable := (.leaf (⟨10, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15),
    (6, 15, -10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0920 : MoveTable := (.node moves5_part_0918 moves5_part_0919)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0921 : MoveTable := (.node moves5_part_0917 moves5_part_0920)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0922 : MoveTable := (.node moves5_part_0914 moves5_part_0921)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0923 : MoveTable := (.node moves5_part_0907 moves5_part_0922)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0924 : MoveTable := (.leaf (⟨3, 16, (14, 0, 0), ((15, -10, 6), (-10,
    -6, 15), (6, 15, 10)), 0xe1, 0x18a54,
    0, 0x7b17198a8db8216a94c80a543248ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0925 : MoveTable := (.leaf (⟨8, 15, (5, 0, 0), ((-15, -6, -10), (10,
    -15,
    -6), (6, 10, -15)), 0x63, 0x18561, 0, 0x2b4495aa873041680dd39323743c95⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0926 : MoveTable := (.node moves5_part_0924 moves5_part_0925)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0927 : MoveTable := (.leaf (⟨11,
    13, (14, 0, 0), ((15, -6, -10), (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0,
    0x1dd6941981a904583c1489daa9c9d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0928 : MoveTable := (.leaf (⟨0, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15),
    (6, -15, -10)), 0xb4, 0x3855, 0, 0x74cb4b21ec8dcf058452682a322546⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0929 : MoveTable := (.node moves5_part_0927 moves5_part_0928)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0930 : MoveTable := (.node moves5_part_0926 moves5_part_0929)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0933 : MoveTable := (.node moves5_part_0931 moves5_part_0932)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0936 : MoveTable := (.node moves5_part_0934 moves5_part_0935)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0937 : MoveTable := (.node moves5_part_0933 moves5_part_0936)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0938 : MoveTable := (.node moves5_part_0930 moves5_part_0937)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0941 : MoveTable := (.node moves5_part_0939 moves5_part_0940)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0944 : MoveTable := (.node moves5_part_0942 moves5_part_0943)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0945 : MoveTable := (.node moves5_part_0941 moves5_part_0944)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0947 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0948 : MoveTable := (.node moves5_part_0946 moves5_part_0947)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0951 : MoveTable := (.node moves5_part_0949 moves5_part_0950)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0952 : MoveTable := (.node moves5_part_0948 moves5_part_0951)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0953 : MoveTable := (.node moves5_part_0945 moves5_part_0952)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0954 : MoveTable := (.node moves5_part_0938 moves5_part_0953)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0955 : MoveTable := (.node moves5_part_0923 moves5_part_0954)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0956 : MoveTable := (.leaf (⟨2, 5, (8, 0, 0),
    ((3, -22, -6), (18, 6, -13), (14, -3, 18)), 0x78, 0xc4e8, 0x88c273220c9a9cf2880d5a644, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0957 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0), ((3, -14, 18), (22, -3,
    -6), (-6, -18, -13)), 0xe1, 0xd898,
    0x3c92f5c142444a4302636382d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0958 : MoveTable := (.node moves5_part_0956 moves5_part_0957)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0959 : MoveTable := (.leaf (⟨2, 22, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (-6, 13, -18)), 0x63, 0x15119, 0x8b00a9950990d62234ee09a0f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0960 : MoveTable := (.leaf (⟨4, 19, (8, 0,
    0), ((3, -6, 22), (18, -13, -6), (-14, -18, -3)), 0xc6, 0x1560c, 0x34c279e699320b505c428d11,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0961 : MoveTable := (.node moves5_part_0959 moves5_part_0960)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0962 : MoveTable := (.node moves5_part_0958 moves5_part_0961)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0963 : MoveTable := (.leaf (⟨9, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)), 0x63,
    0x1ca0a, 0xe02538b25b62f620c70cc89, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0964 : MoveTable := (.leaf (⟨8, 17, (15, 0, 0), ((-3, -18, -14), (-22,
    6,
    -3), (6, 13, -18)), 0x36, 0xd423, 0x49df252c502a09164c26681c3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0965 : MoveTable := (.node moves5_part_0963 moves5_part_0964)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0966 : MoveTable := (.leaf (⟨7, 0, (8,
    0, 0), ((3, 14, -18), (-22, -3, -6), (-6, 18, 13)), 0xe1, 0xc615, 0x9ada12218910dca91e302bcc0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0967 : MoveTable := (.leaf (⟨11, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3, -18)), 0x2d, 0xc15a,
    0x38471641067b9532492b68045, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0968 : MoveTable := (.node moves5_part_0966 moves5_part_0967)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0969 : MoveTable := (.node moves5_part_0965 moves5_part_0968)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0970 : MoveTable := (.node moves5_part_0962 moves5_part_0969)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0971 : MoveTable := (.leaf (⟨6, 15, (7, 0, 0), ((-13,
    18, 6), (6, -3, 22), (18, 14, -3)), 0x72, 0x2046b, 0x61dcd0116182149119f11ca65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0972 : MoveTable := (.leaf (⟨8, 14, (7, 0, 0), ((-13, 6, -18), (18,
    -3, -14), (-6, -22, -3)), 0x72, 0x2205d,
    0x635e450ca0445693ba4130a13, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0973 : MoveTable := (.node moves5_part_0971 moves5_part_0972)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0974 : MoveTable := (.leaf (⟨7, 8, (7, 0, 0), ((-13, -6, 18), (18, 3,
    14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0975 : MoveTable := (.leaf (⟨9, 15, (7, 0,
    0), ((-13, -18, -6), (6, 3, -22), (18, -14, 3)), 0x8d, 0x2074a, 0x6b8ec0ac804a9102ce438bcc2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0976 : MoveTable := (.node moves5_part_0974 moves5_part_0975)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0977 : MoveTable := (.node moves5_part_0973 moves5_part_0976)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0978 : MoveTable := (.leaf (⟨4, 14, (7, 0, 0), ((-13, -6, -18), (18,
    3, -14), (-6, 22, -3)),
    0x27, 0x14a58, 0x5146063da45a51184cc2904ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0979 : MoveTable := (.leaf (⟨6, 11, (16, 0, 0), ((13, 18, -6),
    (18, -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0980 : MoveTable := (.node moves5_part_0978 moves5_part_0979)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0981 : MoveTable := (.leaf (⟨2, 12, (16, 0, 0), ((13, -18, 6), (6, -3,
    -22), (18, 14, 3)), 0x27, 0x1c350,
    0x30d07701af5cd490964c89050, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0982 : MoveTable := (.leaf (⟨10, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6,
    22, -3)), 0x8d, 0xd0d4, 0x888b2c6136a50a9180e19d8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0983 : MoveTable := (.node moves5_part_0981 moves5_part_0982)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0984 : MoveTable := (.node moves5_part_0980 moves5_part_0983)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0985 : MoveTable := (.node moves5_part_0977 moves5_part_0984)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0986 : MoveTable := (.node moves5_part_0970 moves5_part_0985)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0987 : MoveTable := (.leaf (⟨8, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)), 0x2d, 0x202d5,
    0x5a5a02a9f23850c2423371862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0988 : MoveTable := (.leaf (⟨3, 20, (8, 0, 0), ((3, 22, -6), (-18, 6,
    13), (14,
    3, 18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0989 : MoveTable := (.node moves5_part_0987 moves5_part_0988)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0990 : MoveTable := (.leaf (⟨9, 6, (8, 0, 0),
    ((3, 6, 22), (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0x8b44929267721925bc0181943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0991 : MoveTable := (.leaf (⟨10, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13, 18)), 0x36, 0x2a318,
    0x9a0a98818a58a4383c263b88d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0992 : MoveTable := (.node moves5_part_0990 moves5_part_0991)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0993 : MoveTable := (.node moves5_part_0989 moves5_part_0992)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0994 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((3, -18, 14),
    (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0x509704bcf2244a870da009993, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0995 : MoveTable := (.leaf (⟨5, 16,
    (8, 0, 0), ((3, -6, -22), (14, 18, -3), (18, -13, 6)), 0x9c, 0x284cc,
    0x40e2d330a474d3212cef0060a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0996 : MoveTable := (.node moves5_part_0994 moves5_part_0995)
/-- Generated certificate helper. -/
noncomputable def moves5_part_0997 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (18, 6, 13)), 0xe1, 0x28711, 0x8a1a32988c4ba5301e0252c2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0998 : MoveTable := (.leaf (⟨4, 4, (8, 0, 0),
    ((3, -14, -18), (6, 18, -13), (-22, 3, -6)), 0x87, 0x23a42, 0x3b9488b1227acc02902d84a63,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_0999 : MoveTable := (.node moves5_part_0997 moves5_part_0998)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1000 : MoveTable := (.node moves5_part_0996 moves5_part_0999)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1001 : MoveTable := (.node moves5_part_0993 moves5_part_1000)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1003 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1004 : MoveTable := (.node moves5_part_1002 moves5_part_1003)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1006 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1007 : MoveTable := (.node moves5_part_1005 moves5_part_1006)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1008 : MoveTable := (.node moves5_part_1004 moves5_part_1007)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1011 : MoveTable := (.node moves5_part_1009 moves5_part_1010)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1014 : MoveTable := (.node moves5_part_1012 moves5_part_1013)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1015 : MoveTable := (.node moves5_part_1011 moves5_part_1014)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1016 : MoveTable := (.node moves5_part_1008 moves5_part_1015)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1017 : MoveTable := (.node moves5_part_1001 moves5_part_1016)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1018 : MoveTable := (.node moves5_part_0986 moves5_part_1017)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1019 : MoveTable := (.node moves5_part_0955 moves5_part_1018)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1020 : MoveTable := (.node moves5_part_0892 moves5_part_1019)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1021 : MoveTable := (.node moves5_part_0765 moves5_part_1020)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1022 : MoveTable := (.node moves5_part_0510 moves5_part_1021)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1023 : MoveTable := (.leaf (⟨2, 2,
    (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x795030442b53a0994d84688c7,
    0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2,
    -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801, 0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1025 : MoveTable := (.node moves5_part_1023 moves5_part_1024)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1118b920e66a93319600885ee, 0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0),
    ((1, 2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0x22c4c41a4754da9004ae1be11,
    0xb06f16cd6780128649c2312b478d45⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1028 : MoveTable := (.node moves5_part_1026 moves5_part_1027)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1029 : MoveTable := (.node moves5_part_1025 moves5_part_1028)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1032 : MoveTable := (.node moves5_part_1030 moves5_part_1031)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1035 : MoveTable := (.node moves5_part_1033 moves5_part_1034)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1036 : MoveTable := (.node moves5_part_1032 moves5_part_1035)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1037 : MoveTable := (.node moves5_part_1029 moves5_part_1036)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1040 : MoveTable := (.node moves5_part_1038 moves5_part_1039)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1041 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1043 : MoveTable := (.node moves5_part_1041 moves5_part_1042)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1044 : MoveTable := (.node moves5_part_1040 moves5_part_1043)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1047 : MoveTable := (.node moves5_part_1045 moves5_part_1046)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1050 : MoveTable := (.node moves5_part_1048 moves5_part_1049)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1051 : MoveTable := (.node moves5_part_1047 moves5_part_1050)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1052 : MoveTable := (.node moves5_part_1044 moves5_part_1051)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1053 : MoveTable := (.node moves5_part_1037 moves5_part_1052)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1056 : MoveTable := (.node moves5_part_1054 moves5_part_1055)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1058 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1059 : MoveTable := (.node moves5_part_1057 moves5_part_1058)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1060 : MoveTable := (.node moves5_part_1056 moves5_part_1059)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1061 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1063 : MoveTable := (.node moves5_part_1061 moves5_part_1062)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1066 : MoveTable := (.node moves5_part_1064 moves5_part_1065)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1067 : MoveTable := (.node moves5_part_1063 moves5_part_1066)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1068 : MoveTable := (.node moves5_part_1060 moves5_part_1067)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1071 : MoveTable := (.node moves5_part_1069 moves5_part_1070)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1073 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1074 : MoveTable := (.node moves5_part_1072 moves5_part_1073)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1075 : MoveTable := (.node moves5_part_1071 moves5_part_1074)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1076 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1078 : MoveTable := (.node moves5_part_1076 moves5_part_1077)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1081 : MoveTable := (.node moves5_part_1079 moves5_part_1080)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1082 : MoveTable := (.node moves5_part_1078 moves5_part_1081)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1083 : MoveTable := (.node moves5_part_1075 moves5_part_1082)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1084 : MoveTable := (.node moves5_part_1068 moves5_part_1083)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1085 : MoveTable := (.node moves5_part_1053 moves5_part_1084)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0x289471a08169a405be2c74133,
    0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1088 : MoveTable := (.node moves5_part_1086 moves5_part_1087)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4, 0, 3)), 0xc6, 0, 0x3a84509103048cd9a60e645eb, 0x958a475da954e2113e0038eb432d88⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1090 : MoveTable := (.leaf (⟨8, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0,
    0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1091 : MoveTable := (.node moves5_part_1089 moves5_part_1090)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1092 : MoveTable := (.node moves5_part_1088 moves5_part_1091)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0, 0), (0,
    4, -3), (0, -3, -4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3,
    -4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0, 0xb5e9594e11010675a5486082e698af⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1095 : MoveTable := (.node moves5_part_1093 moves5_part_1094)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1098 : MoveTable := (.node moves5_part_1096 moves5_part_1097)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1099 : MoveTable := (.node moves5_part_1095 moves5_part_1098)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1100 : MoveTable := (.node moves5_part_1092 moves5_part_1099)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1101 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1103 : MoveTable := (.node moves5_part_1101 moves5_part_1102)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1106 : MoveTable := (.node moves5_part_1104 moves5_part_1105)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1107 : MoveTable := (.node moves5_part_1103 moves5_part_1106)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1110 : MoveTable := (.node moves5_part_1108 moves5_part_1109)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1113 : MoveTable := (.node moves5_part_1111 moves5_part_1112)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1114 : MoveTable := (.node moves5_part_1110 moves5_part_1113)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1115 : MoveTable := (.node moves5_part_1107 moves5_part_1114)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1116 : MoveTable := (.node moves5_part_1100 moves5_part_1115)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1117 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1119 : MoveTable := (.node moves5_part_1117 moves5_part_1118)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1122 : MoveTable := (.node moves5_part_1120 moves5_part_1121)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1123 : MoveTable := (.node moves5_part_1119 moves5_part_1122)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1126 : MoveTable := (.node moves5_part_1124 moves5_part_1125)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1128 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1129 : MoveTable := (.node moves5_part_1127 moves5_part_1128)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1130 : MoveTable := (.node moves5_part_1126 moves5_part_1129)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1131 : MoveTable := (.node moves5_part_1123 moves5_part_1130)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1134 : MoveTable := (.node moves5_part_1132 moves5_part_1133)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1137 : MoveTable := (.node moves5_part_1135 moves5_part_1136)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1138 : MoveTable := (.node moves5_part_1134 moves5_part_1137)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1141 : MoveTable := (.node moves5_part_1139 moves5_part_1140)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1143 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1144 : MoveTable := (.node moves5_part_1142 moves5_part_1143)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1145 : MoveTable := (.node moves5_part_1141 moves5_part_1144)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1146 : MoveTable := (.node moves5_part_1138 moves5_part_1145)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1147 : MoveTable := (.node moves5_part_1131 moves5_part_1146)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1148 : MoveTable := (.node moves5_part_1116 moves5_part_1147)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1149 : MoveTable := (.node moves5_part_1085 moves5_part_1148)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1150 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((-1, 18, 6), (6, 6,
    -17), (-18, 1, -6)), 0x27,
    0x298d0, 0, 0x2340c29ab30c1124bceaa0e365bae2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1151 : MoveTable := (.leaf (⟨2, 6, (1, 0, 0), ((1, -18, 6), (18,
    -1, -6), (-6, -6, -17)), 0x4e, 0x4ad1, 0, 0x15d8a190d1939a879e6500614aaec9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1152 : MoveTable := (.node moves5_part_1150 moves5_part_1151)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1153 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((-1, 6, 18), (6, -17,
    6), (18, 6, -1)), 0x4e, 0x14741, 0,
    0x40295089a76262f219d7828ab1ca76⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1154 : MoveTable := (.leaf (⟨7, 6, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (-6,
    17, 6)), 0x8d, 0x2046b, 0, 0x854160a68b7cce5935c860c46bc544⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1155 : MoveTable := (.node moves5_part_1153 moves5_part_1154)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1156 : MoveTable := (.node moves5_part_1152 moves5_part_1155)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1157 : MoveTable := (.leaf (⟨7, 2,
    (1, 0, 0), ((1, 6, -18), (-6, -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1158 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6),
    (-18, 6, -1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1159 : MoveTable := (.node moves5_part_1157 moves5_part_1158)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1160 : MoveTable := (.leaf (⟨10, 0,
    (1, 0, 0), ((1, 18, -6), (-18, -1, -6), (-6, 6, 17)), 0x1b, 0x1d284, 0,
    0x5eb27a4d36a163a0aca61dc428611⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1161 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (18, 1, -6)), 0x8d, 0x2205d, 0, 0x28e1355972238d76452fa050d01ea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1162 : MoveTable := (.node moves5_part_1160 moves5_part_1161)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1163 : MoveTable := (.node moves5_part_1159 moves5_part_1162)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1164 : MoveTable := (.node moves5_part_1156 moves5_part_1163)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1165 : MoveTable := (.leaf (⟨10, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1166 : MoveTable := (.leaf (⟨3, 10, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18),
    (-6, -18, -1)), 0xe4, 0x2a63, 0, 0x310a2b3a806b2af51d0bb8e618ca09⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1167 : MoveTable := (.node moves5_part_1165 moves5_part_1166)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1168 : MoveTable := (.leaf (⟨4, 10,
    (9, 0, 0), ((17, 6, -6), (6, 1, 18), (-6, 18, 1)), 0x1b, 0x270d, 0,
    0x51d6114867d58d5a0ea4c2510cc77⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1169 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (6, 1, -18)), 0x72, 0x22ec, 0, 0xb1686011c2ab5ec429678ce1748e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1170 : MoveTable := (.node moves5_part_1168 moves5_part_1169)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1171 : MoveTable := (.node moves5_part_1167 moves5_part_1170)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1172 : MoveTable := (.leaf (⟨7,
    12, (5, 0, 0), ((-15, -10, -6), (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x6424f1d576a11b7898e14a80e98905⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1173 : MoveTable := (.leaf (⟨10, 17, (14, 0, 0), ((15, 6, -10), (6,
    10, 15),
    (10, -15, 6)), 0x93, 0x11163, 0, 0x89d8b214084985690e740d5ed83aea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1174 : MoveTable := (.node moves5_part_1172 moves5_part_1173)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1175 : MoveTable := (.leaf (⟨6, 19,
    (5, 0, 0), ((-15, 6, -10), (-10, -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0,
    0x48cc0534959044b85cf1451937bac5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1176 : MoveTable := (.leaf (⟨11, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1177 : MoveTable := (.node moves5_part_1175 moves5_part_1176)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1178 : MoveTable := (.node moves5_part_1174 moves5_part_1177)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1179 : MoveTable := (.node moves5_part_1171 moves5_part_1178)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1180 : MoveTable := (.node moves5_part_1164 moves5_part_1179)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1181 : MoveTable := (.leaf (⟨1, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15), (-6, -15, -10)), 0xe1,
    0x18a54, 0, 0x7b17198a8db8216a94c80a543248ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1182 : MoveTable := (.leaf (⟨9, 15, (14, 0, 0), ((15, 6, 10),
    (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0, 0x2b4495aa873041680dd39323743c95⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1183 : MoveTable := (.node moves5_part_1181 moves5_part_1182)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1184 : MoveTable := (.leaf (⟨5, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b, 0,
    0x2410a585e690ca2bb0f3b01c9a55b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1185 : MoveTable := (.leaf (⟨4, 19, (14, 0, 0), ((15, 10, -6), (10,
    -6, 15),
    (-6, 15, 10)), 0xb4, 0x3855, 0, 0x74cb4b21ec8dcf058452682a322546⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1186 : MoveTable := (.node moves5_part_1184 moves5_part_1185)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1187 : MoveTable := (.node moves5_part_1183 moves5_part_1186)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1188 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1190 : MoveTable := (.node moves5_part_1188 moves5_part_1189)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1193 : MoveTable := (.node moves5_part_1191 moves5_part_1192)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1194 : MoveTable := (.node moves5_part_1190 moves5_part_1193)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1195 : MoveTable := (.node moves5_part_1187 moves5_part_1194)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1198 : MoveTable := (.node moves5_part_1196 moves5_part_1197)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1201 : MoveTable := (.node moves5_part_1199 moves5_part_1200)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1202 : MoveTable := (.node moves5_part_1198 moves5_part_1201)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1204 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1205 : MoveTable := (.node moves5_part_1203 moves5_part_1204)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1208 : MoveTable := (.node moves5_part_1206 moves5_part_1207)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1209 : MoveTable := (.node moves5_part_1205 moves5_part_1208)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1210 : MoveTable := (.node moves5_part_1202 moves5_part_1209)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1211 : MoveTable := (.node moves5_part_1195 moves5_part_1210)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1212 : MoveTable := (.node moves5_part_1180 moves5_part_1211)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1213 : MoveTable := (.leaf (⟨9, 19, (8, 0, 0),
    ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0x688063a5f362e5020c31521c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1214 : MoveTable := (.leaf (⟨5, 3, (15, 0, 0), ((-3, 14, -18), (6, 18,
    13), (-22, 3, 6)), 0xd2, 0x4ad1,
    0x2bd525b520430e1189c68cc90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1215 : MoveTable := (.node moves5_part_1213 moves5_part_1214)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1216 : MoveTable := (.leaf (⟨5, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1217 : MoveTable := (.leaf (⟨0, 19, (15, 0,
    0), ((-3, 6, -22), (-18, 13, 6), (14, 18, 3)), 0xc6, 0x1560c, 0x34c279e699320b505c428d11,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1218 : MoveTable := (.node moves5_part_1216 moves5_part_1217)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1219 : MoveTable := (.node moves5_part_1215 moves5_part_1218)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1220 : MoveTable := (.leaf (⟨3, 23, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (-18, -13, -6)),
    0x36, 0x1d811, 0x89e35c88e545b09a4e6030a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1221 : MoveTable := (.leaf (⟨7, 21, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (-22, 6, -3)), 0x6c, 0x56a1, 0x591d042831324136c8a278d87, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1222 : MoveTable := (.node moves5_part_1220 moves5_part_1221)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1223 : MoveTable := (.leaf (⟨7,
    3, (8, 0, 0), ((3, 14, -18), (-6, 18, 13), (22, 3, 6)), 0x87, 0x429d,
    0x929e5025ab09d888127133843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1224 : MoveTable := (.leaf (⟨7, 23, (15, 0, 0), ((-3, -22, -6), (14,
    3, -18),
    (18, -6, 13)), 0xe1, 0x1d508, 0x10c2f939648c14d33128994e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1225 : MoveTable := (.node moves5_part_1223 moves5_part_1224)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1226 : MoveTable := (.node moves5_part_1222 moves5_part_1225)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1227 : MoveTable := (.node moves5_part_1219 moves5_part_1226)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1228 : MoveTable := (.leaf (⟨10, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1229 : MoveTable := (.leaf (⟨9, 14, (16, 0, 0), ((13, -6, 18), (-18,
    3, 14), (6,
    22, 3)), 0x72, 0x2205d, 0x635e450ca0445693ba4130a13, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1230 : MoveTable := (.node moves5_part_1228 moves5_part_1229)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1231 : MoveTable := (.leaf (⟨8, 10, (16, 0, 0),
    ((13, 6, -18), (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1232 : MoveTable := (.leaf (⟨4, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x9c0521a0c54a96e035817c487, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1233 : MoveTable := (.node moves5_part_1231 moves5_part_1232)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1234 : MoveTable := (.node moves5_part_1230 moves5_part_1233)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1235 : MoveTable := (.leaf (⟨10, 12, (16, 0, 0), ((13, 6, 18),
    (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x418e36b9e052d338c8418148c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1236 : MoveTable := (.leaf (⟨4, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1237 : MoveTable := (.node moves5_part_1235 moves5_part_1236)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1238 : MoveTable := (.leaf (⟨3, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0x30d07701af5cd490964c89050, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1239 : MoveTable := (.leaf (⟨6, 12, (16, 0,
    0), ((13, -6, -18), (6, 22, -3), (18, -3, 14)), 0xb1, 0x1c445, 0x19cc803dcd9a56a610b008a51,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1240 : MoveTable := (.node moves5_part_1238 moves5_part_1239)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1241 : MoveTable := (.node moves5_part_1237 moves5_part_1240)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1242 : MoveTable := (.node moves5_part_1234 moves5_part_1241)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1243 : MoveTable := (.node moves5_part_1227 moves5_part_1242)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1244 : MoveTable := (.leaf (⟨9, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6,
    -18, 13)), 0x4b, 0x2205d, 0x52de3321d02152d04672608e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1245 : MoveTable := (.leaf (⟨8, 5, (8, 0, 0), ((3, 22,
    -6), (18, -6, -13), (14, 3, 18)), 0x87, 0x210ea, 0x3410c8846773e6a91169034a2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1246 : MoveTable := (.node moves5_part_1244 moves5_part_1245)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1247 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (18, 13, -6)), 0x9c, 0x23a42,
    0x938aa10e006adf1430e698524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1248 : MoveTable := (.leaf (⟨3, 3, (8, 0, 0), ((3, 18, -14), (-6, -13,
    -18),
    (22, -6, -3)), 0xc6, 0x2074a, 0x6ac097964a41d8174464140d3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1249 : MoveTable := (.node moves5_part_1247 moves5_part_1248)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1250 : MoveTable := (.node moves5_part_1246 moves5_part_1249)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1251 : MoveTable := (.leaf (⟨1,
    17, (15, 0, 0), ((-3, 18, -14), (-22, -6, -3), (6, -13, -18)), 0x63, 0x29622,
    0x509704bcf2244a870da009993, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1252 : MoveTable := (.leaf (⟨0, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18,
    -13, 6)), 0x63, 0x2b214, 0x5924e0bc436c1512a00c39a69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1253 : MoveTable := (.node moves5_part_1251 moves5_part_1252)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1254 : MoveTable := (.leaf (⟨7, 16, (15, 0, 0),
    ((-3, 22, -6), (-14, 3, 18), (-18, -6, -13)), 0xe1, 0x28711, 0x8a1a32988c4ba5301e0252c2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1255 : MoveTable := (.leaf (⟨6, 3, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (-22, 3, -6)), 0x78, 0x20a99,
    0x352b93d456202710cce9c604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1256 : MoveTable := (.node moves5_part_1254 moves5_part_1255)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1257 : MoveTable := (.node moves5_part_1253 moves5_part_1256)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1258 : MoveTable := (.node moves5_part_1250 moves5_part_1257)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1259 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1261 : MoveTable := (.node moves5_part_1259 moves5_part_1260)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1264 : MoveTable := (.node moves5_part_1262 moves5_part_1263)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1265 : MoveTable := (.node moves5_part_1261 moves5_part_1264)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1267 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1268 : MoveTable := (.node moves5_part_1266 moves5_part_1267)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1269 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1271 : MoveTable := (.node moves5_part_1269 moves5_part_1270)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1272 : MoveTable := (.node moves5_part_1268 moves5_part_1271)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1273 : MoveTable := (.node moves5_part_1265 moves5_part_1272)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1274 : MoveTable := (.node moves5_part_1258 moves5_part_1273)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1275 : MoveTable := (.node moves5_part_1243 moves5_part_1274)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1276 : MoveTable := (.node moves5_part_1212 moves5_part_1275)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1277 : MoveTable := (.node moves5_part_1149 moves5_part_1276)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x68540240495be489c5c7618a3, 0x22aefad0b24ac730b22d320ee85802⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1279 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0),
    ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x21a951bcaa9304e041090da379b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1280 : MoveTable := (.node moves5_part_1278 moves5_part_1279)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63, 0x1118b920e66a93319600885ee,
    0x6dd76386714c100730527d54629074⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2,
    -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1283 : MoveTable := (.node moves5_part_1281 moves5_part_1282)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1284 : MoveTable := (.node moves5_part_1280 moves5_part_1283)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1286 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1287 : MoveTable := (.node moves5_part_1285 moves5_part_1286)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1288 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1290 : MoveTable := (.node moves5_part_1288 moves5_part_1289)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1291 : MoveTable := (.node moves5_part_1287 moves5_part_1290)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1292 : MoveTable := (.node moves5_part_1284 moves5_part_1291)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1295 : MoveTable := (.node moves5_part_1293 moves5_part_1294)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1298 : MoveTable := (.node moves5_part_1296 moves5_part_1297)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1299 : MoveTable := (.node moves5_part_1295 moves5_part_1298)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1301 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1302 : MoveTable := (.node moves5_part_1300 moves5_part_1301)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1303 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1305 : MoveTable := (.node moves5_part_1303 moves5_part_1304)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1306 : MoveTable := (.node moves5_part_1302 moves5_part_1305)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1307 : MoveTable := (.node moves5_part_1299 moves5_part_1306)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1308 : MoveTable := (.node moves5_part_1292 moves5_part_1307)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1311 : MoveTable := (.node moves5_part_1309 moves5_part_1310)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1314 : MoveTable := (.node moves5_part_1312 moves5_part_1313)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1315 : MoveTable := (.node moves5_part_1311 moves5_part_1314)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1318 : MoveTable := (.node moves5_part_1316 moves5_part_1317)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1321 : MoveTable := (.node moves5_part_1319 moves5_part_1320)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1322 : MoveTable := (.node moves5_part_1318 moves5_part_1321)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1323 : MoveTable := (.node moves5_part_1315 moves5_part_1322)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1324 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1326 : MoveTable := (.node moves5_part_1324 moves5_part_1325)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1329 : MoveTable := (.node moves5_part_1327 moves5_part_1328)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1330 : MoveTable := (.node moves5_part_1326 moves5_part_1329)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1331 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1333 : MoveTable := (.node moves5_part_1331 moves5_part_1332)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1336 : MoveTable := (.node moves5_part_1334 moves5_part_1335)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1337 : MoveTable := (.node moves5_part_1333 moves5_part_1336)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1338 : MoveTable := (.node moves5_part_1330 moves5_part_1337)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1339 : MoveTable := (.node moves5_part_1323 moves5_part_1338)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1340 : MoveTable := (.node moves5_part_1308 moves5_part_1339)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0,
    0x500473046b64ca483d286c5d2, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0),
    ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911,
    0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1343 : MoveTable := (.node moves5_part_1341 moves5_part_1342)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0, 0x1acc111d4024cac8a24f741a9, 0xb54277cd885c24233684182372a5ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1345 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0,
    0x3880a58c262166c93a2d425f0, 0x4dd4070cb1236861424b99d15659e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1346 : MoveTable := (.node moves5_part_1344 moves5_part_1345)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1347 : MoveTable := (.node moves5_part_1343 moves5_part_1346)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1348 : MoveTable := (.leaf (⟨4,
    4, (0, 4, 0), ((5, 0, 0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x9a570ba154639afac6d231c8510c01⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4,
    -3)), 0x72, 0, 0x5216919c04635cf14a6134225, 0x1942701844946d57b9ac4428954eeb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1350 : MoveTable := (.node moves5_part_1348 moves5_part_1349)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1353 : MoveTable := (.node moves5_part_1351 moves5_part_1352)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1354 : MoveTable := (.node moves5_part_1350 moves5_part_1353)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1355 : MoveTable := (.node moves5_part_1347 moves5_part_1354)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1356 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1358 : MoveTable := (.node moves5_part_1356 moves5_part_1357)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1361 : MoveTable := (.node moves5_part_1359 moves5_part_1360)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1362 : MoveTable := (.node moves5_part_1358 moves5_part_1361)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1365 : MoveTable := (.node moves5_part_1363 moves5_part_1364)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1368 : MoveTable := (.node moves5_part_1366 moves5_part_1367)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1369 : MoveTable := (.node moves5_part_1365 moves5_part_1368)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1370 : MoveTable := (.node moves5_part_1362 moves5_part_1369)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1371 : MoveTable := (.node moves5_part_1355 moves5_part_1370)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1372 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1374 : MoveTable := (.node moves5_part_1372 moves5_part_1373)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1377 : MoveTable := (.node moves5_part_1375 moves5_part_1376)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1378 : MoveTable := (.node moves5_part_1374 moves5_part_1377)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1381 : MoveTable := (.node moves5_part_1379 moves5_part_1380)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1383 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1384 : MoveTable := (.node moves5_part_1382 moves5_part_1383)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1385 : MoveTable := (.node moves5_part_1381 moves5_part_1384)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1386 : MoveTable := (.node moves5_part_1378 moves5_part_1385)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1387 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1389 : MoveTable := (.node moves5_part_1387 moves5_part_1388)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1392 : MoveTable := (.node moves5_part_1390 moves5_part_1391)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1393 : MoveTable := (.node moves5_part_1389 moves5_part_1392)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1396 : MoveTable := (.node moves5_part_1394 moves5_part_1395)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1398 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1399 : MoveTable := (.node moves5_part_1397 moves5_part_1398)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1400 : MoveTable := (.node moves5_part_1396 moves5_part_1399)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1401 : MoveTable := (.node moves5_part_1393 moves5_part_1400)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1402 : MoveTable := (.node moves5_part_1386 moves5_part_1401)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1403 : MoveTable := (.node moves5_part_1371 moves5_part_1402)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1404 : MoveTable := (.node moves5_part_1340 moves5_part_1403)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1405 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 18, 6), (-18, 1,
    -6), (-6, -6, 17)), 0x4e,
    0x2885a, 0, 0x3c6d30ad72cd315b88881eb253281⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1406 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, -18, 6), (-6,
    -6, -17), (-18, 1, 6)), 0xd8, 0x14a58, 0, 0xd1a8380558b1e9712e619670b2a4b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1407 : MoveTable := (.node moves5_part_1405 moves5_part_1406)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1408 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 6, 18), (-18, -6,
    1), (-6, 17, -6)), 0x72, 0x5313, 0,
    0x64827a41554388b8cd25136efb00c3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1409 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (6,
    -17, -6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1410 : MoveTable := (.node moves5_part_1408 moves5_part_1409)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1411 : MoveTable := (.node moves5_part_1407 moves5_part_1410)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1412 : MoveTable := (.leaf (⟨3,
    2, (1, 0, 0), ((1, 6, -18), (-6, -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1413 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -6, -18), (-18,
    6, -1),
    (-6, -17, 6)), 0x8d, 0x56a1, 0, 0xaaa143864c591c82a671198167dda2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1414 : MoveTable := (.node moves5_part_1412 moves5_part_1413)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1415 : MoveTable := (.leaf (⟨10, 7,
    (1, 0, 0), ((1, 18, -6), (18, 1, 6), (6, -6, -17)), 0xe4, 0x545c, 0,
    0x3c2556283472d0499629781a311af6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1416 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -18, -6), (-18,
    -1, 6),
    (-6, 6, -17)), 0xb1, 0x284cc, 0, 0xbd84668de08a665411cb0d18a954f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1417 : MoveTable := (.node moves5_part_1415 moves5_part_1416)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1418 : MoveTable := (.node moves5_part_1414 moves5_part_1417)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1419 : MoveTable := (.node moves5_part_1411 moves5_part_1418)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1420 : MoveTable := (.leaf (⟨11, 8, (9, 0, 0), ((17, -6, -6), (-6,
    -18, 1), (-6, 1, -18)), 0x27, 0x1ab01, 0,
    0x9aeb1b96874a904b39ed80e4c30440⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1421 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (6,
    -1, -18)), 0x8d, 0x13a21, 0, 0x100c1932037b6ce4112aa1ee5ac66b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1422 : MoveTable := (.node moves5_part_1420 moves5_part_1421)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1423 : MoveTable := (.leaf (⟨9, 8, (10,
    0, 0), ((-17, -6, 6), (6, 1, 18), (6, -18, -1)), 0xb1, 0x1a14c, 0,
    0x895679d2b751128736cf6046080a46⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1424 : MoveTable := (.leaf (⟨5, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (-6, -1, 18)), 0x27, 0x14e5, 0, 0x4c50b49141ad2a731b1394c17d497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1425 : MoveTable := (.node moves5_part_1423 moves5_part_1424)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1426 : MoveTable := (.node moves5_part_1422 moves5_part_1425)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1427 : MoveTable := (.leaf (⟨0,
    15, (14, 0, 0), ((15, 10, 6), (-10, 6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0,
    0x7deac2491198dd0b0406524eda1562⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1428 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, 6, -10), (10,
    -15, 6),
    (6, 10, 15)), 0x63, 0x1832a, 0, 0x1c96cb42af6d2e43c426981092a84e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1429 : MoveTable := (.node moves5_part_1427 moves5_part_1428)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1430 : MoveTable := (.leaf (⟨4, 18,
    (5, 0, 0), ((-15, 6, -10), (6, -10, -15), (10, 15, -6)), 0x39, 0xa12b, 0,
    0x59c4343c168942a9d0954c1b773246⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1431 : MoveTable := (.leaf (⟨5, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1432 : MoveTable := (.node moves5_part_1430 moves5_part_1431)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1433 : MoveTable := (.node moves5_part_1429 moves5_part_1432)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1434 : MoveTable := (.node moves5_part_1426 moves5_part_1433)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1435 : MoveTable := (.node moves5_part_1419 moves5_part_1434)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1436 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (6, 15, 10)), 0x4b,
    0x3855, 0, 0x525c014ca834427252ed831f2a8ecb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1437 : MoveTable := (.leaf (⟨0, 12, (5, 0, 0), ((-15, -6, -10),
    (-10, 15, 6), (-6, -10, 15)), 0x9c, 0x3362, 0, 0x138aa42660098f1b91b4abed05b072⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1438 : MoveTable := (.node moves5_part_1436 moves5_part_1437)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1439 : MoveTable := (.leaf (⟨5, 18, (14, 0, 0), ((15, -6, -10), (-6,
    10, -15), (-10, -15, -6)), 0xc6, 0x11163, 0,
    0x919cc6dd30256740aa250590f10d67⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1440 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10),
    (10, -6, 15)), 0x2d, 0x1181d, 0, 0x65cd0925cdad0935143178ec702d02⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1441 : MoveTable := (.node moves5_part_1439 moves5_part_1440)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1442 : MoveTable := (.node moves5_part_1438 moves5_part_1441)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1443 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1445 : MoveTable := (.node moves5_part_1443 moves5_part_1444)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1448 : MoveTable := (.node moves5_part_1446 moves5_part_1447)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1449 : MoveTable := (.node moves5_part_1445 moves5_part_1448)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1450 : MoveTable := (.node moves5_part_1442 moves5_part_1449)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1453 : MoveTable := (.node moves5_part_1451 moves5_part_1452)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1456 : MoveTable := (.node moves5_part_1454 moves5_part_1455)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1457 : MoveTable := (.node moves5_part_1453 moves5_part_1456)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1459 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1460 : MoveTable := (.node moves5_part_1458 moves5_part_1459)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1463 : MoveTable := (.node moves5_part_1461 moves5_part_1462)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1464 : MoveTable := (.node moves5_part_1460 moves5_part_1463)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1465 : MoveTable := (.node moves5_part_1457 moves5_part_1464)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1466 : MoveTable := (.node moves5_part_1450 moves5_part_1465)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1467 : MoveTable := (.node moves5_part_1435 moves5_part_1466)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1468 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1469 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, -14, 18), (-22, 3,
    6), (6, 18, 13)), 0x1e, 0x15843,
    0x454c44d255c84309e047b4ce, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1470 : MoveTable := (.node moves5_part_1468 moves5_part_1469)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1471 : MoveTable := (.leaf (⟨1, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1472 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0),
    ((-3, 6, -22), (14, 18, 3), (-18, 13, 6)), 0xc9, 0x1c445, 0x14060915ca7c5ab492613990c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1473 : MoveTable := (.node moves5_part_1471 moves5_part_1472)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1474 : MoveTable := (.node moves5_part_1470 moves5_part_1473)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1475 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)), 0x9c,
    0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1476 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1, 0x591d042831324136c8a278d87, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1477 : MoveTable := (.node moves5_part_1475 moves5_part_1476)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1478 : MoveTable := (.leaf (⟨6, 21,
    (15, 0, 0), ((-3, -14, 18), (6, -18, -13), (22, 3, 6)), 0xd2, 0x545c,
    0x72e040a22a01a697958d3c862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1479 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 22, 6), (-14, -3,
    18), (18,
    -6, 13)), 0xb4, 0x1c350, 0x18810749456bd713cd09610c1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1480 : MoveTable := (.node moves5_part_1478 moves5_part_1479)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1481 : MoveTable := (.node moves5_part_1477 moves5_part_1480)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1482 : MoveTable := (.node moves5_part_1474 moves5_part_1481)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1483 : MoveTable := (.leaf (⟨11, 13, (16, 0, 0), ((13, -18, -6), (18,
    14, -3), (-6, 3, -22)), 0x1b, 0x210ea,
    0x70dec21d2292968315b004e21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1484 : MoveTable := (.leaf (⟨5, 9, (7, 0, 0), ((-13, 6, -18), (6, 22,
    3), (-18,
    3, 14)), 0x4e, 0x284cc, 0x94e26504055bd091418321dcd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1485 : MoveTable := (.node moves5_part_1483 moves5_part_1484)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1486 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0),
    ((-13, -6, 18), (-18, -3, -14), (-6, 22, 3)), 0x27, 0x2a80b, 0x14e5030ca85a5ca7b0803b621, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1487 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x9c0521a0c54a96e035817c487, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1488 : MoveTable := (.node moves5_part_1486 moves5_part_1487)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1489 : MoveTable := (.node moves5_part_1485 moves5_part_1488)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1490 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 6, 18),
    (18, 3, -14), (6, -22, 3)), 0x8d, 0x15843, 0x40ca684e424ad4e63c0469c31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1491 : MoveTable := (.leaf (⟨5, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1492 : MoveTable := (.node moves5_part_1490 moves5_part_1491)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1493 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, 18, -6), (-18,
    -14, -3), (-6, 3, 22)), 0x1b, 0x15119, 0x1990598a125b92a21df16040d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1494 : MoveTable := (.leaf (⟨11, 9, (16,
    0, 0), ((13, -6, -18), (-6, -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1495 : MoveTable := (.node moves5_part_1493 moves5_part_1494)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1496 : MoveTable := (.node moves5_part_1492 moves5_part_1495)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1497 : MoveTable := (.node moves5_part_1489 moves5_part_1496)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1498 : MoveTable := (.node moves5_part_1482 moves5_part_1497)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1499 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13),
    (-22, -3, 6)), 0x78, 0x284cc, 0x5222122e0e301332bdac91c43, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1500 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0),
    ((-3, -22, 6), (14, 3, 18), (-18, 6, 13)), 0xe1, 0x232a8, 0x2c94e808037b62b99d2823026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1501 : MoveTable := (.node moves5_part_1499 moves5_part_1500)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1502 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (18, 13, -6)), 0x9c, 0x23a42,
    0x938aa10e006adf1430e698524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1503 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (6,
    13, 18)), 0x36, 0x2a318, 0x9a0a98818a58a4383c263b88d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1504 : MoveTable := (.node moves5_part_1502 moves5_part_1503)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1505 : MoveTable := (.node moves5_part_1501 moves5_part_1504)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1506 : MoveTable := (.leaf (⟨6, 21,
    (15, 0, 0), ((-3, 18, -14), (6, -13, -18), (22, 6, 3)), 0xc6, 0x282a3,
    0x405515b89004cc961de3289b2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1507 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14,
    18, -3)), 0x93, 0x2205d, 0x585f3248068352c3a05128dca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1508 : MoveTable := (.node moves5_part_1506 moves5_part_1507)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1509 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0),
    ((3, -22, 6), (14, -3, -18), (-18, -6, -13)), 0xb4, 0x2074a, 0x6a62221cb3449cc099e35a810, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1510 : MoveTable := (.leaf (⟨1, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a,
    0xc50a741649a406188f2635e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1511 : MoveTable := (.node moves5_part_1509 moves5_part_1510)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1512 : MoveTable := (.node moves5_part_1508 moves5_part_1511)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1513 : MoveTable := (.node moves5_part_1505 moves5_part_1512)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1514 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1516 : MoveTable := (.node moves5_part_1514 moves5_part_1515)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1517 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1519 : MoveTable := (.node moves5_part_1517 moves5_part_1518)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1520 : MoveTable := (.node moves5_part_1516 moves5_part_1519)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1522 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1523 : MoveTable := (.node moves5_part_1521 moves5_part_1522)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1524 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1526 : MoveTable := (.node moves5_part_1524 moves5_part_1525)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1527 : MoveTable := (.node moves5_part_1523 moves5_part_1526)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1528 : MoveTable := (.node moves5_part_1520 moves5_part_1527)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1529 : MoveTable := (.node moves5_part_1513 moves5_part_1528)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1530 : MoveTable := (.node moves5_part_1498 moves5_part_1529)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1531 : MoveTable := (.node moves5_part_1467 moves5_part_1530)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1532 : MoveTable := (.node moves5_part_1404 moves5_part_1531)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1533 : MoveTable := (.node moves5_part_1277 moves5_part_1532)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1535 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1536 : MoveTable := (.node moves5_part_1534 moves5_part_1535)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2, 0x31dc99a86562d1100644809af, 0x64d3518a12451447b8d66c56509c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1, -2)), 0, 0xbb10,
    0xac1140de54ba0a110f3349ac, 0x24c43485922d5af59d57a5806445d0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1539 : MoveTable := (.node moves5_part_1537 moves5_part_1538)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1540 : MoveTable := (.node moves5_part_1536 moves5_part_1539)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1541 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1543 : MoveTable := (.node moves5_part_1541 moves5_part_1542)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1546 : MoveTable := (.node moves5_part_1544 moves5_part_1545)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1547 : MoveTable := (.node moves5_part_1543 moves5_part_1546)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1548 : MoveTable := (.node moves5_part_1540 moves5_part_1547)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1551 : MoveTable := (.node moves5_part_1549 moves5_part_1550)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1553 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1554 : MoveTable := (.node moves5_part_1552 moves5_part_1553)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1555 : MoveTable := (.node moves5_part_1551 moves5_part_1554)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1556 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1558 : MoveTable := (.node moves5_part_1556 moves5_part_1557)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1561 : MoveTable := (.node moves5_part_1559 moves5_part_1560)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1562 : MoveTable := (.node moves5_part_1558 moves5_part_1561)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1563 : MoveTable := (.node moves5_part_1555 moves5_part_1562)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1564 : MoveTable := (.node moves5_part_1548 moves5_part_1563)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1567 : MoveTable := (.node moves5_part_1565 moves5_part_1566)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1570 : MoveTable := (.node moves5_part_1568 moves5_part_1569)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1571 : MoveTable := (.node moves5_part_1567 moves5_part_1570)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1573 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1574 : MoveTable := (.node moves5_part_1572 moves5_part_1573)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1575 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1577 : MoveTable := (.node moves5_part_1575 moves5_part_1576)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1578 : MoveTable := (.node moves5_part_1574 moves5_part_1577)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1579 : MoveTable := (.node moves5_part_1571 moves5_part_1578)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1582 : MoveTable := (.node moves5_part_1580 moves5_part_1581)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1585 : MoveTable := (.node moves5_part_1583 moves5_part_1584)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1586 : MoveTable := (.node moves5_part_1582 moves5_part_1585)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1587 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1588 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1589 : MoveTable := (.node moves5_part_1587 moves5_part_1588)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1592 : MoveTable := (.node moves5_part_1590 moves5_part_1591)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1593 : MoveTable := (.node moves5_part_1589 moves5_part_1592)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1594 : MoveTable := (.node moves5_part_1586 moves5_part_1593)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1595 : MoveTable := (.node moves5_part_1579 moves5_part_1594)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1596 : MoveTable := (.node moves5_part_1564 moves5_part_1595)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1597 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0x289471a08169a405be2c74133, 0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1599 : MoveTable := (.node moves5_part_1597 moves5_part_1598)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0, -5, 0),
    (4, 0, 3)), 0x93, 0, 0x32c64015220b8f1621f29b60a,
    0x202724056f614f7a24d68d4628354e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3,
    0)), 0x78, 0, 0x11caa40464301b2641f35a62e, 0x715b24dae48a8338080f3558740d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1602 : MoveTable := (.node moves5_part_1600 moves5_part_1601)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1603 : MoveTable := (.node moves5_part_1599 moves5_part_1602)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x339e22b1a14254b390609d63785a54⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1606 : MoveTable := (.node moves5_part_1604 moves5_part_1605)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1609 : MoveTable := (.node moves5_part_1607 moves5_part_1608)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1610 : MoveTable := (.node moves5_part_1606 moves5_part_1609)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1611 : MoveTable := (.node moves5_part_1603 moves5_part_1610)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1614 : MoveTable := (.node moves5_part_1612 moves5_part_1613)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1617 : MoveTable := (.node moves5_part_1615 moves5_part_1616)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1618 : MoveTable := (.node moves5_part_1614 moves5_part_1617)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1621 : MoveTable := (.node moves5_part_1619 moves5_part_1620)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1624 : MoveTable := (.node moves5_part_1622 moves5_part_1623)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1625 : MoveTable := (.node moves5_part_1621 moves5_part_1624)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1626 : MoveTable := (.node moves5_part_1618 moves5_part_1625)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1627 : MoveTable := (.node moves5_part_1611 moves5_part_1626)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1630 : MoveTable := (.node moves5_part_1628 moves5_part_1629)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1633 : MoveTable := (.node moves5_part_1631 moves5_part_1632)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1634 : MoveTable := (.node moves5_part_1630 moves5_part_1633)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1636 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1637 : MoveTable := (.node moves5_part_1635 moves5_part_1636)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1640 : MoveTable := (.node moves5_part_1638 moves5_part_1639)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1641 : MoveTable := (.node moves5_part_1637 moves5_part_1640)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1642 : MoveTable := (.node moves5_part_1634 moves5_part_1641)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1645 : MoveTable := (.node moves5_part_1643 moves5_part_1644)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1648 : MoveTable := (.node moves5_part_1646 moves5_part_1647)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1649 : MoveTable := (.node moves5_part_1645 moves5_part_1648)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1651 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1652 : MoveTable := (.node moves5_part_1650 moves5_part_1651)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1655 : MoveTable := (.node moves5_part_1653 moves5_part_1654)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1656 : MoveTable := (.node moves5_part_1652 moves5_part_1655)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1657 : MoveTable := (.node moves5_part_1649 moves5_part_1656)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1658 : MoveTable := (.node moves5_part_1642 moves5_part_1657)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1659 : MoveTable := (.node moves5_part_1627 moves5_part_1658)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1660 : MoveTable := (.node moves5_part_1596 moves5_part_1659)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1661 : MoveTable := (.leaf (⟨3, 6, (1,
    0, 0), ((1, -18, -6), (18, -1, 6), (-6, -6, 17)), 0x1b, 0x20a99, 0,
    0xb26ab85001995e76a24e3446462857⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1662 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, 18, -6), (6, 6,
    17),
    (-18, 1, 6)), 0x8d, 0xd898, 0, 0xb896e8da833a92f44830acca60308d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1663 : MoveTable := (.node moves5_part_1661 moves5_part_1662)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1664 : MoveTable := (.leaf (⟨11, 1, (1,
    0, 0), ((1, -6, -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0,
    0x48e16285e46aeae009949a0ca3c6f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1665 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0), ((1, -6, 18), (-18, -6,
    -1),
    (-6, 17, 6)), 0x27, 0x2b460, 0, 0x9227830ae50ad41a16d4ca77301f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1666 : MoveTable := (.node moves5_part_1664 moves5_part_1665)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1667 : MoveTable := (.node moves5_part_1663 moves5_part_1666)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1668 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, 6, -18), (-18, 6,
    1), (6, 17, 6)), 0x8d, 0x23151, 0,
    0x44d4689e571028c5b5d51a6d00948f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1669 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0), ((1, 6, 18), (-18, 6,
    -1), (-6,
    -17, 6)), 0x72, 0x1d062, 0, 0x926f301aaf40dab12a96204f1641c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1670 : MoveTable := (.node moves5_part_1668 moves5_part_1669)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1671 : MoveTable := (.leaf (⟨3, 6, (1, 0,
    0), ((1, 18, -6), (18, 1, 6), (-6, 6, 17)), 0xb1, 0x429d, 0,
    0x89883532e2435d22ccef4d975a4020⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1672 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1673 : MoveTable := (.node moves5_part_1671 moves5_part_1672)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1674 : MoveTable := (.node moves5_part_1670 moves5_part_1673)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1675 : MoveTable := (.node moves5_part_1667 moves5_part_1674)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1676 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1677 : MoveTable := (.leaf (⟨6, 11, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (6,
    18, 1)), 0xb1, 0x18ab, 0, 0x84a74020565a869645cd0d4b7390cf⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1678 : MoveTable := (.node moves5_part_1676 moves5_part_1677)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1679 : MoveTable := (.leaf (⟨9, 11, (10, 0,
    0), ((-17, -6, 6), (-6, -1, -18), (-6, 18, 1)), 0x4e, 0x1754, 0,
    0xb0900a4e5048d4b6ba2c79887b96a1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1680 : MoveTable := (.leaf (⟨6, 9, (9, 0, 0), ((17, 6, 6), (-6, -1,
    18), (6,
    -18, 1)), 0xb1, 0xb0a5, 0, 0x240d4ad9570250b7b992184a26c4f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1681 : MoveTable := (.node moves5_part_1679 moves5_part_1680)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1682 : MoveTable := (.node moves5_part_1678 moves5_part_1681)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1683 : MoveTable := (.leaf (⟨10,
    18, (14, 0, 0), ((15, 10, 6), (-6, 15, -10), (-10, 6, 15)), 0x87, 0xa8c5, 0,
    0x4080bb1de30c54524eb47364934197⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1684 : MoveTable := (.leaf (⟨6, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0, 0xb01e8188eb504b1a92933498ebb609⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1685 : MoveTable := (.node moves5_part_1683 moves5_part_1684)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1686 : MoveTable := (.leaf (⟨0, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6c695726c03ceec28a437996142890⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1687 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, 10, 6), (6, 15,
    -10),
    (-10, -6, -15)), 0x87, 0x1181d, 0, 0xaa6206da8e9b0f710cb20a8d079168⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1688 : MoveTable := (.node moves5_part_1686 moves5_part_1687)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1689 : MoveTable := (.node moves5_part_1685 moves5_part_1688)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1690 : MoveTable := (.node moves5_part_1682 moves5_part_1689)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1691 : MoveTable := (.node moves5_part_1675 moves5_part_1690)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1692 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6, 15)),
    0x78, 0x11ac4, 0, 0x6b93281aec99295884aa121603d86f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1693 : MoveTable := (.leaf (⟨0, 13, (5, 0, 0), ((-15, -6,
    -10), (-6, -10, 15), (10, -15, -6)), 0x39, 0x11163, 0, 0xb0c84aee328895a01f0b3a53534f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1694 : MoveTable := (.node moves5_part_1692 moves5_part_1693)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1695 : MoveTable := (.leaf (⟨6, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10, 15), (-10, -15, -6)), 0x6c,
    0x11728, 0, 0x1dd6941981a904583c1489daa9c9d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1696 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10), (-10, 6, -15)), 0x78, 0xaa1c, 0, 0x5060623d0b18a4564ee74d411b35d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1697 : MoveTable := (.node moves5_part_1695 moves5_part_1696)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1698 : MoveTable := (.node moves5_part_1694 moves5_part_1697)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1699 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1700 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1701 : MoveTable := (.node moves5_part_1699 moves5_part_1700)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1702 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1704 : MoveTable := (.node moves5_part_1702 moves5_part_1703)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1705 : MoveTable := (.node moves5_part_1701 moves5_part_1704)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1706 : MoveTable := (.node moves5_part_1698 moves5_part_1705)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1709 : MoveTable := (.node moves5_part_1707 moves5_part_1708)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1712 : MoveTable := (.node moves5_part_1710 moves5_part_1711)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1713 : MoveTable := (.node moves5_part_1709 moves5_part_1712)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1715 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1716 : MoveTable := (.node moves5_part_1714 moves5_part_1715)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1717 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1719 : MoveTable := (.node moves5_part_1717 moves5_part_1718)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1720 : MoveTable := (.node moves5_part_1716 moves5_part_1719)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1721 : MoveTable := (.node moves5_part_1713 moves5_part_1720)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1722 : MoveTable := (.node moves5_part_1706 moves5_part_1721)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1723 : MoveTable := (.node moves5_part_1691 moves5_part_1722)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1724 : MoveTable := (.leaf (⟨7, 20, (8,
    0, 0), ((3, -22, -6), (-18, -6, 13), (14, -3, 18)), 0xd2, 0xd423, 0x714e1029907a233190d24ada2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1725 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, -14, 18), (-6,
    -18, -13), (22, -3, -6)), 0xd2, 0x4ad1,
    0x2bd525b520430e1189c68cc90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1726 : MoveTable := (.node moves5_part_1724 moves5_part_1725)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1727 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (6, -13, 18)), 0x9c, 0xd702, 0x93ce98096a891051b80d3066c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1728 : MoveTable := (.leaf (⟨4, 23, (15, 0,
    0), ((-3, 6, -22), (14, 18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0x1bc417124b8362a4158031d33,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1729 : MoveTable := (.node moves5_part_1727 moves5_part_1728)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1730 : MoveTable := (.node moves5_part_1726 moves5_part_1729)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1731 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)),
    0x9c, 0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1732 : MoveTable := (.leaf (⟨2, 3, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (22, -6, 3)), 0x39, 0x466a, 0x5164f4ac0d3a02c8b88380a66, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1733 : MoveTable := (.node moves5_part_1731 moves5_part_1732)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1734 : MoveTable := (.leaf (⟨5, 4,
    (8, 0, 0), ((3, 14, -18), (6, -18, -13), (-22, -3, -6)), 0x78, 0x1c445,
    0x8a5823a9c8301eb98e120b4a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1735 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3,
    -18)), 0x2d, 0xc15a, 0x38471641067b9532492b68045, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1736 : MoveTable := (.node moves5_part_1734 moves5_part_1735)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1737 : MoveTable := (.node moves5_part_1733 moves5_part_1736)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1738 : MoveTable := (.node moves5_part_1730 moves5_part_1737)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1739 : MoveTable := (.leaf (⟨1, 11,
    (7, 0, 0), ((-13, 18, 6), (-18, -14, 3), (-6, 3, -22)), 0x4e, 0x2a0e1,
    0x90a132990372d493922f0b1a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1740 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3),
    (-18, 3, 14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1741 : MoveTable := (.node moves5_part_1739 moves5_part_1740)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1742 : MoveTable := (.leaf (⟨3, 8, (7, 0,
    0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1743 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558,
    0x63c6e124e442d520c660834a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1744 : MoveTable := (.node moves5_part_1742 moves5_part_1743)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1745 : MoveTable := (.node moves5_part_1741 moves5_part_1744)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1746 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, 6, 18),
    (-6, 22, -3), (-18, -3, 14)), 0xb1, 0x4ad1, 0x58404735874a150944a69886f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1747 : MoveTable := (.leaf (⟨1, 11,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (-6, -3, -22)), 0xe4, 0x152e0,
    0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1748 : MoveTable := (.node moves5_part_1746 moves5_part_1747)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1749 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, -18, 6), (18,
    14,
    3), (-6, 3, 22)), 0x4e, 0xc15a, 0x11d2460dee5490b29a0d98031, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1750 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0),
    ((-13, 6, 18), (18, -3, 14), (6, 22, -3)), 0x8d, 0xd0d4, 0x888b2c6136a50a9180e19d8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1751 : MoveTable := (.node moves5_part_1749 moves5_part_1750)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1752 : MoveTable := (.node moves5_part_1748 moves5_part_1751)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1753 : MoveTable := (.node moves5_part_1745 moves5_part_1752)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1754 : MoveTable := (.node moves5_part_1738 moves5_part_1753)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1755 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3,
    -6)), 0x2d, 0x202d5, 0x5a5a02a9f23850c2423371862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1756 : MoveTable := (.leaf (⟨7, 20, (8, 0, 0), ((3, 22,
    -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0x315071ca18cde86892b34864, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1757 : MoveTable := (.node moves5_part_1755 moves5_part_1756)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1758 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, -6, -22), (14,
    -18, 3), (18, 13, -6)), 0xc9, 0x2b881,
    0x7488b189e18aa0d4ccc760105, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1759 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3),
    (6, 13, 18)), 0xc9, 0x29503, 0x82c4a91de9416249b0c10346e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1760 : MoveTable := (.node moves5_part_1758 moves5_part_1759)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1761 : MoveTable := (.node moves5_part_1757 moves5_part_1760)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1762 : MoveTable := (.leaf (⟨2, 18,
    (8, 0, 0), ((3, -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460,
    0x59932434733c02a78184115d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1763 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, 6, 22), (-14,
    -18, 3), (18,
    -13, 6)), 0xc9, 0x202d5, 0x489b13cc859310e1a8d0081eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1764 : MoveTable := (.node moves5_part_1762 moves5_part_1763)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1765 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0),
    ((3, -22, 6), (18, 6, 13), (14, -3, -18)), 0xd2, 0x21558, 0x6220638c3154dee115a04ac92, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1766 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42,
    0x3b9488b1227acc02902d84a63, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1767 : MoveTable := (.node moves5_part_1765 moves5_part_1766)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1768 : MoveTable := (.node moves5_part_1764 moves5_part_1767)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1769 : MoveTable := (.node moves5_part_1761 moves5_part_1768)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1770 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1772 : MoveTable := (.node moves5_part_1770 moves5_part_1771)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1775 : MoveTable := (.node moves5_part_1773 moves5_part_1774)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1776 : MoveTable := (.node moves5_part_1772 moves5_part_1775)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1778 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1779 : MoveTable := (.node moves5_part_1777 moves5_part_1778)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1780 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1782 : MoveTable := (.node moves5_part_1780 moves5_part_1781)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1783 : MoveTable := (.node moves5_part_1779 moves5_part_1782)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1784 : MoveTable := (.node moves5_part_1776 moves5_part_1783)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1785 : MoveTable := (.node moves5_part_1769 moves5_part_1784)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1786 : MoveTable := (.node moves5_part_1754 moves5_part_1785)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1787 : MoveTable := (.node moves5_part_1723 moves5_part_1786)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1788 : MoveTable := (.node moves5_part_1660 moves5_part_1787)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x8b4ab386e073ec6a208a9b2a910e50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0),
    ((-1, 2, -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x54ca33992e621719400d0bc82,
    0x396f10342bb38cf251481565383069⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1791 : MoveTable := (.node moves5_part_1789 moves5_part_1790)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1794 : MoveTable := (.node moves5_part_1792 moves5_part_1793)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1795 : MoveTable := (.node moves5_part_1791 moves5_part_1794)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1796 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1798 : MoveTable := (.node moves5_part_1796 moves5_part_1797)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1801 : MoveTable := (.node moves5_part_1799 moves5_part_1800)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1802 : MoveTable := (.node moves5_part_1798 moves5_part_1801)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1803 : MoveTable := (.node moves5_part_1795 moves5_part_1802)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1806 : MoveTable := (.node moves5_part_1804 moves5_part_1805)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1808 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1809 : MoveTable := (.node moves5_part_1807 moves5_part_1808)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1810 : MoveTable := (.node moves5_part_1806 moves5_part_1809)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1811 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1813 : MoveTable := (.node moves5_part_1811 moves5_part_1812)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1816 : MoveTable := (.node moves5_part_1814 moves5_part_1815)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1817 : MoveTable := (.node moves5_part_1813 moves5_part_1816)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1818 : MoveTable := (.node moves5_part_1810 moves5_part_1817)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1819 : MoveTable := (.node moves5_part_1803 moves5_part_1818)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1822 : MoveTable := (.node moves5_part_1820 moves5_part_1821)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1825 : MoveTable := (.node moves5_part_1823 moves5_part_1824)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1826 : MoveTable := (.node moves5_part_1822 moves5_part_1825)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1828 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1829 : MoveTable := (.node moves5_part_1827 moves5_part_1828)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1832 : MoveTable := (.node moves5_part_1830 moves5_part_1831)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1833 : MoveTable := (.node moves5_part_1829 moves5_part_1832)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1834 : MoveTable := (.node moves5_part_1826 moves5_part_1833)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1837 : MoveTable := (.node moves5_part_1835 moves5_part_1836)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1840 : MoveTable := (.node moves5_part_1838 moves5_part_1839)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1841 : MoveTable := (.node moves5_part_1837 moves5_part_1840)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1842 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1843 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1844 : MoveTable := (.node moves5_part_1842 moves5_part_1843)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1847 : MoveTable := (.node moves5_part_1845 moves5_part_1846)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1848 : MoveTable := (.node moves5_part_1844 moves5_part_1847)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1849 : MoveTable := (.node moves5_part_1841 moves5_part_1848)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1850 : MoveTable := (.node moves5_part_1834 moves5_part_1849)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1851 : MoveTable := (.node moves5_part_1819 moves5_part_1850)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x1c22aab84da193661cb79a08b03e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0,
    3)), 0x6c, 0, 0x1152022c66706274324f6cd50, 0x53a0d18a3535a893dd855bd019c880⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1854 : MoveTable := (.node moves5_part_1852 moves5_part_1853)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0, 0x128e0199612b0936a5d093e28,
    0xef14954e6989482c52ad8e19bd0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1856 : MoveTable := (.leaf (⟨10, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1857 : MoveTable := (.node moves5_part_1855 moves5_part_1856)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1858 : MoveTable := (.node moves5_part_1854 moves5_part_1857)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x21c034a16a6b1ee90833818b1, 0xbad53a25106b1eeb56511100609c65⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0),
    ((5, 0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x4ad0a200e37b9ac2c6060ce42,
    0x208c0384a3ada32635cf5de6a4d208⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1861 : MoveTable := (.node moves5_part_1859 moves5_part_1860)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1864 : MoveTable := (.node moves5_part_1862 moves5_part_1863)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1865 : MoveTable := (.node moves5_part_1861 moves5_part_1864)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1866 : MoveTable := (.node moves5_part_1858 moves5_part_1865)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1869 : MoveTable := (.node moves5_part_1867 moves5_part_1868)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1872 : MoveTable := (.node moves5_part_1870 moves5_part_1871)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1873 : MoveTable := (.node moves5_part_1869 moves5_part_1872)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1876 : MoveTable := (.node moves5_part_1874 moves5_part_1875)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1879 : MoveTable := (.node moves5_part_1877 moves5_part_1878)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1880 : MoveTable := (.node moves5_part_1876 moves5_part_1879)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1881 : MoveTable := (.node moves5_part_1873 moves5_part_1880)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1882 : MoveTable := (.node moves5_part_1866 moves5_part_1881)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1885 : MoveTable := (.node moves5_part_1883 moves5_part_1884)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1888 : MoveTable := (.node moves5_part_1886 moves5_part_1887)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1889 : MoveTable := (.node moves5_part_1885 moves5_part_1888)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1891 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1892 : MoveTable := (.node moves5_part_1890 moves5_part_1891)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1895 : MoveTable := (.node moves5_part_1893 moves5_part_1894)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1896 : MoveTable := (.node moves5_part_1892 moves5_part_1895)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1897 : MoveTable := (.node moves5_part_1889 moves5_part_1896)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1900 : MoveTable := (.node moves5_part_1898 moves5_part_1899)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1903 : MoveTable := (.node moves5_part_1901 moves5_part_1902)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1904 : MoveTable := (.node moves5_part_1900 moves5_part_1903)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1906 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1907 : MoveTable := (.node moves5_part_1905 moves5_part_1906)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1910 : MoveTable := (.node moves5_part_1908 moves5_part_1909)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1911 : MoveTable := (.node moves5_part_1907 moves5_part_1910)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1912 : MoveTable := (.node moves5_part_1904 moves5_part_1911)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1913 : MoveTable := (.node moves5_part_1897 moves5_part_1912)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1914 : MoveTable := (.node moves5_part_1882 moves5_part_1913)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1915 : MoveTable := (.node moves5_part_1851 moves5_part_1914)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1916 : MoveTable := (.leaf (⟨10, 2, (1,
    0, 0), ((1, -18, -6), (-6, -6, 17), (-18, 1, -6)), 0x72, 0x22ac8, 0,
    0x92eca9c065b99c47a62c154e06a034⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1917 : MoveTable := (.leaf (⟨8, 4, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17),
    (18, -1, -6)), 0x72, 0x15843, 0, 0x8150db46640254c5d4d7950413bc6e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1918 : MoveTable := (.node moves5_part_1916 moves5_part_1917)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1919 : MoveTable := (.leaf (⟨4, 4,
    (1, 0, 0), ((1, -6, -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0x6c4a484d164b00aadd660be8e90c47⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1920 : MoveTable := (.leaf (⟨6, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1921 : MoveTable := (.node moves5_part_1919 moves5_part_1920)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1922 : MoveTable := (.node moves5_part_1918 moves5_part_1921)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1923 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1924 : MoveTable := (.leaf (⟨9, 1, (18, 0, 0), ((-1, -6, -18), (18,
    -6, 1),
    (-6, -17, 6)), 0x27, 0x1c0a9, 0, 0x23c25b40697556da304095e2751913⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1925 : MoveTable := (.node moves5_part_1923 moves5_part_1924)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1926 : MoveTable := (.leaf (⟨4, 3,
    (1, 0, 0), ((1, 18, -6), (-6, 6, 17), (18, 1, 6)), 0x72, 0xd0d4, 0,
    0x1d2d172c577a547806486918031675⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1927 : MoveTable := (.leaf (⟨9, 5, (1, 0, 0), ((1, 18, 6), (6, -6,
    17), (18,
    1, -6)), 0x72, 0x21685, 0, 0x112f44c5151b4307d94c9996e38245⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1928 : MoveTable := (.node moves5_part_1926 moves5_part_1927)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1929 : MoveTable := (.node moves5_part_1925 moves5_part_1928)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1930 : MoveTable := (.node moves5_part_1922 moves5_part_1929)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1931 : MoveTable := (.leaf (⟨3, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x33ce42dc35735911a56a158089d212⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1932 : MoveTable := (.leaf (⟨2, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6,
    -1, -18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1933 : MoveTable := (.node moves5_part_1931 moves5_part_1932)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1934 : MoveTable := (.leaf (⟨4, 11, (10,
    0, 0), ((-17, -6, 6), (-6, 18, 1), (-6, -1, -18)), 0x8d, 0x851d, 0,
    0x25df5304e56c5cc4a86b452d214013⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1935 : MoveTable := (.leaf (⟨0, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18),
    (6, -18, 1)), 0xe4, 0x1306c, 0, 0x91a0218181b3dcd4a144ade7459e25⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1936 : MoveTable := (.node moves5_part_1934 moves5_part_1935)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1937 : MoveTable := (.node moves5_part_1933 moves5_part_1936)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1938 : MoveTable := (.leaf (⟨4, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x6424f1d576a11b7898e14a80e98905⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1939 : MoveTable := (.leaf (⟨7, 13, (14, 0, 0), ((15, 6, -10), (6, 10,
    15),
    (-10, 15, -6)), 0xc6, 0xa12b, 0, 0x3c54d94ece7c280254a2b8d2b3202c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1940 : MoveTable := (.node moves5_part_1938 moves5_part_1939)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1941 : MoveTable := (.leaf (⟨1, 18,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (-10, -15, 6)), 0x39, 0xa12b, 0,
    0x59c4343c168942a9d0954c1b773246⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1942 : MoveTable := (.leaf (⟨11, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15),
    (6, 15, -10)), 0x1e, 0x1888d, 0, 0xb2ea37ca0cbb49409cd12a05370149⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1943 : MoveTable := (.node moves5_part_1941 moves5_part_1942)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1944 : MoveTable := (.node moves5_part_1940 moves5_part_1943)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1945 : MoveTable := (.node moves5_part_1937 moves5_part_1944)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1946 : MoveTable := (.node moves5_part_1930 moves5_part_1945)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1947 : MoveTable := (.leaf (⟨9, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10, -6, 15)), 0x87,
    0xaa1c, 0, 0x73555b860fa0e72b18492ad070448c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1948 : MoveTable := (.leaf (⟨3, 13, (5, 0, 0), ((-15, -6, -10),
    (-6, -10, 15), (10, -15, -6)), 0x39, 0x11163, 0, 0xb0c84aee328895a01f0b3a53534f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1949 : MoveTable := (.node moves5_part_1947 moves5_part_1948)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1950 : MoveTable := (.leaf (⟨9, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0,
    0x1dd6941981a904583c1489daa9c9d6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1951 : MoveTable := (.leaf (⟨8, 13, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10),
    (10, -6, 15)), 0x87, 0x11ac4, 0, 0x49ae11b168216a27d200548f68b9b3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1952 : MoveTable := (.node moves5_part_1950 moves5_part_1951)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1953 : MoveTable := (.node moves5_part_1949 moves5_part_1952)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1956 : MoveTable := (.node moves5_part_1954 moves5_part_1955)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1958 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1959 : MoveTable := (.node moves5_part_1957 moves5_part_1958)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1960 : MoveTable := (.node moves5_part_1956 moves5_part_1959)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1961 : MoveTable := (.node moves5_part_1953 moves5_part_1960)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1964 : MoveTable := (.node moves5_part_1962 moves5_part_1963)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1967 : MoveTable := (.node moves5_part_1965 moves5_part_1966)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1968 : MoveTable := (.node moves5_part_1964 moves5_part_1967)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1970 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1971 : MoveTable := (.node moves5_part_1969 moves5_part_1970)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1974 : MoveTable := (.node moves5_part_1972 moves5_part_1973)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1975 : MoveTable := (.node moves5_part_1971 moves5_part_1974)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1976 : MoveTable := (.node moves5_part_1968 moves5_part_1975)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1977 : MoveTable := (.node moves5_part_1961 moves5_part_1976)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1978 : MoveTable := (.node moves5_part_1946 moves5_part_1977)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1979 : MoveTable := (.leaf (⟨3, 6, (8, 0, 0),
    ((3, -22, -6), (14, -3, 18), (-18, -6, 13)), 0xe1, 0x466a, 0x99ca41262d9218e3046f52e00, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1980 : MoveTable := (.leaf (⟨5, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1981 : MoveTable := (.node moves5_part_1979 moves5_part_1980)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1982 : MoveTable := (.leaf (⟨11, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1983 : MoveTable := (.leaf (⟨4, 6, (8, 0, 0),
    ((3, -6, 22), (14, 18, 3), (-18, 13, 6)), 0x36, 0x429d, 0x2cc87889a9649c850e060056f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1984 : MoveTable := (.node moves5_part_1982 moves5_part_1983)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1985 : MoveTable := (.node moves5_part_1981 moves5_part_1984)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1986 : MoveTable := (.leaf (⟨10, 19, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (-14, 18, 3)), 0x93,
    0x15843, 0x119a04ccef5c1928a0652382a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1987 : MoveTable := (.leaf (⟨2, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1, 0x591d042831324136c8a278d87, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1988 : MoveTable := (.node moves5_part_1986 moves5_part_1987)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1989 : MoveTable := (.leaf (⟨10, 21,
    (8, 0, 0), ((3, 14, -18), (-6, 18, 13), (-22, -3, -6)), 0xd2, 0x545c,
    0x72e040a22a01a697958d3c862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1990 : MoveTable := (.leaf (⟨10, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13),
    (14, 3, -18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1991 : MoveTable := (.node moves5_part_1989 moves5_part_1990)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1992 : MoveTable := (.node moves5_part_1988 moves5_part_1991)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1993 : MoveTable := (.node moves5_part_1985 moves5_part_1992)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1994 : MoveTable := (.leaf (⟨3, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1995 : MoveTable := (.leaf (⟨2, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3),
    (-18, 3, 14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1996 : MoveTable := (.node moves5_part_1994 moves5_part_1995)
/-- Generated certificate helper. -/
noncomputable def moves5_part_1997 : MoveTable := (.leaf (⟨0, 8, (7, 0,
    0), ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1998 : MoveTable := (.leaf (⟨5, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318,
    0x9c0521a0c54a96e035817c487, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_1999 : MoveTable := (.node moves5_part_1997 moves5_part_1998)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2000 : MoveTable := (.node moves5_part_1996 moves5_part_1999)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2001 : MoveTable := (.leaf (⟨8, 9, (16, 0, 0), ((13, 6, 18),
    (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0x50025946664256f7348760c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2002 : MoveTable := (.leaf (⟨7, 13,
    (7, 0, 0), ((-13, -18, 6), (-18, 14, 3), (6, 3, 22)), 0xb1, 0xc4e8,
    0x224e273c6c5a24a884136c0c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2003 : MoveTable := (.node moves5_part_2001 moves5_part_2002)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2004 : MoveTable := (.leaf (⟨9, 13, (16, 0, 0), ((13, -18, 6), (18,
    14,
    3), (-6, 3, 22)), 0x4e, 0xc15a, 0x11d2460dee5490b29a0d98031, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2005 : MoveTable := (.leaf (⟨7, 15, (7, 0, 0),
    ((-13, 6, 18), (6, 22, -3), (18, -3, 14)), 0x4e, 0x429d, 0x2002b3b1ae8290978c5331632, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2006 : MoveTable := (.node moves5_part_2004 moves5_part_2005)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2007 : MoveTable := (.node moves5_part_2003 moves5_part_2006)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2008 : MoveTable := (.node moves5_part_2000 moves5_part_2007)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2009 : MoveTable := (.node moves5_part_1993 moves5_part_2008)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2010 : MoveTable := (.leaf (⟨4, 22, (15, 0, 0), ((-3, -14, -18), (22,
    3, -6), (-6, 18,
    -13)), 0xe1, 0x2a644, 0x4266502a2c10d72339ed81027, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2011 : MoveTable := (.leaf (⟨3, 1, (8, 0, 0), ((3, 22,
    -6), (-14, -3, -18), (18, -6, -13)), 0xe1, 0x232a8, 0x2c94e808037b62b99d2823026, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2012 : MoveTable := (.node moves5_part_2010 moves5_part_2011)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2013 : MoveTable := (.leaf (⟨11, 6, (8, 0, 0), ((3, 6, 22), (14, -18,
    3), (-18, -13, 6)), 0x63, 0x20a99,
    0x8b44929267721925bc0181943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2014 : MoveTable := (.leaf (⟨8, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6,
    13, 18)), 0x9c, 0x22343, 0x7a86b71a08491a564ce00c452, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2015 : MoveTable := (.node moves5_part_2013 moves5_part_2014)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2016 : MoveTable := (.node moves5_part_2012 moves5_part_2015)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2017 : MoveTable := (.leaf (⟨6, 0, (8,
    0, 0), ((3, -18, 14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea,
    0x4112c5cc2d1386a896463820f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2018 : MoveTable := (.leaf (⟨4, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14,
    18, -3)), 0x6c, 0x21685, 0x419901c4e19b94f02cb2111a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2019 : MoveTable := (.node moves5_part_2017 moves5_part_2018)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2020 : MoveTable := (.leaf (⟨10, 6, (15, 0, 0),
    ((-3, 22, -6), (-14, 3, 18), (18, 6, 13)), 0xb4, 0x2074a, 0x6a62221cb3449cc099e35a810, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2021 : MoveTable := (.leaf (⟨4, 7, (15, 0, 0), ((-3, 14, 18), (-22, 3,
    -6), (-6, -18, 13)), 0xe1, 0x22ac8,
    0x1bd6a839066a4a409c4c94e20, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2022 : MoveTable := (.node moves5_part_2020 moves5_part_2021)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2023 : MoveTable := (.node moves5_part_2019 moves5_part_2022)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2024 : MoveTable := (.node moves5_part_2016 moves5_part_2023)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2027 : MoveTable := (.node moves5_part_2025 moves5_part_2026)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2028 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2030 : MoveTable := (.node moves5_part_2028 moves5_part_2029)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2031 : MoveTable := (.node moves5_part_2027 moves5_part_2030)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2033 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2034 : MoveTable := (.node moves5_part_2032 moves5_part_2033)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2035 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2037 : MoveTable := (.node moves5_part_2035 moves5_part_2036)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2038 : MoveTable := (.node moves5_part_2034 moves5_part_2037)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2039 : MoveTable := (.node moves5_part_2031 moves5_part_2038)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2040 : MoveTable := (.node moves5_part_2024 moves5_part_2039)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2041 : MoveTable := (.node moves5_part_2009 moves5_part_2040)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2042 : MoveTable := (.node moves5_part_1978 moves5_part_2041)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2043 : MoveTable := (.node moves5_part_1915 moves5_part_2042)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2044 : MoveTable := (.node moves5_part_1788 moves5_part_2043)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2045 : MoveTable := (.node moves5_part_1533 moves5_part_2044)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2046 : MoveTable := (.node moves5_part_1022 moves5_part_2045)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (2, 2, -1)), 0,
    0x1942c, 0x795030442b53a0994d84688c7, 0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2048 : MoveTable := (.leaf (⟨8, 3, (1, 0,
    0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0x534011113092d0f638b31c4c7,
    0xadca492a8f1a66b885ac81c06122ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2049 : MoveTable := (.node moves5_part_2047 moves5_part_2048)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959,
    0x22c4c41a4754da9004ae1be11, 0xb06f16cd6780128649c2312b478d45⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2052 : MoveTable := (.node moves5_part_2050 moves5_part_2051)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2053 : MoveTable := (.node moves5_part_2049 moves5_part_2052)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2054 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2056 : MoveTable := (.node moves5_part_2054 moves5_part_2055)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2059 : MoveTable := (.node moves5_part_2057 moves5_part_2058)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2060 : MoveTable := (.node moves5_part_2056 moves5_part_2059)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2061 : MoveTable := (.node moves5_part_2053 moves5_part_2060)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2064 : MoveTable := (.node moves5_part_2062 moves5_part_2063)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2066 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2067 : MoveTable := (.node moves5_part_2065 moves5_part_2066)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2068 : MoveTable := (.node moves5_part_2064 moves5_part_2067)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2069 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2071 : MoveTable := (.node moves5_part_2069 moves5_part_2070)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2074 : MoveTable := (.node moves5_part_2072 moves5_part_2073)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2075 : MoveTable := (.node moves5_part_2071 moves5_part_2074)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2076 : MoveTable := (.node moves5_part_2068 moves5_part_2075)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2077 : MoveTable := (.node moves5_part_2061 moves5_part_2076)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2080 : MoveTable := (.node moves5_part_2078 moves5_part_2079)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2083 : MoveTable := (.node moves5_part_2081 moves5_part_2082)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2084 : MoveTable := (.node moves5_part_2080 moves5_part_2083)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2086 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2087 : MoveTable := (.node moves5_part_2085 moves5_part_2086)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2090 : MoveTable := (.node moves5_part_2088 moves5_part_2089)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2091 : MoveTable := (.node moves5_part_2087 moves5_part_2090)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2092 : MoveTable := (.node moves5_part_2084 moves5_part_2091)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2095 : MoveTable := (.node moves5_part_2093 moves5_part_2094)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2098 : MoveTable := (.node moves5_part_2096 moves5_part_2097)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2099 : MoveTable := (.node moves5_part_2095 moves5_part_2098)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2100 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2101 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2102 : MoveTable := (.node moves5_part_2100 moves5_part_2101)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2105 : MoveTable := (.node moves5_part_2103 moves5_part_2104)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2106 : MoveTable := (.node moves5_part_2102 moves5_part_2105)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2107 : MoveTable := (.node moves5_part_2099 moves5_part_2106)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2108 : MoveTable := (.node moves5_part_2092 moves5_part_2107)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2109 : MoveTable := (.node moves5_part_2077 moves5_part_2108)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0),
    ((-3, -4, 0), (4, -3, 0), (0, 0, 5)), 0x1e, 0, 0x49ca0098887c0439b14b749b1,
    0xb088d3a60a0cdc3456e53322f92c14⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0x289471a08169a405be2c74133, 0x4b6ee216d20c66a041e243166a5467⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2112 : MoveTable := (.node moves5_part_2110 moves5_part_2111)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0, 0x24a230d643c42e82a6d7c988,
    0xac4436c1ca4d2c62b2e7012530a1eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2115 : MoveTable := (.node moves5_part_2113 moves5_part_2114)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2116 : MoveTable := (.node moves5_part_2112 moves5_part_2115)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0,
    0x180e452d0973d8d894d098452, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, -4, -3)), 0x72, 0, 0x5216919c04635cf14a6134225,
    0x1942701844946d57b9ac4428954eeb⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2119 : MoveTable := (.node moves5_part_2117 moves5_part_2118)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2122 : MoveTable := (.node moves5_part_2120 moves5_part_2121)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2123 : MoveTable := (.node moves5_part_2119 moves5_part_2122)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2124 : MoveTable := (.node moves5_part_2116 moves5_part_2123)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2127 : MoveTable := (.node moves5_part_2125 moves5_part_2126)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2129 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2130 : MoveTable := (.node moves5_part_2128 moves5_part_2129)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2131 : MoveTable := (.node moves5_part_2127 moves5_part_2130)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2134 : MoveTable := (.node moves5_part_2132 moves5_part_2133)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2137 : MoveTable := (.node moves5_part_2135 moves5_part_2136)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2138 : MoveTable := (.node moves5_part_2134 moves5_part_2137)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2139 : MoveTable := (.node moves5_part_2131 moves5_part_2138)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2140 : MoveTable := (.node moves5_part_2124 moves5_part_2139)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2143 : MoveTable := (.node moves5_part_2141 moves5_part_2142)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2146 : MoveTable := (.node moves5_part_2144 moves5_part_2145)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2147 : MoveTable := (.node moves5_part_2143 moves5_part_2146)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2149 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2150 : MoveTable := (.node moves5_part_2148 moves5_part_2149)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2153 : MoveTable := (.node moves5_part_2151 moves5_part_2152)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2154 : MoveTable := (.node moves5_part_2150 moves5_part_2153)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2155 : MoveTable := (.node moves5_part_2147 moves5_part_2154)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2158 : MoveTable := (.node moves5_part_2156 moves5_part_2157)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2161 : MoveTable := (.node moves5_part_2159 moves5_part_2160)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2162 : MoveTable := (.node moves5_part_2158 moves5_part_2161)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2164 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2165 : MoveTable := (.node moves5_part_2163 moves5_part_2164)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2168 : MoveTable := (.node moves5_part_2166 moves5_part_2167)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2169 : MoveTable := (.node moves5_part_2165 moves5_part_2168)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2170 : MoveTable := (.node moves5_part_2162 moves5_part_2169)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2171 : MoveTable := (.node moves5_part_2155 moves5_part_2170)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2172 : MoveTable := (.node moves5_part_2140 moves5_part_2171)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2173 : MoveTable := (.node moves5_part_2109 moves5_part_2172)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2174 : MoveTable := (.leaf (⟨6, 5, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (18, -1, 6)), 0x8d, 0x21a13, 0,
    0xaa229a5c82805a362acf2c80772cd3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2175 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17),
    (-18, 1, 6)), 0x27, 0xca83, 0, 0x34dcb01cb2b3d8a68e0120a978a6a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2176 : MoveTable := (.node moves5_part_2174 moves5_part_2175)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2177 : MoveTable := (.leaf (⟨7, 1, (18,
    0, 0), ((-1, 6, 18), (18, 6, -1), (-6, 17, -6)), 0xd8, 0x1c350, 0,
    0x48e16285e46aeae009949a0ca3c6f2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2178 : MoveTable := (.leaf (⟨8, 5, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (18,
    6, 1)), 0xe4, 0x210ea, 0, 0xa4495122e96c061b31ea700c59c967⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2179 : MoveTable := (.node moves5_part_2177 moves5_part_2178)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2180 : MoveTable := (.node moves5_part_2176 moves5_part_2179)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2181 : MoveTable := (.leaf (⟨7, 1,
    (18, 0, 0), ((-1, -6, 18), (18, -6, -1), (-6, -17, -6)), 0x8d, 0x23151, 0,
    0x44d4689e571028c5b5d51a6d00948f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2182 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, 6, 18), (-6, -17,
    6), (18,
    -6, 1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2183 : MoveTable := (.node moves5_part_2181 moves5_part_2182)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2184 : MoveTable := (.leaf (⟨6, 5, (1, 0,
    0), ((1, 18, -6), (6, -6, -17), (18, 1, 6)), 0xd8, 0xc615, 0,
    0x914e05ba66531f60c06d45531bd044⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2185 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1, -18, -6), (-6, 6,
    -17),
    (-18, -1, 6)), 0x72, 0x21685, 0, 0x112f44c5151b4307d94c9996e38245⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2186 : MoveTable := (.node moves5_part_2184 moves5_part_2185)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2187 : MoveTable := (.node moves5_part_2183 moves5_part_2186)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2188 : MoveTable := (.node moves5_part_2180 moves5_part_2187)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2189 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((-17, 6, 6), (6, -1,
    18), (-6, -18, 1)), 0x4e, 0xbb10, 0,
    0xbaad5a1a045a120931cf99e2d11423⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2190 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, 6, -6), (-6,
    -18, -1),
    (6, -1, -18)), 0x27, 0x108e9, 0, 0x9c6f01a432520eb6d58f2d8d42004e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2191 : MoveTable := (.node moves5_part_2189 moves5_part_2190)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2192 : MoveTable := (.leaf (⟨0, 9,
    (10, 0, 0), ((-17, -6, 6), (6, 1, 18), (-6, 18, 1)), 0xe4, 0x19115, 0,
    0x3cdb128861649ee42c0955eb635090⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2193 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (6, 1, -18)), 0x72, 0x22ec, 0, 0xb1686011c2ab5ec429678ce1748e41⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2194 : MoveTable := (.node moves5_part_2192 moves5_part_2193)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2195 : MoveTable := (.node moves5_part_2191 moves5_part_2194)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2196 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, 10, 6), (10,
    -6, -15), (-6, 15, -10)), 0xe1, 0x1888d, 0,
    0x51889a8da0149613c2377b2c82d1d3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2197 : MoveTable := (.leaf (⟨7, 19, (5, 0, 0), ((-15, -6, 10), (-10,
    15, -6),
    (6, 10, 15)), 0x36, 0x18561, 0, 0xa91aa018695883289ef02d9cf9b288⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2198 : MoveTable := (.node moves5_part_2196 moves5_part_2197)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2199 : MoveTable := (.leaf (⟨9, 18,
    (5, 0, 0), ((-15, 6, -10), (6, -10, -15), (10, 15, -6)), 0x39, 0xa12b, 0,
    0x59c4343c168942a9d0954c1b773246⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2200 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, 10, 6), (-6,
    -15, 10),
    (-10, -6, -15)), 0x2d, 0x11ac4, 0, 0x2301141cab126c69ca8383ee1555cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2201 : MoveTable := (.node moves5_part_2199 moves5_part_2200)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2202 : MoveTable := (.node moves5_part_2198 moves5_part_2201)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2203 : MoveTable := (.node moves5_part_2195 moves5_part_2202)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2204 : MoveTable := (.node moves5_part_2188 moves5_part_2203)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2205 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15, -10)), 0x1e,
    0x3a8c, 0, 0x63d16a166e81ef19082b329241d40d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2206 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, -6, -10), (6,
    10, -15), (10, -15, -6)), 0x93, 0x11728, 0, 0x826ed638d2a4ea42c5413ac627a2c0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2207 : MoveTable := (.node moves5_part_2205 moves5_part_2206)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2208 : MoveTable := (.leaf (⟨7, 19, (5, 0, 0), ((-15, 6, 10), (-10,
    -15, -6), (6, -10, 15)), 0x63, 0x3362, 0,
    0xb15ee64d143c61712e412554d30123⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2209 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10),
    (-10, 6, -15)), 0xd2, 0xa8c5, 0, 0x7c037aa9ae94c74488d6612203a165⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2210 : MoveTable := (.node moves5_part_2208 moves5_part_2209)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2211 : MoveTable := (.node moves5_part_2207 moves5_part_2210)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2214 : MoveTable := (.node moves5_part_2212 moves5_part_2213)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2217 : MoveTable := (.node moves5_part_2215 moves5_part_2216)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2218 : MoveTable := (.node moves5_part_2214 moves5_part_2217)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2219 : MoveTable := (.node moves5_part_2211 moves5_part_2218)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2222 : MoveTable := (.node moves5_part_2220 moves5_part_2221)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2224 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2225 : MoveTable := (.node moves5_part_2223 moves5_part_2224)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2226 : MoveTable := (.node moves5_part_2222 moves5_part_2225)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2227 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2228 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2229 : MoveTable := (.node moves5_part_2227 moves5_part_2228)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2232 : MoveTable := (.node moves5_part_2230 moves5_part_2231)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2233 : MoveTable := (.node moves5_part_2229 moves5_part_2232)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2234 : MoveTable := (.node moves5_part_2226 moves5_part_2233)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2235 : MoveTable := (.node moves5_part_2219 moves5_part_2234)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2236 : MoveTable := (.node moves5_part_2204 moves5_part_2235)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2237 : MoveTable := (.leaf (⟨3, 5, (15, 0, 0),
    ((-3, 22, 6), (-18, -6, 13), (-14, 3, -18)), 0x78, 0xc4e8, 0x88c273220c9a9cf2880d5a644, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2238 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2239 : MoveTable := (.node moves5_part_2237 moves5_part_2238)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2240 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6,
    3), (-6, 13, -18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2241 : MoveTable := (.leaf (⟨3, 16, (8, 0,
    0), ((3, -6, 22), (14, 18, 3), (18, -13, -6)), 0x63, 0x545c, 0x230a668e289ba49589e708150,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2242 : MoveTable := (.node moves5_part_2240 moves5_part_2241)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2243 : MoveTable := (.node moves5_part_2239 moves5_part_2242)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2244 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)),
    0x9c, 0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2245 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (-6, -13, 18)), 0x36, 0xd423, 0x49df252c502a09164c26681c3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2246 : MoveTable := (.node moves5_part_2244 moves5_part_2245)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2247 : MoveTable := (.leaf (⟨10,
    0, (15, 0, 0), ((-3, -14, 18), (22, 3, 6), (6, -18, -13)), 0xe1, 0xc615,
    0x9ada12218910dca91e302bcc0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2248 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (-14,
    -3, 18)), 0x78, 0x15119, 0x3004d9bd278496c2b90a88464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2249 : MoveTable := (.node moves5_part_2247 moves5_part_2248)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2250 : MoveTable := (.node moves5_part_2246 moves5_part_2249)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2251 : MoveTable := (.node moves5_part_2243 moves5_part_2250)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2252 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72, 0x2046b,
    0x61dcd0116182149119f11ca65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2253 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, -6, 18), (6, 22,
    3), (18,
    -3, -14)), 0xe4, 0x2340d, 0x6bdc041cc34cd4b2320510632, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2254 : MoveTable := (.node moves5_part_2252 moves5_part_2253)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2255 : MoveTable := (.leaf (⟨4, 10, (16, 0,
    0), ((13, 6, -18), (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2256 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (-18, 14, -3)), 0xd8, 0x28711,
    0x8c8d3028a142d2f231c26c0e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2257 : MoveTable := (.node moves5_part_2255 moves5_part_2256)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2258 : MoveTable := (.node moves5_part_2254 moves5_part_2257)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2259 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, 6, 18),
    (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x418e36b9e052d338c8418148c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2260 : MoveTable := (.leaf (⟨10, 15,
    (7, 0, 0), ((-13, -18, 6), (6, 3, 22), (18, -14, -3)), 0x27, 0x466a,
    0x2c81638ed52608994727c446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2261 : MoveTable := (.node moves5_part_2259 moves5_part_2260)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2262 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, 18, -6), (6, -3,
    -22), (-18, -14, -3)), 0x8d, 0x5313, 0x154189a534bd0b38db07088c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2263 : MoveTable := (.leaf (⟨4, 10, (16, 0,
    0), ((13, -6, -18), (6, 22, -3), (-18, 3, -14)), 0xe4, 0x1d284, 0x118e90c2516214b9948f00dcd,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2264 : MoveTable := (.node moves5_part_2262 moves5_part_2263)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2265 : MoveTable := (.node moves5_part_2261 moves5_part_2264)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2266 : MoveTable := (.node moves5_part_2258 moves5_part_2265)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2267 : MoveTable := (.node moves5_part_2251 moves5_part_2266)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2268 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, -14, -18), (-6,
    18,
    -13), (-22, -3, 6)), 0x87, 0x2b214, 0x4ae461a26d09d50131cf880a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2269 : MoveTable := (.leaf (⟨3, 5, (15, 0,
    0), ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0x3410c8846773e6a91169034a2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2270 : MoveTable := (.node moves5_part_2268 moves5_part_2269)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2271 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, 6, 22), (14, -18,
    3), (18, 13, -6)), 0x36,
    0x2885a, 0x6c468215869266e5402079d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2272 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, -18, 14), (-22,
    6,
    3), (-6, -13, -18)), 0x9c, 0x22343, 0x7a86b71a08491a564ce00c452, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2273 : MoveTable := (.node moves5_part_2271 moves5_part_2272)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2274 : MoveTable := (.node moves5_part_2270 moves5_part_2273)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2275 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, -18, 14), (22, 6,
    3), (-6, 13, 18)), 0x63, 0x29622,
    0x509704bcf2244a870da009993, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2276 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18,
    13, -6)), 0xc9, 0x202d5, 0x489b13cc859310e1a8d0081eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2277 : MoveTable := (.node moves5_part_2275 moves5_part_2276)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2278 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0),
    ((3, -22, 6), (18, 6, 13), (-14, 3, 18)), 0x87, 0x2a318, 0x9a5e73080d5b21219221428ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2279 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, 14, 18), (22,
    -3, 6), (6, 18, -13)), 0x1e, 0x21a13,
    0x231099b56172843300af8c247, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2280 : MoveTable := (.node moves5_part_2278 moves5_part_2279)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2281 : MoveTable := (.node moves5_part_2277 moves5_part_2280)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2282 : MoveTable := (.node moves5_part_2274 moves5_part_2281)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2284 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2285 : MoveTable := (.node moves5_part_2283 moves5_part_2284)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2288 : MoveTable := (.node moves5_part_2286 moves5_part_2287)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2289 : MoveTable := (.node moves5_part_2285 moves5_part_2288)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2291 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2292 : MoveTable := (.node moves5_part_2290 moves5_part_2291)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2293 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2295 : MoveTable := (.node moves5_part_2293 moves5_part_2294)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2296 : MoveTable := (.node moves5_part_2292 moves5_part_2295)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2297 : MoveTable := (.node moves5_part_2289 moves5_part_2296)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2298 : MoveTable := (.node moves5_part_2282 moves5_part_2297)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2299 : MoveTable := (.node moves5_part_2267 moves5_part_2298)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2300 : MoveTable := (.node moves5_part_2236 moves5_part_2299)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2301 : MoveTable := (.node moves5_part_2173 moves5_part_2300)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0, 0x1942c,
    0x795030442b53a0994d84688c7, 0x228eb40d15a8f72b6af1248c9c861⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2303 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1,
    -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0x534011113092d0f638b31c4c7,
    0xadca492a8f1a66b885ac81c06122ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2304 : MoveTable := (.node moves5_part_2302 moves5_part_2303)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2307 : MoveTable := (.node moves5_part_2305 moves5_part_2306)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2308 : MoveTable := (.node moves5_part_2304 moves5_part_2307)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2309 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2311 : MoveTable := (.node moves5_part_2309 moves5_part_2310)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2314 : MoveTable := (.node moves5_part_2312 moves5_part_2313)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2315 : MoveTable := (.node moves5_part_2311 moves5_part_2314)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2316 : MoveTable := (.node moves5_part_2308 moves5_part_2315)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2319 : MoveTable := (.node moves5_part_2317 moves5_part_2318)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2321 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2322 : MoveTable := (.node moves5_part_2320 moves5_part_2321)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2323 : MoveTable := (.node moves5_part_2319 moves5_part_2322)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2324 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2326 : MoveTable := (.node moves5_part_2324 moves5_part_2325)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2329 : MoveTable := (.node moves5_part_2327 moves5_part_2328)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2330 : MoveTable := (.node moves5_part_2326 moves5_part_2329)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2331 : MoveTable := (.node moves5_part_2323 moves5_part_2330)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2332 : MoveTable := (.node moves5_part_2316 moves5_part_2331)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2335 : MoveTable := (.node moves5_part_2333 moves5_part_2334)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2337 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2338 : MoveTable := (.node moves5_part_2336 moves5_part_2337)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2339 : MoveTable := (.node moves5_part_2335 moves5_part_2338)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2341 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2342 : MoveTable := (.node moves5_part_2340 moves5_part_2341)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2345 : MoveTable := (.node moves5_part_2343 moves5_part_2344)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2346 : MoveTable := (.node moves5_part_2342 moves5_part_2345)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2347 : MoveTable := (.node moves5_part_2339 moves5_part_2346)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2350 : MoveTable := (.node moves5_part_2348 moves5_part_2349)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2353 : MoveTable := (.node moves5_part_2351 moves5_part_2352)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2354 : MoveTable := (.node moves5_part_2350 moves5_part_2353)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2355 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2356 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2357 : MoveTable := (.node moves5_part_2355 moves5_part_2356)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2360 : MoveTable := (.node moves5_part_2358 moves5_part_2359)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2361 : MoveTable := (.node moves5_part_2357 moves5_part_2360)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2362 : MoveTable := (.node moves5_part_2354 moves5_part_2361)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2363 : MoveTable := (.node moves5_part_2347 moves5_part_2362)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2364 : MoveTable := (.node moves5_part_2332 moves5_part_2363)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0),
    ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0xa98ec1a28b141e0546612ba4db2497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0,
    -3)), 0xc6, 0, 0x20d66124a089dc1541b393d0c, 0x7ac2894c04b9cacb1934729b010eb1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2367 : MoveTable := (.node moves5_part_2365 moves5_part_2366)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0, 0x22026281271c04f92e2c6cdca,
    0x8c8c0651eb45ea50ba6321ed0129a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4,
    -3, 0)), 0x87, 0, 0x280495988309dd17cd9042a4d, 0x689d554603b24d4b94ec0c9e059113⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2370 : MoveTable := (.node moves5_part_2368 moves5_part_2369)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2371 : MoveTable := (.node moves5_part_2367 moves5_part_2370)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0,
    0x180e452d0973d8d894d098452, 0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0),
    ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0xacef1b429221c034a16a7184f6142d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2374 : MoveTable := (.node moves5_part_2372 moves5_part_2373)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2377 : MoveTable := (.node moves5_part_2375 moves5_part_2376)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2378 : MoveTable := (.node moves5_part_2374 moves5_part_2377)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2379 : MoveTable := (.node moves5_part_2371 moves5_part_2378)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2382 : MoveTable := (.node moves5_part_2380 moves5_part_2381)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2384 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2385 : MoveTable := (.node moves5_part_2383 moves5_part_2384)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2386 : MoveTable := (.node moves5_part_2382 moves5_part_2385)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2387 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2389 : MoveTable := (.node moves5_part_2387 moves5_part_2388)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2392 : MoveTable := (.node moves5_part_2390 moves5_part_2391)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2393 : MoveTable := (.node moves5_part_2389 moves5_part_2392)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2394 : MoveTable := (.node moves5_part_2386 moves5_part_2393)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2395 : MoveTable := (.node moves5_part_2379 moves5_part_2394)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2398 : MoveTable := (.node moves5_part_2396 moves5_part_2397)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2401 : MoveTable := (.node moves5_part_2399 moves5_part_2400)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2402 : MoveTable := (.node moves5_part_2398 moves5_part_2401)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2404 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2405 : MoveTable := (.node moves5_part_2403 moves5_part_2404)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2408 : MoveTable := (.node moves5_part_2406 moves5_part_2407)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2409 : MoveTable := (.node moves5_part_2405 moves5_part_2408)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2410 : MoveTable := (.node moves5_part_2402 moves5_part_2409)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2413 : MoveTable := (.node moves5_part_2411 moves5_part_2412)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2416 : MoveTable := (.node moves5_part_2414 moves5_part_2415)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2417 : MoveTable := (.node moves5_part_2413 moves5_part_2416)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2419 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2420 : MoveTable := (.node moves5_part_2418 moves5_part_2419)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2423 : MoveTable := (.node moves5_part_2421 moves5_part_2422)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2424 : MoveTable := (.node moves5_part_2420 moves5_part_2423)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2425 : MoveTable := (.node moves5_part_2417 moves5_part_2424)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2426 : MoveTable := (.node moves5_part_2410 moves5_part_2425)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2427 : MoveTable := (.node moves5_part_2395 moves5_part_2426)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2428 : MoveTable := (.node moves5_part_2364 moves5_part_2427)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2429 : MoveTable := (.leaf (⟨10, 1, (1,
    0, 0), ((1, -18, -6), (-18, 1, -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x8aa48bcce6a098072ead0d8837a4b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2430 : MoveTable := (.leaf (⟨7, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17),
    (-18, 1, 6)), 0x27, 0xca83, 0, 0x34dcb01cb2b3d8a68e0120a978a6a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2431 : MoveTable := (.node moves5_part_2429 moves5_part_2430)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2432 : MoveTable := (.leaf (⟨4, 2, (18,
    0, 0), ((-1, 6, 18), (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0,
    0x40295089a76262f219d7828ab1ca76⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2433 : MoveTable := (.leaf (⟨9, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1),
    (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x30ec0bbc4d4963322d0e5569009d92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2434 : MoveTable := (.node moves5_part_2432 moves5_part_2433)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2435 : MoveTable := (.node moves5_part_2431 moves5_part_2434)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2436 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, 6, -18), (-18, 6,
    1), (-6, -17, -6)), 0xd8, 0x2b10a, 0,
    0x715903c481a584a6ad03abc06bce49⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2437 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 6, 18), (18, -6,
    1), (6,
    17, -6)), 0x8d, 0x56a1, 0, 0xaaa143864c591c82a671198167dda2⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2438 : MoveTable := (.node moves5_part_2436 moves5_part_2437)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2439 : MoveTable := (.leaf (⟨9, 6, (1, 0,
    0), ((1, 18, -6), (18, 1, 6), (-6, 6, 17)), 0xb1, 0x429d, 0,
    0x89883532e2435d22ccef4d975a4020⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2440 : MoveTable := (.leaf (⟨9, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2441 : MoveTable := (.node moves5_part_2439 moves5_part_2440)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2442 : MoveTable := (.node moves5_part_2438 moves5_part_2441)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2443 : MoveTable := (.node moves5_part_2435 moves5_part_2442)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2444 : MoveTable := (.leaf (⟨5, 9, (10, 0, 0), ((-17, 6, 6), (6, 18,
    -1), (-6, 1, -18)), 0x72, 0x19942, 0,
    0x2b4670cc517b1d20212b3548a85e96⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2445 : MoveTable := (.leaf (⟨2, 8, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1),
    (-6, 1, 18)), 0x8d, 0x13a21, 0, 0x100c1932037b6ce4112aa1ee5ac66b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2446 : MoveTable := (.node moves5_part_2444 moves5_part_2445)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2447 : MoveTable := (.leaf (⟨10, 8,
    (9, 0, 0), ((17, 6, -6), (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0,
    0x895679d2b751128736cf6046080a46⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2448 : MoveTable := (.leaf (⟨6, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    -1, 18),
    (6, -18, 1)), 0x4e, 0x10665, 0, 0x1dc33945303a968635f52184575814⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2449 : MoveTable := (.node moves5_part_2447 moves5_part_2448)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2450 : MoveTable := (.node moves5_part_2446 moves5_part_2449)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2451 : MoveTable := (.leaf (⟨5, 16, (14, 0, 0), ((15, 10, 6), (-10, 6,
    15), (6, -15, 10)), 0x1e, 0x3855, 0,
    0x4846a911c72d50605ed063e2b14db4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2452 : MoveTable := (.leaf (⟨7, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0, 0xb01e8188eb504b1a92933498ebb609⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2453 : MoveTable := (.node moves5_part_2451 moves5_part_2452)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2454 : MoveTable := (.leaf (⟨3, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6c695726c03ceec28a437996142890⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2455 : MoveTable := (.leaf (⟨4, 17, (14, 0, 0), ((15, -10, -6), (6,
    15, -10),
    (10, 6, 15)), 0x2d, 0x11ac4, 0, 0x2301141cab126c69ca8383ee1555cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2456 : MoveTable := (.node moves5_part_2454 moves5_part_2455)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2457 : MoveTable := (.node moves5_part_2453 moves5_part_2456)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2458 : MoveTable := (.node moves5_part_2450 moves5_part_2457)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2459 : MoveTable := (.node moves5_part_2443 moves5_part_2458)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2460 : MoveTable := (.leaf (⟨10, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15, -10)), 0x1e,
    0x3a8c, 0, 0x63d16a166e81ef19082b329241d40d⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2461 : MoveTable := (.leaf (⟨7, 16, (5, 0, 0), ((-15, -6, -10),
    (10, -15, -6), (-6, -10, 15)), 0x36, 0x1832a, 0, 0x9ae8f6b05185ec035505228e172643⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2462 : MoveTable := (.node moves5_part_2460 moves5_part_2461)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2463 : MoveTable := (.leaf (⟨8, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b, 0,
    0x2410a585e690ca2bb0f3b01c9a55b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2464 : MoveTable := (.leaf (⟨2, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10),
    (-10, 6, -15)), 0xd2, 0xa8c5, 0, 0x7c037aa9ae94c74488d6612203a165⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2465 : MoveTable := (.node moves5_part_2463 moves5_part_2464)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2466 : MoveTable := (.node moves5_part_2462 moves5_part_2465)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2469 : MoveTable := (.node moves5_part_2467 moves5_part_2468)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2472 : MoveTable := (.node moves5_part_2470 moves5_part_2471)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2473 : MoveTable := (.node moves5_part_2469 moves5_part_2472)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2474 : MoveTable := (.node moves5_part_2466 moves5_part_2473)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2477 : MoveTable := (.node moves5_part_2475 moves5_part_2476)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2480 : MoveTable := (.node moves5_part_2478 moves5_part_2479)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2481 : MoveTable := (.node moves5_part_2477 moves5_part_2480)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2483 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2484 : MoveTable := (.node moves5_part_2482 moves5_part_2483)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2487 : MoveTable := (.node moves5_part_2485 moves5_part_2486)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2488 : MoveTable := (.node moves5_part_2484 moves5_part_2487)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2489 : MoveTable := (.node moves5_part_2481 moves5_part_2488)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2490 : MoveTable := (.node moves5_part_2474 moves5_part_2489)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2491 : MoveTable := (.node moves5_part_2459 moves5_part_2490)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2492 : MoveTable := (.leaf (⟨0, 1, (15, 0, 0),
    ((-3, 22, 6), (14, -3, 18), (-18, -6, 13)), 0x1e, 0x1c0a9, 0x800432aa4e8aded0988c4a267, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2493 : MoveTable := (.leaf (⟨3, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a,
    0x13131439475bc06215a194073, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2494 : MoveTable := (.node moves5_part_2492 moves5_part_2493)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2495 : MoveTable := (.leaf (⟨2, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0x6cc2b61128709432c4d201df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2496 : MoveTable := (.leaf (⟨11, 23, (15, 0,
    0), ((-3, 6, -22), (14, 18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0x1bc417124b8362a4158031d33,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2497 : MoveTable := (.node moves5_part_2495 moves5_part_2496)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2498 : MoveTable := (.node moves5_part_2494 moves5_part_2497)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2499 : MoveTable := (.leaf (⟨9, 16, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (-18, -13, -6)),
    0xc9, 0x58ca, 0x315844446d4c9d3828013bc4b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2500 : MoveTable := (.leaf (⟨6, 22, (8, 0, 0), ((3, 18, 14), (-22,
    6, -3), (6, 13, -18)), 0xc9, 0x152e0, 0x501914a0b312c727c0c171da4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2501 : MoveTable := (.node moves5_part_2499 moves5_part_2500)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2502 : MoveTable := (.leaf (⟨3,
    18, (8, 0, 0), ((3, 14, -18), (6, -18, -13), (22, 3, 6)), 0x2d, 0x1d284,
    0x6a26332e493860a609ee04485, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2503 : MoveTable := (.leaf (⟨4, 16, (8, 0, 0), ((3, 22, 6), (14, 3,
    -18), (18,
    -6, 13)), 0x1e, 0x5313, 0x290cc8b50394d2e0bd4b80807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2504 : MoveTable := (.node moves5_part_2502 moves5_part_2503)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2505 : MoveTable := (.node moves5_part_2501 moves5_part_2504)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2506 : MoveTable := (.node moves5_part_2498 moves5_part_2505)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2507 : MoveTable := (.leaf (⟨0,
    10, (7, 0, 0), ((-13, 18, 6), (-6, 3, -22), (18, 14, -3)), 0xd8, 0x2b460,
    0x80632309276290b2026e2b5e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2508 : MoveTable := (.leaf (⟨11, 15, (16, 0, 0), ((13, -6, 18), (-6,
    -22, -3),
    (-18, 3, 14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2509 : MoveTable := (.node moves5_part_2507 moves5_part_2508)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2510 : MoveTable := (.leaf (⟨1, 10, (7, 0,
    0), ((-13, -6, 18), (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0xca1111cc952d887340323e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2511 : MoveTable := (.leaf (⟨10, 14, (16, 0, 0), ((13, 18, 6), (-18,
    14, -3), (6, 3, -22)), 0x1b, 0x22343,
    0x7b08d2a8035a13134a079b841, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2512 : MoveTable := (.node moves5_part_2510 moves5_part_2511)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2513 : MoveTable := (.node moves5_part_2509 moves5_part_2512)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2514 : MoveTable := (.leaf (⟨11, 10, (7, 0, 0), ((-13, -6, -18),
    (-6, 22, -3), (18, 3, -14)), 0x1b, 0x1d811, 0x49cc28ca015a90c6b860790b3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2515 : MoveTable := (.leaf (⟨7, 14,
    (16, 0, 0), ((13, 18, -6), (-18, 14, 3), (6, 3, 22)), 0x4e, 0x1422b,
    0x1a8056b08f42e29918f074c22, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2516 : MoveTable := (.node moves5_part_2514 moves5_part_2515)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2517 : MoveTable := (.leaf (⟨4, 9, (16, 0, 0), ((13, -18, 6), (-6, 3,
    22), (18, 14, 3)), 0x8d, 0x5313, 0x154189a534bd0b38db07088c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2518 : MoveTable := (.leaf (⟨3, 11, (7, 0, 0),
    ((-13, 6, 18), (-18, 3, -14), (-6, -22, 3)), 0x72, 0x1560c, 0x3146814a7072969884ed201ec,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2519 : MoveTable := (.node moves5_part_2517 moves5_part_2518)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2520 : MoveTable := (.node moves5_part_2516 moves5_part_2519)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2521 : MoveTable := (.node moves5_part_2513 moves5_part_2520)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2522 : MoveTable := (.node moves5_part_2506 moves5_part_2521)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2523 : MoveTable := (.leaf (⟨9, 4, (15, 0, 0), ((-3, -14, -18), (-6,
    18,
    -13), (22, 3, -6)), 0xd2, 0x2340d, 0x429c7125910196f1ce5068485, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2524 : MoveTable := (.leaf (⟨1, 5, (15, 0,
    0), ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0x3410c8846773e6a91169034a2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2525 : MoveTable := (.node moves5_part_2523 moves5_part_2524)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2526 : MoveTable := (.leaf (⟨8, 16, (15, 0, 0), ((-3, -6, -22), (-14,
    18, -3), (-18, -13, 6)), 0x36,
    0x2885a, 0x6c468215869266e5402079d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2527 : MoveTable := (.leaf (⟨4, 0, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (-6, -13, -18)), 0x63, 0x21558, 0x624886866b50dc27c007348b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2528 : MoveTable := (.node moves5_part_2526 moves5_part_2527)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2529 : MoveTable := (.node moves5_part_2525 moves5_part_2528)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2530 : MoveTable := (.leaf (⟨0, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0x49513530111c84b691c7305f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2531 : MoveTable := (.leaf (⟨10, 23, (15, 0, 0), ((-3, 6, 22), (14,
    18, -3),
    (18, -13, 6)), 0x63, 0x2b214, 0x5924e0bc436c1512a00c39a69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2532 : MoveTable := (.node moves5_part_2530 moves5_part_2531)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2533 : MoveTable := (.leaf (⟨5, 19, (8, 0,
    0), ((3, -22, 6), (18, 6, 13), (-14, 3, 18)), 0x87, 0x2a318, 0x9a5e73080d5b21219221428ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2534 : MoveTable := (.leaf (⟨10, 17, (15, 0, 0), ((-3, 14, 18), (-22,
    3, -6), (6, 18, -13)), 0xb4, 0x298d0,
    0x1414b7c9278a08501873731a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2535 : MoveTable := (.node moves5_part_2533 moves5_part_2534)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2536 : MoveTable := (.node moves5_part_2532 moves5_part_2535)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2537 : MoveTable := (.node moves5_part_2529 moves5_part_2536)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2539 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2540 : MoveTable := (.node moves5_part_2538 moves5_part_2539)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2543 : MoveTable := (.node moves5_part_2541 moves5_part_2542)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2544 : MoveTable := (.node moves5_part_2540 moves5_part_2543)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2546 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2547 : MoveTable := (.node moves5_part_2545 moves5_part_2546)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2548 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2550 : MoveTable := (.node moves5_part_2548 moves5_part_2549)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2551 : MoveTable := (.node moves5_part_2547 moves5_part_2550)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2552 : MoveTable := (.node moves5_part_2544 moves5_part_2551)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2553 : MoveTable := (.node moves5_part_2537 moves5_part_2552)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2554 : MoveTable := (.node moves5_part_2522 moves5_part_2553)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2555 : MoveTable := (.node moves5_part_2491 moves5_part_2554)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2556 : MoveTable := (.node moves5_part_2428 moves5_part_2555)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2557 : MoveTable := (.node moves5_part_2301 moves5_part_2556)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665,
    0x91d061308b4cdaa7ba2180065, 0xabcca2168363a4282408bb6cb09e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2559 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2560 : MoveTable := (.node moves5_part_2558 moves5_part_2559)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2562 : MoveTable := (.leaf (⟨2, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948,
    0x282d48a04449eb194cc3ba33, 0x916957dd4498d696c581102d071d06⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2563 : MoveTable := (.node moves5_part_2561 moves5_part_2562)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2564 : MoveTable := (.node moves5_part_2560 moves5_part_2563)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2565 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2567 : MoveTable := (.node moves5_part_2565 moves5_part_2566)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2570 : MoveTable := (.node moves5_part_2568 moves5_part_2569)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2571 : MoveTable := (.node moves5_part_2567 moves5_part_2570)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2572 : MoveTable := (.node moves5_part_2564 moves5_part_2571)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2575 : MoveTable := (.node moves5_part_2573 moves5_part_2574)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2577 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2578 : MoveTable := (.node moves5_part_2576 moves5_part_2577)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2579 : MoveTable := (.node moves5_part_2575 moves5_part_2578)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2580 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2582 : MoveTable := (.node moves5_part_2580 moves5_part_2581)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2585 : MoveTable := (.node moves5_part_2583 moves5_part_2584)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2586 : MoveTable := (.node moves5_part_2582 moves5_part_2585)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2587 : MoveTable := (.node moves5_part_2579 moves5_part_2586)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2588 : MoveTable := (.node moves5_part_2572 moves5_part_2587)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2591 : MoveTable := (.node moves5_part_2589 moves5_part_2590)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2594 : MoveTable := (.node moves5_part_2592 moves5_part_2593)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2595 : MoveTable := (.node moves5_part_2591 moves5_part_2594)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2597 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2598 : MoveTable := (.node moves5_part_2596 moves5_part_2597)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2601 : MoveTable := (.node moves5_part_2599 moves5_part_2600)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2602 : MoveTable := (.node moves5_part_2598 moves5_part_2601)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2603 : MoveTable := (.node moves5_part_2595 moves5_part_2602)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2606 : MoveTable := (.node moves5_part_2604 moves5_part_2605)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2609 : MoveTable := (.node moves5_part_2607 moves5_part_2608)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2610 : MoveTable := (.node moves5_part_2606 moves5_part_2609)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2611 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2612 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2613 : MoveTable := (.node moves5_part_2611 moves5_part_2612)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2616 : MoveTable := (.node moves5_part_2614 moves5_part_2615)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2617 : MoveTable := (.node moves5_part_2613 moves5_part_2616)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2618 : MoveTable := (.node moves5_part_2610 moves5_part_2617)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2619 : MoveTable := (.node moves5_part_2603 moves5_part_2618)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2620 : MoveTable := (.node moves5_part_2588 moves5_part_2619)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0),
    ((-3, -4, 0), (0, 0, 5), (4, -3, 0)), 0x2d, 0, 0x514e220c28934067452b9be0c,
    0x25ec9934ae9855178050a2c683b2a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3), (0, 5,
    0)), 0x36, 0, 0x305043a40578a0353a6d64572, 0x5be8c01a512d6e81cdc14b542858e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2623 : MoveTable := (.node moves5_part_2621 moves5_part_2622)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4, 0, -3)), 0x93, 0, 0x32c64015220b8f1621f29b60a,
    0x202724056f614f7a24d68d4628354e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0,
    5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0x619f15ca80aa0b79846e159a449d50⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2626 : MoveTable := (.node moves5_part_2624 moves5_part_2625)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2627 : MoveTable := (.node moves5_part_2623 moves5_part_2626)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0, 0), (0, 4, -3),
    (0, 3, 4)), 0x1b, 0,
    0x308a14ad0a9ca3061c6d7100f, 0x2bda60b9825216919c0484653a56d7⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0),
    ((5, 0, 0), (0, -4, -3), (0, -3, 4)), 0xb1, 0, 0x4a16a314418c27203dc41b587,
    0x8c272ad2f638c804292b794cd7044c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2630 : MoveTable := (.node moves5_part_2628 moves5_part_2629)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2633 : MoveTable := (.node moves5_part_2631 moves5_part_2632)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2634 : MoveTable := (.node moves5_part_2630 moves5_part_2633)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2635 : MoveTable := (.node moves5_part_2627 moves5_part_2634)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2638 : MoveTable := (.node moves5_part_2636 moves5_part_2637)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2641 : MoveTable := (.node moves5_part_2639 moves5_part_2640)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2642 : MoveTable := (.node moves5_part_2638 moves5_part_2641)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2645 : MoveTable := (.node moves5_part_2643 moves5_part_2644)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2648 : MoveTable := (.node moves5_part_2646 moves5_part_2647)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2649 : MoveTable := (.node moves5_part_2645 moves5_part_2648)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2650 : MoveTable := (.node moves5_part_2642 moves5_part_2649)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2651 : MoveTable := (.node moves5_part_2635 moves5_part_2650)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2654 : MoveTable := (.node moves5_part_2652 moves5_part_2653)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2657 : MoveTable := (.node moves5_part_2655 moves5_part_2656)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2658 : MoveTable := (.node moves5_part_2654 moves5_part_2657)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2661 : MoveTable := (.node moves5_part_2659 moves5_part_2660)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2664 : MoveTable := (.node moves5_part_2662 moves5_part_2663)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2665 : MoveTable := (.node moves5_part_2661 moves5_part_2664)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2666 : MoveTable := (.node moves5_part_2658 moves5_part_2665)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2669 : MoveTable := (.node moves5_part_2667 moves5_part_2668)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2672 : MoveTable := (.node moves5_part_2670 moves5_part_2671)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2673 : MoveTable := (.node moves5_part_2669 moves5_part_2672)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2676 : MoveTable := (.node moves5_part_2674 moves5_part_2675)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2679 : MoveTable := (.node moves5_part_2677 moves5_part_2678)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2680 : MoveTable := (.node moves5_part_2676 moves5_part_2679)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2681 : MoveTable := (.node moves5_part_2673 moves5_part_2680)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2682 : MoveTable := (.node moves5_part_2666 moves5_part_2681)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2683 : MoveTable := (.node moves5_part_2651 moves5_part_2682)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2684 : MoveTable := (.node moves5_part_2620 moves5_part_2683)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2685 : MoveTable := (.leaf (⟨4, 6, (1,
    0, 0), ((1, -18, -6), (18, -1, 6), (-6, -6, 17)), 0x1b, 0x20a99, 0,
    0xb26ab85001995e76a24e3446462857⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2686 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -18, 6), (-18, 1,
    6), (-6,
    -6, -17)), 0xe4, 0x1d811, 0, 0x9992f956e01ad0d558548c025238ec⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2687 : MoveTable := (.node moves5_part_2685 moves5_part_2686)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2688 : MoveTable := (.leaf (⟨7, 0, (1, 0,
    0), ((1, -6, -18), (-18, -6, 1), (-6, 17, -6)), 0x8d, 0x1d508, 0,
    0x7d4c09dd325b468b51422ba0c89c24⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2689 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6,
    -17, -6)), 0x27, 0x2b460, 0, 0x9227830ae50ad41a16d4ca77301f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2690 : MoveTable := (.node moves5_part_2688 moves5_part_2689)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2691 : MoveTable := (.node moves5_part_2687 moves5_part_2690)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2692 : MoveTable := (.leaf (⟨10,
    4, (18, 0, 0), ((-1, -6, 18), (-6, -17, -6), (18, -6, -1)), 0x4e, 0x2a318, 0,
    0x785d41c8e2bd4cb625408b4859c2c8⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2693 : MoveTable := (.leaf (⟨3, 0, (1, 0, 0), ((1, 6, 18), (-18, 6,
    -1), (-6,
    -17, 6)), 0x72, 0x1d062, 0, 0x926f301aaf40dab12a96204f1641c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2694 : MoveTable := (.node moves5_part_2692 moves5_part_2693)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2695 : MoveTable := (.leaf (⟨1, 3, (18, 0,
    0), ((-1, -18, 6), (6, -6, -17), (-18, -1, -6)), 0x72, 0xd0d4, 0,
    0x1d2d172c577a547806486918031675⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2696 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18,
    1, -6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2697 : MoveTable := (.node moves5_part_2695 moves5_part_2696)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2698 : MoveTable := (.node moves5_part_2694 moves5_part_2697)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2699 : MoveTable := (.node moves5_part_2691 moves5_part_2698)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2700 : MoveTable := (.leaf (⟨9, 10, (9, 0, 0), ((17, -6, -6), (6, -1,
    18), (-6, -18, 1)), 0xb1, 0x10b0b, 0,
    0x82632986e342d47abdaca02ce288c4⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2701 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1),
    (-6, 1, 18)), 0xd8, 0xb82a, 0, 0xa5a17228d54ac08749ec1443319cad⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2702 : MoveTable := (.node moves5_part_2700 moves5_part_2701)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2703 : MoveTable := (.leaf (⟨8, 9, (10,
    0, 0), ((-17, -6, 6), (6, -18, -1), (-6, -1, -18)), 0x27, 0xb544, 0,
    0xa9944bc2d44016963e4e694e398622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2704 : MoveTable := (.leaf (⟨4, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18),
    (6, -18, 1)), 0xe4, 0x1306c, 0, 0x91a0218181b3dcd4a144ade7459e25⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2705 : MoveTable := (.node moves5_part_2703 moves5_part_2704)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2706 : MoveTable := (.node moves5_part_2702 moves5_part_2705)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2707 : MoveTable := (.leaf (⟨10, 13, (5, 0, 0), ((-15, -10, -6), (-6,
    15, -10), (10, -6, -15)), 0x2d, 0xaa1c, 0,
    0x6ce2e3d952801f4a88855a06cb8526⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2708 : MoveTable := (.leaf (⟨10, 12, (5, 0, 0), ((-15, -6, 10), (-10,
    15, -6),
    (-6, -10, -15)), 0x63, 0x1832a, 0, 0x1c96cb42af6d2e43c426981092a84e⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2709 : MoveTable := (.node moves5_part_2707 moves5_part_2708)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2710 : MoveTable := (.leaf (⟨3, 12,
    (5, 0, 0), ((-15, 6, -10), (-10, -15, 6), (-6, 10, 15)), 0xc9, 0x18561, 0,
    0x7d61662e4325e8d30627709454a013⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2711 : MoveTable := (.leaf (⟨3, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6,
    15, -10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2712 : MoveTable := (.node moves5_part_2710 moves5_part_2711)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2713 : MoveTable := (.node moves5_part_2709 moves5_part_2712)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2714 : MoveTable := (.node moves5_part_2706 moves5_part_2713)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2715 : MoveTable := (.node moves5_part_2699 moves5_part_2714)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2716 : MoveTable := (.leaf (⟨2, 13, (14, 0, 0), ((15, -10, 6), (6, 15,
    10), (-10, -6, 15)), 0xd2, 0x1181d,
    0, 0x42d830dcc9154a40428f9b5d1b1e4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2717 : MoveTable := (.leaf (⟨4, 13, (14, 0, 0), ((15, 6, 10), (6, 10,
    -15),
    (-10, 15, 6)), 0x39, 0x11163, 0, 0xb0c84aee328895a01f0b3a53534f1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2718 : MoveTable := (.node moves5_part_2716 moves5_part_2717)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2719 : MoveTable := (.leaf (⟨6, 16,
    (14, 0, 0), ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0x8898d7d17305af02a2a61c92e09d44⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2720 : MoveTable := (.leaf (⟨9, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (6, -15, -10)), 0x4b, 0x1888d, 0, 0x6d0538ad8fb4017418b571e441a921⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2721 : MoveTable := (.node moves5_part_2719 moves5_part_2720)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2722 : MoveTable := (.node moves5_part_2718 moves5_part_2721)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2725 : MoveTable := (.node moves5_part_2723 moves5_part_2724)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2728 : MoveTable := (.node moves5_part_2726 moves5_part_2727)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2729 : MoveTable := (.node moves5_part_2725 moves5_part_2728)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2730 : MoveTable := (.node moves5_part_2722 moves5_part_2729)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2733 : MoveTable := (.node moves5_part_2731 moves5_part_2732)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2736 : MoveTable := (.node moves5_part_2734 moves5_part_2735)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2737 : MoveTable := (.node moves5_part_2733 moves5_part_2736)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2739 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2740 : MoveTable := (.node moves5_part_2738 moves5_part_2739)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2743 : MoveTable := (.node moves5_part_2741 moves5_part_2742)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2744 : MoveTable := (.node moves5_part_2740 moves5_part_2743)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2745 : MoveTable := (.node moves5_part_2737 moves5_part_2744)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2746 : MoveTable := (.node moves5_part_2730 moves5_part_2745)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2747 : MoveTable := (.node moves5_part_2715 moves5_part_2746)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2748 : MoveTable := (.leaf (⟨8, 23, (15, 0, 0),
    ((-3, 22, 6), (14, -3, 18), (18, 6, -13)), 0x4b, 0x1d062, 0x7846222dd26aa1101cb342586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2749 : MoveTable := (.leaf (⟨0, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811,
    0x1cd0d4c966540272922073c4c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2750 : MoveTable := (.node moves5_part_2748 moves5_part_2749)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2751 : MoveTable := (.leaf (⟨7, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6,
    3), (-6, 13, -18)), 0xc9, 0x14741, 0x740c878d4b695241483138193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2752 : MoveTable := (.leaf (⟨6, 1, (8, 0, 0),
    ((3, -6, 22), (-14, -18, -3), (18, -13, -6)), 0xc9, 0x1c445, 0x14060915ca7c5ab492613990c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2753 : MoveTable := (.node moves5_part_2751 moves5_part_2752)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2754 : MoveTable := (.node moves5_part_2750 moves5_part_2753)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2755 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)),
    0x63, 0x1ca0a, 0xe02538b25b62f620c70cc89, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2756 : MoveTable := (.leaf (⟨0, 4, (15, 0, 0), ((-3, -18, -14),
    (-6, -13, 18), (22, -6, 3)), 0xc6, 0x1c0a9, 0x48a2c520ee02ccf9346499601, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2757 : MoveTable := (.node moves5_part_2755 moves5_part_2756)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2758 : MoveTable := (.leaf (⟨7, 22, (15, 0, 0), ((-3, -14, 18), (22,
    3, 6), (-6, 18, 13)), 0xb4, 0x1560c,
    0x62a202a66818a4b719af240e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2759 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14,
    -3, 18)), 0xd2, 0x14741, 0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2760 : MoveTable := (.node moves5_part_2758 moves5_part_2759)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2761 : MoveTable := (.node moves5_part_2757 moves5_part_2760)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2762 : MoveTable := (.node moves5_part_2754 moves5_part_2761)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2763 : MoveTable := (.leaf (⟨3,
    15, (7, 0, 0), ((-13, 18, 6), (6, -3, 22), (18, 14, -3)), 0x72, 0x2046b,
    0x61dcd0116182149119f11ca65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2764 : MoveTable := (.leaf (⟨0, 15, (7, 0, 0), ((-13, 6, -18), (6, 22,
    3), (18,
    -3, -14)), 0x1b, 0x202d5, 0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2765 : MoveTable := (.node moves5_part_2763 moves5_part_2764)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2766 : MoveTable := (.leaf (⟨4, 8, (7, 0, 0),
    ((-13, -6, 18), (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0x2c2330904b429a963c6703a46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2767 : MoveTable := (.leaf (⟨2, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558,
    0x63c6e124e442d520c660834a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2768 : MoveTable := (.node moves5_part_2766 moves5_part_2767)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2769 : MoveTable := (.node moves5_part_2765 moves5_part_2768)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2770 : MoveTable := (.leaf (⟨4, 12, (16, 0, 0), ((13, 6, 18),
    (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0x418e36b9e052d338c8418148c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2771 : MoveTable := (.leaf (⟨11, 11,
    (16, 0, 0), ((13, 18, -6), (18, -14, -3), (6, 3, 22)), 0xe4, 0x152e0,
    0x2a0c394053525cb6802c8bce4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2772 : MoveTable := (.node moves5_part_2770 moves5_part_2771)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2773 : MoveTable := (.leaf (⟨9, 11, (16, 0, 0), ((13, -18, 6), (18,
    14,
    3), (6, -3, -22)), 0x1b, 0x15119, 0x1990598a125b92a21df16040d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2774 : MoveTable := (.leaf (⟨8, 8, (7, 0, 0),
    ((-13, 6, 18), (18, -3, 14), (6, 22, -3)), 0x8d, 0xd0d4, 0x888b2c6136a50a9180e19d8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2775 : MoveTable := (.node moves5_part_2773 moves5_part_2774)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2776 : MoveTable := (.node moves5_part_2772 moves5_part_2775)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2777 : MoveTable := (.node moves5_part_2769 moves5_part_2776)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2778 : MoveTable := (.node moves5_part_2762 moves5_part_2777)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2779 : MoveTable := (.leaf (⟨3, 22, (8, 0, 0), ((3, 14, 18), (-22, -3,
    6), (6, -18,
    13)), 0xe1, 0x2a644, 0x4266502a2c10d72339ed81027, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2780 : MoveTable := (.leaf (⟨9, 23, (15, 0, 0), ((-3, -22,
    6), (14, 3, 18), (18, -6, -13)), 0xb4, 0x2b460, 0x2397278c22845aa619092cc07, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2781 : MoveTable := (.node moves5_part_2779 moves5_part_2780)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2782 : MoveTable := (.leaf (⟨10, 20, (8, 0, 0), ((3, 6, 22), (-18,
    -13, 6), (14, -18, 3)), 0x93, 0x298d0,
    0x6400a385c59a22f5c84468d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2783 : MoveTable := (.leaf (⟨7, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22,
    6, 3)), 0x39, 0x23151, 0x720ea60a29581e66c8832cc30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2784 : MoveTable := (.node moves5_part_2782 moves5_part_2783)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2785 : MoveTable := (.node moves5_part_2781 moves5_part_2784)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2786 : MoveTable := (.leaf (⟨10, 18, (8,
    0, 0), ((3, -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x59932434733c02a78184115d1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2787 : MoveTable := (.leaf (⟨7, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5,
    0x489b13cc859310e1a8d0081eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2788 : MoveTable := (.node moves5_part_2786 moves5_part_2787)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2789 : MoveTable := (.leaf (⟨3, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0x9a5e73080d5b21219221428ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2790 : MoveTable := (.leaf (⟨9, 21, (15, 0,
    0), ((-3, 14, 18), (6, 18, -13), (22, -3, 6)), 0x2d, 0x2885a, 0xc50a741649a406188f2635e5,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2791 : MoveTable := (.node moves5_part_2789 moves5_part_2790)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2792 : MoveTable := (.node moves5_part_2788 moves5_part_2791)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2793 : MoveTable := (.node moves5_part_2785 moves5_part_2792)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2794 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2795 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2796 : MoveTable := (.node moves5_part_2794 moves5_part_2795)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2798 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2799 : MoveTable := (.node moves5_part_2797 moves5_part_2798)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2800 : MoveTable := (.node moves5_part_2796 moves5_part_2799)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2801 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2803 : MoveTable := (.node moves5_part_2801 moves5_part_2802)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2806 : MoveTable := (.node moves5_part_2804 moves5_part_2805)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2807 : MoveTable := (.node moves5_part_2803 moves5_part_2806)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2808 : MoveTable := (.node moves5_part_2800 moves5_part_2807)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2809 : MoveTable := (.node moves5_part_2793 moves5_part_2808)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2810 : MoveTable := (.node moves5_part_2778 moves5_part_2809)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2811 : MoveTable := (.node moves5_part_2747 moves5_part_2810)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2812 : MoveTable := (.node moves5_part_2684 moves5_part_2811)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1,
    -2, -2), (-2, -2, 1), (-2, 1, -2)), 0, 0x86ac, 0x719271ccaa4322b849a078444,
    0x1a60c94c555209433ece0ac0dbc4e5⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2814 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2,
    -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44, 0xb50c08a20e3aeeaa95ed990620a64c⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2815 : MoveTable := (.node moves5_part_2813 moves5_part_2814)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x62b7a0a38254e31da261253, 0x4898494c23695f552ee7401d485a26⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1,
    2, 2), (-2, 2, -1), (-2, -1, 2)), 0, 0x8953, 0x3a4ce516635c5882082f03650,
    0xa8a7264123a110a759e629e3768161⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2818 : MoveTable := (.node moves5_part_2816 moves5_part_2817)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2819 : MoveTable := (.node moves5_part_2815 moves5_part_2818)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2822 : MoveTable := (.node moves5_part_2820 moves5_part_2821)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2825 : MoveTable := (.node moves5_part_2823 moves5_part_2824)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2826 : MoveTable := (.node moves5_part_2822 moves5_part_2825)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2827 : MoveTable := (.node moves5_part_2819 moves5_part_2826)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2830 : MoveTable := (.node moves5_part_2828 moves5_part_2829)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2831 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2833 : MoveTable := (.node moves5_part_2831 moves5_part_2832)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2834 : MoveTable := (.node moves5_part_2830 moves5_part_2833)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2837 : MoveTable := (.node moves5_part_2835 moves5_part_2836)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2840 : MoveTable := (.node moves5_part_2838 moves5_part_2839)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2841 : MoveTable := (.node moves5_part_2837 moves5_part_2840)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2842 : MoveTable := (.node moves5_part_2834 moves5_part_2841)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2843 : MoveTable := (.node moves5_part_2827 moves5_part_2842)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2846 : MoveTable := (.node moves5_part_2844 moves5_part_2845)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2848 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2849 : MoveTable := (.node moves5_part_2847 moves5_part_2848)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2850 : MoveTable := (.node moves5_part_2846 moves5_part_2849)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2851 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2853 : MoveTable := (.node moves5_part_2851 moves5_part_2852)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2856 : MoveTable := (.node moves5_part_2854 moves5_part_2855)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2857 : MoveTable := (.node moves5_part_2853 moves5_part_2856)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2858 : MoveTable := (.node moves5_part_2850 moves5_part_2857)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2861 : MoveTable := (.node moves5_part_2859 moves5_part_2860)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2863 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2864 : MoveTable := (.node moves5_part_2862 moves5_part_2863)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2865 : MoveTable := (.node moves5_part_2861 moves5_part_2864)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2866 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2868 : MoveTable := (.node moves5_part_2866 moves5_part_2867)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2871 : MoveTable := (.node moves5_part_2869 moves5_part_2870)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2872 : MoveTable := (.node moves5_part_2868 moves5_part_2871)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2873 : MoveTable := (.node moves5_part_2865 moves5_part_2872)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2874 : MoveTable := (.node moves5_part_2858 moves5_part_2873)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2875 : MoveTable := (.node moves5_part_2843 moves5_part_2874)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2, 0x8946e02ae9351a45ca020beccaa0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911,
    0x4326f386b614a0b251a653925bc403⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2878 : MoveTable := (.node moves5_part_2876 moves5_part_2877)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0, 0x22026281271c04f92e2c6cdca, 0x8c8c0651eb45ea50ba6321ed0129a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0,
    0x11caa40464301b2641f35a62e, 0x715b24dae48a8338080f3558740d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2881 : MoveTable := (.node moves5_part_2879 moves5_part_2880)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2882 : MoveTable := (.node moves5_part_2878 moves5_part_2881)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2883 : MoveTable := (.leaf (⟨10,
    4, (0, 2, 0), ((5, 0, 0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x180e452d0973d8d894d098452,
    0x821349a97773d8d8cab628ce130082⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3,
    4)), 0x1b, 0, 0x5a92800c87731ed34e222ca01, 0x443214c7b4ab16bd8e552e85c269⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2885 : MoveTable := (.node moves5_part_2883 moves5_part_2884)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2888 : MoveTable := (.node moves5_part_2886 moves5_part_2887)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2889 : MoveTable := (.node moves5_part_2885 moves5_part_2888)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2890 : MoveTable := (.node moves5_part_2882 moves5_part_2889)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2891 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2893 : MoveTable := (.node moves5_part_2891 moves5_part_2892)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2895 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2896 : MoveTable := (.node moves5_part_2894 moves5_part_2895)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2897 : MoveTable := (.node moves5_part_2893 moves5_part_2896)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2900 : MoveTable := (.node moves5_part_2898 moves5_part_2899)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2903 : MoveTable := (.node moves5_part_2901 moves5_part_2902)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2904 : MoveTable := (.node moves5_part_2900 moves5_part_2903)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2905 : MoveTable := (.node moves5_part_2897 moves5_part_2904)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2906 : MoveTable := (.node moves5_part_2890 moves5_part_2905)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2909 : MoveTable := (.node moves5_part_2907 moves5_part_2908)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2912 : MoveTable := (.node moves5_part_2910 moves5_part_2911)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2913 : MoveTable := (.node moves5_part_2909 moves5_part_2912)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2916 : MoveTable := (.node moves5_part_2914 moves5_part_2915)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2919 : MoveTable := (.node moves5_part_2917 moves5_part_2918)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2920 : MoveTable := (.node moves5_part_2916 moves5_part_2919)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2921 : MoveTable := (.node moves5_part_2913 moves5_part_2920)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2922 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2924 : MoveTable := (.node moves5_part_2922 moves5_part_2923)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2927 : MoveTable := (.node moves5_part_2925 moves5_part_2926)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2928 : MoveTable := (.node moves5_part_2924 moves5_part_2927)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2931 : MoveTable := (.node moves5_part_2929 moves5_part_2930)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2933 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2934 : MoveTable := (.node moves5_part_2932 moves5_part_2933)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2935 : MoveTable := (.node moves5_part_2931 moves5_part_2934)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2936 : MoveTable := (.node moves5_part_2928 moves5_part_2935)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2937 : MoveTable := (.node moves5_part_2921 moves5_part_2936)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2938 : MoveTable := (.node moves5_part_2906 moves5_part_2937)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2939 : MoveTable := (.node moves5_part_2875 moves5_part_2938)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2940 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (-18, 1, -6)), 0xd8,
    0x2a80b, 0, 0x1b8ef1065435d7553009992d143605⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2941 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -18, 6), (-6,
    -6, -17), (-18, 1, 6)), 0xd8, 0x14a58, 0, 0xd1a8380558b1e9712e619670b2a4b⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2942 : MoveTable := (.node moves5_part_2940 moves5_part_2941)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2943 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0x6c4a484d164b00aadd660be8e90c47⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2944 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6),
    (-18, -6, -1)), 0xb1, 0x2a0e1, 0, 0x11e43a382f59ab70292c45a13291b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2945 : MoveTable := (.node moves5_part_2943 moves5_part_2944)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2946 : MoveTable := (.node moves5_part_2942 moves5_part_2945)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2947 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x5416590ed3312ee4b1f1022b4104ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2948 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6),
    (-18, 6, -1)), 0xe4, 0xd423, 0, 0x8ae9718ace49dea0a212014956cd86⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2949 : MoveTable := (.node moves5_part_2947 moves5_part_2948)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2950 : MoveTable := (.leaf (⟨3, 4, (1,
    0, 0), ((1, 18, -6), (6, -6, -17), (-18, -1, -6)), 0x8d, 0x1560c, 0,
    0x24e366a0b062920b9aab70de708a92⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2951 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17),
    (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x9d4c5601a49220151de915dcbb4474⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2952 : MoveTable := (.node moves5_part_2950 moves5_part_2951)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2953 : MoveTable := (.node moves5_part_2949 moves5_part_2952)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2954 : MoveTable := (.node moves5_part_2946 moves5_part_2953)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2955 : MoveTable := (.leaf (⟨5, 8, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (-6, 1, -18)), 0x27, 0x1ab01, 0,
    0x9aeb1b96874a904b39ed80e4c30440⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2956 : MoveTable := (.leaf (⟨3, 9, (9, 0, 0), ((17, -6, 6), (-6, 1,
    18), (6,
    18, 1)), 0x1b, 0x19aa0, 0, 0x8c458b66773e4c4816881286b56ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2957 : MoveTable := (.node moves5_part_2955 moves5_part_2956)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2958 : MoveTable := (.leaf (⟨3, 9, (9, 0,
    0), ((17, 6, -6), (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0,
    0xa9944bc2d44016963e4e694e398622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2959 : MoveTable := (.leaf (⟨1, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1),
    (-6, -1, 18)), 0x27, 0x14e5, 0, 0x4c50b49141ad2a731b1394c17d497⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2960 : MoveTable := (.node moves5_part_2958 moves5_part_2959)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2961 : MoveTable := (.node moves5_part_2957 moves5_part_2960)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2962 : MoveTable := (.leaf (⟨7,
    15, (14, 0, 0), ((15, 10, 6), (-10, 6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0,
    0x7deac2491198dd0b0406524eda1562⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2963 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0, 0xb01e8188eb504b1a92933498ebb609⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2964 : MoveTable := (.node moves5_part_2962 moves5_part_2963)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2965 : MoveTable := (.leaf (⟨8, 16,
    (14, 0, 0), ((15, -6, 10), (-10, -15, 6), (6, -10, -15)), 0x63, 0x3529, 0,
    0x510274b872a98a8bc0165cdf463622⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2966 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x8a244656ef838733003612cb469d2a⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2967 : MoveTable := (.node moves5_part_2965 moves5_part_2966)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2968 : MoveTable := (.node moves5_part_2964 moves5_part_2967)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2969 : MoveTable := (.node moves5_part_2961 moves5_part_2968)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2970 : MoveTable := (.node moves5_part_2954 moves5_part_2969)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2971 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6, 15)), 0x78,
    0x11ac4, 0, 0x6b93281aec99295884aa121603d86f⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2972 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 6, 10),
    (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0, 0x2b4495aa873041680dd39323743c95⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2973 : MoveTable := (.node moves5_part_2971 moves5_part_2972)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2974 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (-6, 10, -15)), 0xc9, 0x1832a, 0,
    0x3d14b489a5b00269b870a91e8bc592⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2975 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15),
    (6, -15, -10)), 0x4b, 0x1888d, 0, 0x6d0538ad8fb4017418b571e441a921⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2976 : MoveTable := (.node moves5_part_2974 moves5_part_2975)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2977 : MoveTable := (.node moves5_part_2973 moves5_part_2976)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2980 : MoveTable := (.node moves5_part_2978 moves5_part_2979)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2983 : MoveTable := (.node moves5_part_2981 moves5_part_2982)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2984 : MoveTable := (.node moves5_part_2980 moves5_part_2983)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2985 : MoveTable := (.node moves5_part_2977 moves5_part_2984)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2988 : MoveTable := (.node moves5_part_2986 moves5_part_2987)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2991 : MoveTable := (.node moves5_part_2989 moves5_part_2990)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2992 : MoveTable := (.node moves5_part_2988 moves5_part_2991)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2994 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2995 : MoveTable := (.node moves5_part_2993 moves5_part_2994)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_2998 : MoveTable := (.node moves5_part_2996 moves5_part_2997)
/-- Generated certificate helper. -/
noncomputable def moves5_part_2999 : MoveTable := (.node moves5_part_2995 moves5_part_2998)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3000 : MoveTable := (.node moves5_part_2992 moves5_part_2999)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3001 : MoveTable := (.node moves5_part_2985 moves5_part_3000)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3002 : MoveTable := (.node moves5_part_2970 moves5_part_3001)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3003 : MoveTable := (.leaf (⟨7, 2, (15, 0, 0),
    ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0x910c00ae6f825ac114ee42a23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3004 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a,
    0x13131439475bc06215a194073, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3005 : MoveTable := (.node moves5_part_3003 moves5_part_3004)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3006 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3, 18, 14), (6, -13,
    18), (-22, -6, 3)), 0x6c, 0x454b, 0x7c8aa681696050734c50191d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3007 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0),
    ((-3, 6, -22), (18, -13, -6), (14, 18, 3)), 0x6c, 0x140cd, 0x34804985eb6c18941e221954e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3008 : MoveTable := (.node moves5_part_3006 moves5_part_3007)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3009 : MoveTable := (.node moves5_part_3005 moves5_part_3008)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3010 : MoveTable := (.leaf (⟨1, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)), 0x9c,
    0x4ad1, 0x392654b45143a4c7ac203406a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3011 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 18, 14), (22, -6,
    3),
    (6, 13, -18)), 0x63, 0x1422b, 0x41a0e5a86f224ad9b00788642, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3012 : MoveTable := (.node moves5_part_3010 moves5_part_3011)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3013 : MoveTable := (.leaf (⟨7, 18, (8, 0,
    0), ((3, 14, -18), (6, -18, -13), (22, 3, 6)), 0x2d, 0x1d284, 0x6a26332e493860a609ee04485,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3014 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741,
    0x18927cd61635301c54871ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3015 : MoveTable := (.node moves5_part_3013 moves5_part_3014)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3016 : MoveTable := (.node moves5_part_3012 moves5_part_3015)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3017 : MoveTable := (.node moves5_part_3009 moves5_part_3016)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3018 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -18,
    -6), (-6, 3, -22), (18, 14, -3)), 0x27, 0x282a3, 0x99a51095407a56819e0d13984, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3019 : MoveTable := (.leaf (⟨5,
    15, (16, 0, 0), ((13, -6, 18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5,
    0x731a758024541281be6229a51, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3020 : MoveTable := (.node moves5_part_3018 moves5_part_3019)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3021 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, -6, 18), (-6,
    22,
    3), (-18, -3, -14)), 0x1b, 0x23a42, 0x39ed198e85aa69944222c184, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3022 : MoveTable := (.leaf (⟨10, 13, (16, 0,
    0), ((13, 18, 6), (18, -14, 3), (-6, -3, 22)), 0xe4, 0x21558, 0x63c6e124e442d520c660834a6,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3023 : MoveTable := (.node moves5_part_3021 moves5_part_3022)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3024 : MoveTable := (.node moves5_part_3020 moves5_part_3023)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3025 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13, 6, 18), (18, 3,
    -14), (-6, 22, -3)),
    0xd8, 0xca83, 0x488877b1c3429729c0258980d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3026 : MoveTable := (.leaf (⟨5, 8, (16, 0, 0), ((13, 18, -6),
    (-18, 14, 3), (-6, -3, -22)), 0x1b, 0xd423, 0x12c248ccb04a9a871ccf93003, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3027 : MoveTable := (.node moves5_part_3025 moves5_part_3026)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3028 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350,
    0x30d07701af5cd490964c89050, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3029 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3),
    (18, -3, 14)), 0x1b, 0x545c, 0x2840a34e327ad288086c391ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3030 : MoveTable := (.node moves5_part_3028 moves5_part_3029)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3031 : MoveTable := (.node moves5_part_3027 moves5_part_3030)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3032 : MoveTable := (.node moves5_part_3024 moves5_part_3031)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3033 : MoveTable := (.node moves5_part_3017 moves5_part_3032)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3034 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b, 0x2205d,
    0x52de3321d02152d04672608e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3035 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, -22, 6), (18, -6,
    -13),
    (14, 3, 18)), 0x78, 0x22629, 0xcd6f918806b20988d0a3b845, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3036 : MoveTable := (.node moves5_part_3034 moves5_part_3035)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3037 : MoveTable := (.leaf (⟨0, 2, (15, 0,
    0), ((-3, -6, -22), (18, 13, -6), (14, -18, 3)), 0xc6, 0x22ac8, 0x9bc2b30244625b05386588907,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3038 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151,
    0x720ea60a29581e66c8832cc30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3039 : MoveTable := (.node moves5_part_3037 moves5_part_3038)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3040 : MoveTable := (.node moves5_part_3036 moves5_part_3039)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3041 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3, -18, 14),
    (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0x59932434733c02a78184115d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3042 : MoveTable := (.leaf (⟨7, 2,
    (15, 0, 0), ((-3, 6, 22), (18, -13, 6), (14, 18, -3)), 0x93, 0x2205d,
    0x585f3248068352c3a05128dca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3043 : MoveTable := (.node moves5_part_3041 moves5_part_3042)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3044 : MoveTable := (.leaf (⟨1, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503, 0x82980094ee43e7120e465a44d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3045 : MoveTable := (.leaf (⟨9, 3, (15, 0,
    0), ((-3, 14, 18), (6, 18, -13), (-22, 3, -6)), 0x78, 0x20a99, 0x352b93d456202710cce9c604,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3046 : MoveTable := (.node moves5_part_3044 moves5_part_3045)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3047 : MoveTable := (.node moves5_part_3043 moves5_part_3046)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3048 : MoveTable := (.node moves5_part_3040 moves5_part_3047)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3051 : MoveTable := (.node moves5_part_3049 moves5_part_3050)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3053 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3054 : MoveTable := (.node moves5_part_3052 moves5_part_3053)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3055 : MoveTable := (.node moves5_part_3051 moves5_part_3054)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3056 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3058 : MoveTable := (.node moves5_part_3056 moves5_part_3057)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3059 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3061 : MoveTable := (.node moves5_part_3059 moves5_part_3060)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3062 : MoveTable := (.node moves5_part_3058 moves5_part_3061)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3063 : MoveTable := (.node moves5_part_3055 moves5_part_3062)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3064 : MoveTable := (.node moves5_part_3048 moves5_part_3063)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3065 : MoveTable := (.node moves5_part_3033 moves5_part_3064)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3066 : MoveTable := (.node moves5_part_3002 moves5_part_3065)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3067 : MoveTable := (.node moves5_part_2939 moves5_part_3066)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3068 : MoveTable := (.node moves5_part_2812 moves5_part_3067)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3069 : MoveTable := (.node moves5_part_2557 moves5_part_3068)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3070 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3072 : MoveTable := (.node moves5_part_3070 moves5_part_3071)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3075 : MoveTable := (.node moves5_part_3073 moves5_part_3074)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3076 : MoveTable := (.node moves5_part_3072 moves5_part_3075)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3079 : MoveTable := (.node moves5_part_3077 moves5_part_3078)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3081 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3082 : MoveTable := (.node moves5_part_3080 moves5_part_3081)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3083 : MoveTable := (.node moves5_part_3079 moves5_part_3082)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3084 : MoveTable := (.node moves5_part_3076 moves5_part_3083)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3087 : MoveTable := (.node moves5_part_3085 moves5_part_3086)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3090 : MoveTable := (.node moves5_part_3088 moves5_part_3089)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3091 : MoveTable := (.node moves5_part_3087 moves5_part_3090)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3094 : MoveTable := (.node moves5_part_3092 moves5_part_3093)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3096 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3097 : MoveTable := (.node moves5_part_3095 moves5_part_3096)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3098 : MoveTable := (.node moves5_part_3094 moves5_part_3097)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3099 : MoveTable := (.node moves5_part_3091 moves5_part_3098)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3100 : MoveTable := (.node moves5_part_3084 moves5_part_3099)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3103 : MoveTable := (.node moves5_part_3101 moves5_part_3102)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3106 : MoveTable := (.node moves5_part_3104 moves5_part_3105)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3107 : MoveTable := (.node moves5_part_3103 moves5_part_3106)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3110 : MoveTable := (.node moves5_part_3108 moves5_part_3109)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3112 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3113 : MoveTable := (.node moves5_part_3111 moves5_part_3112)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3114 : MoveTable := (.node moves5_part_3110 moves5_part_3113)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3115 : MoveTable := (.node moves5_part_3107 moves5_part_3114)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3118 : MoveTable := (.node moves5_part_3116 moves5_part_3117)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3121 : MoveTable := (.node moves5_part_3119 moves5_part_3120)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3122 : MoveTable := (.node moves5_part_3118 moves5_part_3121)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3123 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3125 : MoveTable := (.node moves5_part_3123 moves5_part_3124)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3127 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3128 : MoveTable := (.node moves5_part_3126 moves5_part_3127)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3129 : MoveTable := (.node moves5_part_3125 moves5_part_3128)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3130 : MoveTable := (.node moves5_part_3122 moves5_part_3129)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3131 : MoveTable := (.node moves5_part_3115 moves5_part_3130)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3132 : MoveTable := (.node moves5_part_3100 moves5_part_3131)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3135 : MoveTable := (.node moves5_part_3133 moves5_part_3134)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3138 : MoveTable := (.node moves5_part_3136 moves5_part_3137)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3139 : MoveTable := (.node moves5_part_3135 moves5_part_3138)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3142 : MoveTable := (.node moves5_part_3140 moves5_part_3141)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3145 : MoveTable := (.node moves5_part_3143 moves5_part_3144)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3146 : MoveTable := (.node moves5_part_3142 moves5_part_3145)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3147 : MoveTable := (.node moves5_part_3139 moves5_part_3146)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3150 : MoveTable := (.node moves5_part_3148 moves5_part_3149)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3153 : MoveTable := (.node moves5_part_3151 moves5_part_3152)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3154 : MoveTable := (.node moves5_part_3150 moves5_part_3153)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3157 : MoveTable := (.node moves5_part_3155 moves5_part_3156)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3158 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3160 : MoveTable := (.node moves5_part_3158 moves5_part_3159)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3161 : MoveTable := (.node moves5_part_3157 moves5_part_3160)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3162 : MoveTable := (.node moves5_part_3154 moves5_part_3161)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3163 : MoveTable := (.node moves5_part_3147 moves5_part_3162)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3166 : MoveTable := (.node moves5_part_3164 moves5_part_3165)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3168 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3169 : MoveTable := (.node moves5_part_3167 moves5_part_3168)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3170 : MoveTable := (.node moves5_part_3166 moves5_part_3169)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3171 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3173 : MoveTable := (.node moves5_part_3171 moves5_part_3172)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3176 : MoveTable := (.node moves5_part_3174 moves5_part_3175)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3177 : MoveTable := (.node moves5_part_3173 moves5_part_3176)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3178 : MoveTable := (.node moves5_part_3170 moves5_part_3177)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3179 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3181 : MoveTable := (.node moves5_part_3179 moves5_part_3180)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3183 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3184 : MoveTable := (.node moves5_part_3182 moves5_part_3183)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3185 : MoveTable := (.node moves5_part_3181 moves5_part_3184)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3186 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3188 : MoveTable := (.node moves5_part_3186 moves5_part_3187)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3191 : MoveTable := (.node moves5_part_3189 moves5_part_3190)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3192 : MoveTable := (.node moves5_part_3188 moves5_part_3191)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3193 : MoveTable := (.node moves5_part_3185 moves5_part_3192)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3194 : MoveTable := (.node moves5_part_3178 moves5_part_3193)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3195 : MoveTable := (.node moves5_part_3163 moves5_part_3194)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3196 : MoveTable := (.node moves5_part_3132 moves5_part_3195)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3198 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3199 : MoveTable := (.node moves5_part_3197 moves5_part_3198)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3202 : MoveTable := (.node moves5_part_3200 moves5_part_3201)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3203 : MoveTable := (.node moves5_part_3199 moves5_part_3202)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3205 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3206 : MoveTable := (.node moves5_part_3204 moves5_part_3205)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3207 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3209 : MoveTable := (.node moves5_part_3207 moves5_part_3208)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3210 : MoveTable := (.node moves5_part_3206 moves5_part_3209)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3211 : MoveTable := (.node moves5_part_3203 moves5_part_3210)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3214 : MoveTable := (.node moves5_part_3212 moves5_part_3213)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3217 : MoveTable := (.node moves5_part_3215 moves5_part_3216)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3218 : MoveTable := (.node moves5_part_3214 moves5_part_3217)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3220 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3221 : MoveTable := (.node moves5_part_3219 moves5_part_3220)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3222 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3224 : MoveTable := (.node moves5_part_3222 moves5_part_3223)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3225 : MoveTable := (.node moves5_part_3221 moves5_part_3224)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3226 : MoveTable := (.node moves5_part_3218 moves5_part_3225)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3227 : MoveTable := (.node moves5_part_3211 moves5_part_3226)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3230 : MoveTable := (.node moves5_part_3228 moves5_part_3229)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3233 : MoveTable := (.node moves5_part_3231 moves5_part_3232)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3234 : MoveTable := (.node moves5_part_3230 moves5_part_3233)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3237 : MoveTable := (.node moves5_part_3235 moves5_part_3236)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3240 : MoveTable := (.node moves5_part_3238 moves5_part_3239)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3241 : MoveTable := (.node moves5_part_3237 moves5_part_3240)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3242 : MoveTable := (.node moves5_part_3234 moves5_part_3241)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3243 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3245 : MoveTable := (.node moves5_part_3243 moves5_part_3244)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3248 : MoveTable := (.node moves5_part_3246 moves5_part_3247)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3249 : MoveTable := (.node moves5_part_3245 moves5_part_3248)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3252 : MoveTable := (.node moves5_part_3250 moves5_part_3251)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3255 : MoveTable := (.node moves5_part_3253 moves5_part_3254)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3256 : MoveTable := (.node moves5_part_3252 moves5_part_3255)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3257 : MoveTable := (.node moves5_part_3249 moves5_part_3256)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3258 : MoveTable := (.node moves5_part_3242 moves5_part_3257)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3259 : MoveTable := (.node moves5_part_3227 moves5_part_3258)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3261 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3262 : MoveTable := (.node moves5_part_3260 moves5_part_3261)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3265 : MoveTable := (.node moves5_part_3263 moves5_part_3264)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3266 : MoveTable := (.node moves5_part_3262 moves5_part_3265)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3268 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3269 : MoveTable := (.node moves5_part_3267 moves5_part_3268)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3272 : MoveTable := (.node moves5_part_3270 moves5_part_3271)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3273 : MoveTable := (.node moves5_part_3269 moves5_part_3272)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3274 : MoveTable := (.node moves5_part_3266 moves5_part_3273)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3276 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3277 : MoveTable := (.node moves5_part_3275 moves5_part_3276)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3280 : MoveTable := (.node moves5_part_3278 moves5_part_3279)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3281 : MoveTable := (.node moves5_part_3277 moves5_part_3280)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3284 : MoveTable := (.node moves5_part_3282 moves5_part_3283)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3287 : MoveTable := (.node moves5_part_3285 moves5_part_3286)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3288 : MoveTable := (.node moves5_part_3284 moves5_part_3287)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3289 : MoveTable := (.node moves5_part_3281 moves5_part_3288)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3290 : MoveTable := (.node moves5_part_3274 moves5_part_3289)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3292 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3293 : MoveTable := (.node moves5_part_3291 moves5_part_3292)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3294 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3296 : MoveTable := (.node moves5_part_3294 moves5_part_3295)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3297 : MoveTable := (.node moves5_part_3293 moves5_part_3296)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3299 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3300 : MoveTable := (.node moves5_part_3298 moves5_part_3299)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3303 : MoveTable := (.node moves5_part_3301 moves5_part_3302)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3304 : MoveTable := (.node moves5_part_3300 moves5_part_3303)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3305 : MoveTable := (.node moves5_part_3297 moves5_part_3304)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3307 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3308 : MoveTable := (.node moves5_part_3306 moves5_part_3307)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3309 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3311 : MoveTable := (.node moves5_part_3309 moves5_part_3310)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3312 : MoveTable := (.node moves5_part_3308 moves5_part_3311)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3314 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3315 : MoveTable := (.node moves5_part_3313 moves5_part_3314)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3318 : MoveTable := (.node moves5_part_3316 moves5_part_3317)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3319 : MoveTable := (.node moves5_part_3315 moves5_part_3318)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3320 : MoveTable := (.node moves5_part_3312 moves5_part_3319)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3321 : MoveTable := (.node moves5_part_3305 moves5_part_3320)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3322 : MoveTable := (.node moves5_part_3290 moves5_part_3321)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3323 : MoveTable := (.node moves5_part_3259 moves5_part_3322)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3324 : MoveTable := (.node moves5_part_3196 moves5_part_3323)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3326 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3327 : MoveTable := (.node moves5_part_3325 moves5_part_3326)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3330 : MoveTable := (.node moves5_part_3328 moves5_part_3329)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3331 : MoveTable := (.node moves5_part_3327 moves5_part_3330)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3334 : MoveTable := (.node moves5_part_3332 moves5_part_3333)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3337 : MoveTable := (.node moves5_part_3335 moves5_part_3336)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3338 : MoveTable := (.node moves5_part_3334 moves5_part_3337)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3339 : MoveTable := (.node moves5_part_3331 moves5_part_3338)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3342 : MoveTable := (.node moves5_part_3340 moves5_part_3341)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3345 : MoveTable := (.node moves5_part_3343 moves5_part_3344)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3346 : MoveTable := (.node moves5_part_3342 moves5_part_3345)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3348 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3349 : MoveTable := (.node moves5_part_3347 moves5_part_3348)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3352 : MoveTable := (.node moves5_part_3350 moves5_part_3351)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3353 : MoveTable := (.node moves5_part_3349 moves5_part_3352)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3354 : MoveTable := (.node moves5_part_3346 moves5_part_3353)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3355 : MoveTable := (.node moves5_part_3339 moves5_part_3354)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3358 : MoveTable := (.node moves5_part_3356 moves5_part_3357)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3361 : MoveTable := (.node moves5_part_3359 moves5_part_3360)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3362 : MoveTable := (.node moves5_part_3358 moves5_part_3361)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3364 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3365 : MoveTable := (.node moves5_part_3363 moves5_part_3364)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3366 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3368 : MoveTable := (.node moves5_part_3366 moves5_part_3367)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3369 : MoveTable := (.node moves5_part_3365 moves5_part_3368)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3370 : MoveTable := (.node moves5_part_3362 moves5_part_3369)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3373 : MoveTable := (.node moves5_part_3371 moves5_part_3372)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3376 : MoveTable := (.node moves5_part_3374 moves5_part_3375)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3377 : MoveTable := (.node moves5_part_3373 moves5_part_3376)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3379 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3380 : MoveTable := (.node moves5_part_3378 moves5_part_3379)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3381 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3383 : MoveTable := (.node moves5_part_3381 moves5_part_3382)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3384 : MoveTable := (.node moves5_part_3380 moves5_part_3383)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3385 : MoveTable := (.node moves5_part_3377 moves5_part_3384)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3386 : MoveTable := (.node moves5_part_3370 moves5_part_3385)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3387 : MoveTable := (.node moves5_part_3355 moves5_part_3386)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3388 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3390 : MoveTable := (.node moves5_part_3388 moves5_part_3389)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3393 : MoveTable := (.node moves5_part_3391 moves5_part_3392)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3394 : MoveTable := (.node moves5_part_3390 moves5_part_3393)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3397 : MoveTable := (.node moves5_part_3395 moves5_part_3396)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3400 : MoveTable := (.node moves5_part_3398 moves5_part_3399)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3401 : MoveTable := (.node moves5_part_3397 moves5_part_3400)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3402 : MoveTable := (.node moves5_part_3394 moves5_part_3401)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3403 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3405 : MoveTable := (.node moves5_part_3403 moves5_part_3404)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3408 : MoveTable := (.node moves5_part_3406 moves5_part_3407)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3409 : MoveTable := (.node moves5_part_3405 moves5_part_3408)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3410 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3412 : MoveTable := (.node moves5_part_3410 moves5_part_3411)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3415 : MoveTable := (.node moves5_part_3413 moves5_part_3414)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3416 : MoveTable := (.node moves5_part_3412 moves5_part_3415)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3417 : MoveTable := (.node moves5_part_3409 moves5_part_3416)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3418 : MoveTable := (.node moves5_part_3402 moves5_part_3417)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3419 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3421 : MoveTable := (.node moves5_part_3419 moves5_part_3420)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3424 : MoveTable := (.node moves5_part_3422 moves5_part_3423)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3425 : MoveTable := (.node moves5_part_3421 moves5_part_3424)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3426 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3428 : MoveTable := (.node moves5_part_3426 moves5_part_3427)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3430 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3431 : MoveTable := (.node moves5_part_3429 moves5_part_3430)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3432 : MoveTable := (.node moves5_part_3428 moves5_part_3431)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3433 : MoveTable := (.node moves5_part_3425 moves5_part_3432)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3434 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3436 : MoveTable := (.node moves5_part_3434 moves5_part_3435)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3439 : MoveTable := (.node moves5_part_3437 moves5_part_3438)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3440 : MoveTable := (.node moves5_part_3436 moves5_part_3439)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3441 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3443 : MoveTable := (.node moves5_part_3441 moves5_part_3442)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3445 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3446 : MoveTable := (.node moves5_part_3444 moves5_part_3445)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3447 : MoveTable := (.node moves5_part_3443 moves5_part_3446)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3448 : MoveTable := (.node moves5_part_3440 moves5_part_3447)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3449 : MoveTable := (.node moves5_part_3433 moves5_part_3448)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3450 : MoveTable := (.node moves5_part_3418 moves5_part_3449)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3451 : MoveTable := (.node moves5_part_3387 moves5_part_3450)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3454 : MoveTable := (.node moves5_part_3452 moves5_part_3453)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3457 : MoveTable := (.node moves5_part_3455 moves5_part_3456)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3458 : MoveTable := (.node moves5_part_3454 moves5_part_3457)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3460 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3461 : MoveTable := (.node moves5_part_3459 moves5_part_3460)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3464 : MoveTable := (.node moves5_part_3462 moves5_part_3463)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3465 : MoveTable := (.node moves5_part_3461 moves5_part_3464)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3466 : MoveTable := (.node moves5_part_3458 moves5_part_3465)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3469 : MoveTable := (.node moves5_part_3467 moves5_part_3468)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3472 : MoveTable := (.node moves5_part_3470 moves5_part_3471)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3473 : MoveTable := (.node moves5_part_3469 moves5_part_3472)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3476 : MoveTable := (.node moves5_part_3474 moves5_part_3475)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3477 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3479 : MoveTable := (.node moves5_part_3477 moves5_part_3478)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3480 : MoveTable := (.node moves5_part_3476 moves5_part_3479)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3481 : MoveTable := (.node moves5_part_3473 moves5_part_3480)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3482 : MoveTable := (.node moves5_part_3466 moves5_part_3481)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3485 : MoveTable := (.node moves5_part_3483 moves5_part_3484)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3487 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3488 : MoveTable := (.node moves5_part_3486 moves5_part_3487)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3489 : MoveTable := (.node moves5_part_3485 moves5_part_3488)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3490 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3492 : MoveTable := (.node moves5_part_3490 moves5_part_3491)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3495 : MoveTable := (.node moves5_part_3493 moves5_part_3494)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3496 : MoveTable := (.node moves5_part_3492 moves5_part_3495)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3497 : MoveTable := (.node moves5_part_3489 moves5_part_3496)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3500 : MoveTable := (.node moves5_part_3498 moves5_part_3499)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3502 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3503 : MoveTable := (.node moves5_part_3501 moves5_part_3502)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3504 : MoveTable := (.node moves5_part_3500 moves5_part_3503)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3505 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3507 : MoveTable := (.node moves5_part_3505 moves5_part_3506)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3510 : MoveTable := (.node moves5_part_3508 moves5_part_3509)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3511 : MoveTable := (.node moves5_part_3507 moves5_part_3510)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3512 : MoveTable := (.node moves5_part_3504 moves5_part_3511)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3513 : MoveTable := (.node moves5_part_3497 moves5_part_3512)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3514 : MoveTable := (.node moves5_part_3482 moves5_part_3513)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3516 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3517 : MoveTable := (.node moves5_part_3515 moves5_part_3516)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3520 : MoveTable := (.node moves5_part_3518 moves5_part_3519)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3521 : MoveTable := (.node moves5_part_3517 moves5_part_3520)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3523 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3524 : MoveTable := (.node moves5_part_3522 moves5_part_3523)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3525 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3527 : MoveTable := (.node moves5_part_3525 moves5_part_3526)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3528 : MoveTable := (.node moves5_part_3524 moves5_part_3527)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3529 : MoveTable := (.node moves5_part_3521 moves5_part_3528)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3532 : MoveTable := (.node moves5_part_3530 moves5_part_3531)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3535 : MoveTable := (.node moves5_part_3533 moves5_part_3534)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3536 : MoveTable := (.node moves5_part_3532 moves5_part_3535)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3538 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3539 : MoveTable := (.node moves5_part_3537 moves5_part_3538)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3540 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3542 : MoveTable := (.node moves5_part_3540 moves5_part_3541)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3543 : MoveTable := (.node moves5_part_3539 moves5_part_3542)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3544 : MoveTable := (.node moves5_part_3536 moves5_part_3543)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3545 : MoveTable := (.node moves5_part_3529 moves5_part_3544)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3547 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3548 : MoveTable := (.node moves5_part_3546 moves5_part_3547)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3551 : MoveTable := (.node moves5_part_3549 moves5_part_3550)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3552 : MoveTable := (.node moves5_part_3548 moves5_part_3551)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3555 : MoveTable := (.node moves5_part_3553 moves5_part_3554)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3558 : MoveTable := (.node moves5_part_3556 moves5_part_3557)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3559 : MoveTable := (.node moves5_part_3555 moves5_part_3558)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3560 : MoveTable := (.node moves5_part_3552 moves5_part_3559)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3561 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3562 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3563 : MoveTable := (.node moves5_part_3561 moves5_part_3562)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3566 : MoveTable := (.node moves5_part_3564 moves5_part_3565)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3567 : MoveTable := (.node moves5_part_3563 moves5_part_3566)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3570 : MoveTable := (.node moves5_part_3568 moves5_part_3569)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3573 : MoveTable := (.node moves5_part_3571 moves5_part_3572)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3574 : MoveTable := (.node moves5_part_3570 moves5_part_3573)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3575 : MoveTable := (.node moves5_part_3567 moves5_part_3574)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3576 : MoveTable := (.node moves5_part_3560 moves5_part_3575)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3577 : MoveTable := (.node moves5_part_3545 moves5_part_3576)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3578 : MoveTable := (.node moves5_part_3514 moves5_part_3577)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3579 : MoveTable := (.node moves5_part_3451 moves5_part_3578)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3580 : MoveTable := (.node moves5_part_3324 moves5_part_3579)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3583 : MoveTable := (.node moves5_part_3581 moves5_part_3582)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3586 : MoveTable := (.node moves5_part_3584 moves5_part_3585)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3587 : MoveTable := (.node moves5_part_3583 moves5_part_3586)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3590 : MoveTable := (.node moves5_part_3588 moves5_part_3589)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3593 : MoveTable := (.node moves5_part_3591 moves5_part_3592)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3594 : MoveTable := (.node moves5_part_3590 moves5_part_3593)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3595 : MoveTable := (.node moves5_part_3587 moves5_part_3594)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3598 : MoveTable := (.node moves5_part_3596 moves5_part_3597)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3600 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3601 : MoveTable := (.node moves5_part_3599 moves5_part_3600)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3602 : MoveTable := (.node moves5_part_3598 moves5_part_3601)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3603 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3605 : MoveTable := (.node moves5_part_3603 moves5_part_3604)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3608 : MoveTable := (.node moves5_part_3606 moves5_part_3607)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3609 : MoveTable := (.node moves5_part_3605 moves5_part_3608)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3610 : MoveTable := (.node moves5_part_3602 moves5_part_3609)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3611 : MoveTable := (.node moves5_part_3595 moves5_part_3610)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3614 : MoveTable := (.node moves5_part_3612 moves5_part_3613)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3617 : MoveTable := (.node moves5_part_3615 moves5_part_3616)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3618 : MoveTable := (.node moves5_part_3614 moves5_part_3617)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3621 : MoveTable := (.node moves5_part_3619 moves5_part_3620)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3624 : MoveTable := (.node moves5_part_3622 moves5_part_3623)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3625 : MoveTable := (.node moves5_part_3621 moves5_part_3624)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3626 : MoveTable := (.node moves5_part_3618 moves5_part_3625)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3629 : MoveTable := (.node moves5_part_3627 moves5_part_3628)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3631 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3632 : MoveTable := (.node moves5_part_3630 moves5_part_3631)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3633 : MoveTable := (.node moves5_part_3629 moves5_part_3632)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3634 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3636 : MoveTable := (.node moves5_part_3634 moves5_part_3635)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3639 : MoveTable := (.node moves5_part_3637 moves5_part_3638)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3640 : MoveTable := (.node moves5_part_3636 moves5_part_3639)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3641 : MoveTable := (.node moves5_part_3633 moves5_part_3640)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3642 : MoveTable := (.node moves5_part_3626 moves5_part_3641)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3643 : MoveTable := (.node moves5_part_3611 moves5_part_3642)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3646 : MoveTable := (.node moves5_part_3644 moves5_part_3645)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3649 : MoveTable := (.node moves5_part_3647 moves5_part_3648)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3650 : MoveTable := (.node moves5_part_3646 moves5_part_3649)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3652 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3653 : MoveTable := (.node moves5_part_3651 moves5_part_3652)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3654 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3656 : MoveTable := (.node moves5_part_3654 moves5_part_3655)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3657 : MoveTable := (.node moves5_part_3653 moves5_part_3656)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3658 : MoveTable := (.node moves5_part_3650 moves5_part_3657)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3661 : MoveTable := (.node moves5_part_3659 moves5_part_3660)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3664 : MoveTable := (.node moves5_part_3662 moves5_part_3663)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3665 : MoveTable := (.node moves5_part_3661 moves5_part_3664)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3667 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3668 : MoveTable := (.node moves5_part_3666 moves5_part_3667)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3669 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3671 : MoveTable := (.node moves5_part_3669 moves5_part_3670)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3672 : MoveTable := (.node moves5_part_3668 moves5_part_3671)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3673 : MoveTable := (.node moves5_part_3665 moves5_part_3672)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3674 : MoveTable := (.node moves5_part_3658 moves5_part_3673)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3677 : MoveTable := (.node moves5_part_3675 moves5_part_3676)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3680 : MoveTable := (.node moves5_part_3678 moves5_part_3679)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3681 : MoveTable := (.node moves5_part_3677 moves5_part_3680)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3684 : MoveTable := (.node moves5_part_3682 moves5_part_3683)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3686 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3687 : MoveTable := (.node moves5_part_3685 moves5_part_3686)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3688 : MoveTable := (.node moves5_part_3684 moves5_part_3687)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3689 : MoveTable := (.node moves5_part_3681 moves5_part_3688)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3690 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3692 : MoveTable := (.node moves5_part_3690 moves5_part_3691)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3695 : MoveTable := (.node moves5_part_3693 moves5_part_3694)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3696 : MoveTable := (.node moves5_part_3692 moves5_part_3695)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3699 : MoveTable := (.node moves5_part_3697 moves5_part_3698)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3701 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3702 : MoveTable := (.node moves5_part_3700 moves5_part_3701)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3703 : MoveTable := (.node moves5_part_3699 moves5_part_3702)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3704 : MoveTable := (.node moves5_part_3696 moves5_part_3703)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3705 : MoveTable := (.node moves5_part_3689 moves5_part_3704)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3706 : MoveTable := (.node moves5_part_3674 moves5_part_3705)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3707 : MoveTable := (.node moves5_part_3643 moves5_part_3706)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3709 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3710 : MoveTable := (.node moves5_part_3708 moves5_part_3709)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3711 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3713 : MoveTable := (.node moves5_part_3711 moves5_part_3712)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3714 : MoveTable := (.node moves5_part_3710 moves5_part_3713)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3717 : MoveTable := (.node moves5_part_3715 moves5_part_3716)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3720 : MoveTable := (.node moves5_part_3718 moves5_part_3719)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3721 : MoveTable := (.node moves5_part_3717 moves5_part_3720)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3722 : MoveTable := (.node moves5_part_3714 moves5_part_3721)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3724 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3725 : MoveTable := (.node moves5_part_3723 moves5_part_3724)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3726 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3728 : MoveTable := (.node moves5_part_3726 moves5_part_3727)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3729 : MoveTable := (.node moves5_part_3725 moves5_part_3728)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3732 : MoveTable := (.node moves5_part_3730 moves5_part_3731)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3735 : MoveTable := (.node moves5_part_3733 moves5_part_3734)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3736 : MoveTable := (.node moves5_part_3732 moves5_part_3735)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3737 : MoveTable := (.node moves5_part_3729 moves5_part_3736)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3738 : MoveTable := (.node moves5_part_3722 moves5_part_3737)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3741 : MoveTable := (.node moves5_part_3739 moves5_part_3740)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3742 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3744 : MoveTable := (.node moves5_part_3742 moves5_part_3743)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3745 : MoveTable := (.node moves5_part_3741 moves5_part_3744)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3746 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3748 : MoveTable := (.node moves5_part_3746 moves5_part_3747)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3751 : MoveTable := (.node moves5_part_3749 moves5_part_3750)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3752 : MoveTable := (.node moves5_part_3748 moves5_part_3751)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3753 : MoveTable := (.node moves5_part_3745 moves5_part_3752)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3756 : MoveTable := (.node moves5_part_3754 moves5_part_3755)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3759 : MoveTable := (.node moves5_part_3757 moves5_part_3758)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3760 : MoveTable := (.node moves5_part_3756 moves5_part_3759)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3761 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3763 : MoveTable := (.node moves5_part_3761 moves5_part_3762)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3766 : MoveTable := (.node moves5_part_3764 moves5_part_3765)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3767 : MoveTable := (.node moves5_part_3763 moves5_part_3766)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3768 : MoveTable := (.node moves5_part_3760 moves5_part_3767)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3769 : MoveTable := (.node moves5_part_3753 moves5_part_3768)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3770 : MoveTable := (.node moves5_part_3738 moves5_part_3769)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3773 : MoveTable := (.node moves5_part_3771 moves5_part_3772)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3776 : MoveTable := (.node moves5_part_3774 moves5_part_3775)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3777 : MoveTable := (.node moves5_part_3773 moves5_part_3776)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3779 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3780 : MoveTable := (.node moves5_part_3778 moves5_part_3779)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3783 : MoveTable := (.node moves5_part_3781 moves5_part_3782)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3784 : MoveTable := (.node moves5_part_3780 moves5_part_3783)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3785 : MoveTable := (.node moves5_part_3777 moves5_part_3784)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3788 : MoveTable := (.node moves5_part_3786 moves5_part_3787)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3791 : MoveTable := (.node moves5_part_3789 moves5_part_3790)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3792 : MoveTable := (.node moves5_part_3788 moves5_part_3791)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3794 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3795 : MoveTable := (.node moves5_part_3793 moves5_part_3794)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3798 : MoveTable := (.node moves5_part_3796 moves5_part_3797)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3799 : MoveTable := (.node moves5_part_3795 moves5_part_3798)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3800 : MoveTable := (.node moves5_part_3792 moves5_part_3799)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3801 : MoveTable := (.node moves5_part_3785 moves5_part_3800)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3804 : MoveTable := (.node moves5_part_3802 moves5_part_3803)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3807 : MoveTable := (.node moves5_part_3805 moves5_part_3806)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3808 : MoveTable := (.node moves5_part_3804 moves5_part_3807)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3810 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3811 : MoveTable := (.node moves5_part_3809 moves5_part_3810)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3812 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3814 : MoveTable := (.node moves5_part_3812 moves5_part_3813)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3815 : MoveTable := (.node moves5_part_3811 moves5_part_3814)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3816 : MoveTable := (.node moves5_part_3808 moves5_part_3815)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3817 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3819 : MoveTable := (.node moves5_part_3817 moves5_part_3818)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3822 : MoveTable := (.node moves5_part_3820 moves5_part_3821)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3823 : MoveTable := (.node moves5_part_3819 moves5_part_3822)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3825 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3826 : MoveTable := (.node moves5_part_3824 moves5_part_3825)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3827 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3829 : MoveTable := (.node moves5_part_3827 moves5_part_3828)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3830 : MoveTable := (.node moves5_part_3826 moves5_part_3829)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3831 : MoveTable := (.node moves5_part_3823 moves5_part_3830)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3832 : MoveTable := (.node moves5_part_3816 moves5_part_3831)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3833 : MoveTable := (.node moves5_part_3801 moves5_part_3832)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3834 : MoveTable := (.node moves5_part_3770 moves5_part_3833)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3835 : MoveTable := (.node moves5_part_3707 moves5_part_3834)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3837 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3838 : MoveTable := (.node moves5_part_3836 moves5_part_3837)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3841 : MoveTable := (.node moves5_part_3839 moves5_part_3840)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3842 : MoveTable := (.node moves5_part_3838 moves5_part_3841)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3845 : MoveTable := (.node moves5_part_3843 moves5_part_3844)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3848 : MoveTable := (.node moves5_part_3846 moves5_part_3847)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3849 : MoveTable := (.node moves5_part_3845 moves5_part_3848)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3850 : MoveTable := (.node moves5_part_3842 moves5_part_3849)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3852 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3853 : MoveTable := (.node moves5_part_3851 moves5_part_3852)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3856 : MoveTable := (.node moves5_part_3854 moves5_part_3855)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3857 : MoveTable := (.node moves5_part_3853 moves5_part_3856)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3860 : MoveTable := (.node moves5_part_3858 moves5_part_3859)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3863 : MoveTable := (.node moves5_part_3861 moves5_part_3862)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3864 : MoveTable := (.node moves5_part_3860 moves5_part_3863)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3865 : MoveTable := (.node moves5_part_3857 moves5_part_3864)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3866 : MoveTable := (.node moves5_part_3850 moves5_part_3865)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3868 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3869 : MoveTable := (.node moves5_part_3867 moves5_part_3868)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3870 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3872 : MoveTable := (.node moves5_part_3870 moves5_part_3871)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3873 : MoveTable := (.node moves5_part_3869 moves5_part_3872)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3876 : MoveTable := (.node moves5_part_3874 moves5_part_3875)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3879 : MoveTable := (.node moves5_part_3877 moves5_part_3878)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3880 : MoveTable := (.node moves5_part_3876 moves5_part_3879)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3881 : MoveTable := (.node moves5_part_3873 moves5_part_3880)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3883 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3884 : MoveTable := (.node moves5_part_3882 moves5_part_3883)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3885 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3887 : MoveTable := (.node moves5_part_3885 moves5_part_3886)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3888 : MoveTable := (.node moves5_part_3884 moves5_part_3887)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3889 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3891 : MoveTable := (.node moves5_part_3889 moves5_part_3890)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3894 : MoveTable := (.node moves5_part_3892 moves5_part_3893)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3895 : MoveTable := (.node moves5_part_3891 moves5_part_3894)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3896 : MoveTable := (.node moves5_part_3888 moves5_part_3895)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3897 : MoveTable := (.node moves5_part_3881 moves5_part_3896)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3898 : MoveTable := (.node moves5_part_3866 moves5_part_3897)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3901 : MoveTable := (.node moves5_part_3899 moves5_part_3900)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3904 : MoveTable := (.node moves5_part_3902 moves5_part_3903)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3905 : MoveTable := (.node moves5_part_3901 moves5_part_3904)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3908 : MoveTable := (.node moves5_part_3906 moves5_part_3907)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3911 : MoveTable := (.node moves5_part_3909 moves5_part_3910)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3912 : MoveTable := (.node moves5_part_3908 moves5_part_3911)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3913 : MoveTable := (.node moves5_part_3905 moves5_part_3912)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3916 : MoveTable := (.node moves5_part_3914 moves5_part_3915)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3919 : MoveTable := (.node moves5_part_3917 moves5_part_3918)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3920 : MoveTable := (.node moves5_part_3916 moves5_part_3919)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3921 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3923 : MoveTable := (.node moves5_part_3921 moves5_part_3922)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3924 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3926 : MoveTable := (.node moves5_part_3924 moves5_part_3925)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3927 : MoveTable := (.node moves5_part_3923 moves5_part_3926)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3928 : MoveTable := (.node moves5_part_3920 moves5_part_3927)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3929 : MoveTable := (.node moves5_part_3913 moves5_part_3928)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3932 : MoveTable := (.node moves5_part_3930 moves5_part_3931)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3934 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3935 : MoveTable := (.node moves5_part_3933 moves5_part_3934)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3936 : MoveTable := (.node moves5_part_3932 moves5_part_3935)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3937 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3939 : MoveTable := (.node moves5_part_3937 moves5_part_3938)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3942 : MoveTable := (.node moves5_part_3940 moves5_part_3941)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3943 : MoveTable := (.node moves5_part_3939 moves5_part_3942)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3944 : MoveTable := (.node moves5_part_3936 moves5_part_3943)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3945 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3947 : MoveTable := (.node moves5_part_3945 moves5_part_3946)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3949 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3950 : MoveTable := (.node moves5_part_3948 moves5_part_3949)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3951 : MoveTable := (.node moves5_part_3947 moves5_part_3950)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3952 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3954 : MoveTable := (.node moves5_part_3952 moves5_part_3953)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3957 : MoveTable := (.node moves5_part_3955 moves5_part_3956)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3958 : MoveTable := (.node moves5_part_3954 moves5_part_3957)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3959 : MoveTable := (.node moves5_part_3951 moves5_part_3958)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3960 : MoveTable := (.node moves5_part_3944 moves5_part_3959)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3961 : MoveTable := (.node moves5_part_3929 moves5_part_3960)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3962 : MoveTable := (.node moves5_part_3898 moves5_part_3961)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3964 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3965 : MoveTable := (.node moves5_part_3963 moves5_part_3964)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3968 : MoveTable := (.node moves5_part_3966 moves5_part_3967)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3969 : MoveTable := (.node moves5_part_3965 moves5_part_3968)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3971 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3972 : MoveTable := (.node moves5_part_3970 moves5_part_3971)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3973 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3975 : MoveTable := (.node moves5_part_3973 moves5_part_3974)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3976 : MoveTable := (.node moves5_part_3972 moves5_part_3975)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3977 : MoveTable := (.node moves5_part_3969 moves5_part_3976)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3980 : MoveTable := (.node moves5_part_3978 moves5_part_3979)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3983 : MoveTable := (.node moves5_part_3981 moves5_part_3982)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3984 : MoveTable := (.node moves5_part_3980 moves5_part_3983)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3986 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3987 : MoveTable := (.node moves5_part_3985 moves5_part_3986)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3988 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3990 : MoveTable := (.node moves5_part_3988 moves5_part_3989)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3991 : MoveTable := (.node moves5_part_3987 moves5_part_3990)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3992 : MoveTable := (.node moves5_part_3984 moves5_part_3991)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3993 : MoveTable := (.node moves5_part_3977 moves5_part_3992)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3996 : MoveTable := (.node moves5_part_3994 moves5_part_3995)
/-- Generated certificate helper. -/
noncomputable def moves5_part_3997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_3999 : MoveTable := (.node moves5_part_3997 moves5_part_3998)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4000 : MoveTable := (.node moves5_part_3996 moves5_part_3999)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4003 : MoveTable := (.node moves5_part_4001 moves5_part_4002)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4006 : MoveTable := (.node moves5_part_4004 moves5_part_4005)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4007 : MoveTable := (.node moves5_part_4003 moves5_part_4006)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4008 : MoveTable := (.node moves5_part_4000 moves5_part_4007)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4011 : MoveTable := (.node moves5_part_4009 moves5_part_4010)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4014 : MoveTable := (.node moves5_part_4012 moves5_part_4013)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4015 : MoveTable := (.node moves5_part_4011 moves5_part_4014)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4018 : MoveTable := (.node moves5_part_4016 moves5_part_4017)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4021 : MoveTable := (.node moves5_part_4019 moves5_part_4020)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4022 : MoveTable := (.node moves5_part_4018 moves5_part_4021)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4023 : MoveTable := (.node moves5_part_4015 moves5_part_4022)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4024 : MoveTable := (.node moves5_part_4008 moves5_part_4023)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4025 : MoveTable := (.node moves5_part_3993 moves5_part_4024)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4027 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4028 : MoveTable := (.node moves5_part_4026 moves5_part_4027)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4031 : MoveTable := (.node moves5_part_4029 moves5_part_4030)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4032 : MoveTable := (.node moves5_part_4028 moves5_part_4031)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4035 : MoveTable := (.node moves5_part_4033 moves5_part_4034)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4038 : MoveTable := (.node moves5_part_4036 moves5_part_4037)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4039 : MoveTable := (.node moves5_part_4035 moves5_part_4038)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4040 : MoveTable := (.node moves5_part_4032 moves5_part_4039)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4042 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4043 : MoveTable := (.node moves5_part_4041 moves5_part_4042)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4046 : MoveTable := (.node moves5_part_4044 moves5_part_4045)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4047 : MoveTable := (.node moves5_part_4043 moves5_part_4046)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4050 : MoveTable := (.node moves5_part_4048 moves5_part_4049)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4053 : MoveTable := (.node moves5_part_4051 moves5_part_4052)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4054 : MoveTable := (.node moves5_part_4050 moves5_part_4053)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4055 : MoveTable := (.node moves5_part_4047 moves5_part_4054)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4056 : MoveTable := (.node moves5_part_4040 moves5_part_4055)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4059 : MoveTable := (.node moves5_part_4057 moves5_part_4058)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4060 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4062 : MoveTable := (.node moves5_part_4060 moves5_part_4061)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4063 : MoveTable := (.node moves5_part_4059 moves5_part_4062)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4066 : MoveTable := (.node moves5_part_4064 moves5_part_4065)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4067 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4069 : MoveTable := (.node moves5_part_4067 moves5_part_4068)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4070 : MoveTable := (.node moves5_part_4066 moves5_part_4069)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4071 : MoveTable := (.node moves5_part_4063 moves5_part_4070)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4074 : MoveTable := (.node moves5_part_4072 moves5_part_4073)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4075 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4077 : MoveTable := (.node moves5_part_4075 moves5_part_4076)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4078 : MoveTable := (.node moves5_part_4074 moves5_part_4077)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4081 : MoveTable := (.node moves5_part_4079 moves5_part_4080)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves5_part_4084 : MoveTable := (.node moves5_part_4082 moves5_part_4083)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4085 : MoveTable := (.node moves5_part_4081 moves5_part_4084)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4086 : MoveTable := (.node moves5_part_4078 moves5_part_4085)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4087 : MoveTable := (.node moves5_part_4071 moves5_part_4086)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4088 : MoveTable := (.node moves5_part_4056 moves5_part_4087)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4089 : MoveTable := (.node moves5_part_4025 moves5_part_4088)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4090 : MoveTable := (.node moves5_part_3962 moves5_part_4089)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4091 : MoveTable := (.node moves5_part_3835 moves5_part_4090)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4092 : MoveTable := (.node moves5_part_3580 moves5_part_4091)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4093 : MoveTable := (.node moves5_part_3069 moves5_part_4092)
/-- Generated certificate helper. -/
noncomputable def moves5_part_4094 : MoveTable := (.node moves5_part_2046 moves5_part_4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves5_part_4094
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
