/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568Field17
public import LeanPool.SunFourSquareCubic.A273568Field19

/-! # Quad Moves1 -/

@[expose] public section

namespace Sun273568.Quad.Prune1
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Field



/-- The moves data for the quad moves1 construction. -/
noncomputable def moves1Part0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1,
    -2)), 0, 0x270d, 0x1a8586237a550114c061dc4, 0x5b08231d129a54d73c31040a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0002 : MoveTable := (.node moves1Part0000 moves1Part0001)
/-- Generated certificate helper. -/
noncomputable def moves1Part0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x1118b920e66a93319600885ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2,
    -2), (2, 1, -2), (2, -2, 1)), 0, 0x1b1a, 0x1897416a8890338404315af,
    0x2a87349dc65b22808092141ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0005 : MoveTable := (.node moves1Part0003 moves1Part0004)
/-- Generated certificate helper. -/
noncomputable def moves1Part0006 : MoveTable := (.node moves1Part0002 moves1Part0005)
/-- Generated certificate helper. -/
noncomputable def moves1Part0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0009 : MoveTable := (.node moves1Part0007 moves1Part0008)
/-- Generated certificate helper. -/
noncomputable def moves1Part0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0012 : MoveTable := (.node moves1Part0010 moves1Part0011)
/-- Generated certificate helper. -/
noncomputable def moves1Part0013 : MoveTable := (.node moves1Part0009 moves1Part0012)
/-- Generated certificate helper. -/
noncomputable def moves1Part0014 : MoveTable := (.node moves1Part0006 moves1Part0013)
/-- Generated certificate helper. -/
noncomputable def moves1Part0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0016 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0017 : MoveTable := (.node moves1Part0015 moves1Part0016)
/-- Generated certificate helper. -/
noncomputable def moves1Part0018 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0020 : MoveTable := (.node moves1Part0018 moves1Part0019)
/-- Generated certificate helper. -/
noncomputable def moves1Part0021 : MoveTable := (.node moves1Part0017 moves1Part0020)
/-- Generated certificate helper. -/
noncomputable def moves1Part0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0024 : MoveTable := (.node moves1Part0022 moves1Part0023)
/-- Generated certificate helper. -/
noncomputable def moves1Part0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0027 : MoveTable := (.node moves1Part0025 moves1Part0026)
/-- Generated certificate helper. -/
noncomputable def moves1Part0028 : MoveTable := (.node moves1Part0024 moves1Part0027)
/-- Generated certificate helper. -/
noncomputable def moves1Part0029 : MoveTable := (.node moves1Part0021 moves1Part0028)
/-- Generated certificate helper. -/
noncomputable def moves1Part0030 : MoveTable := (.node moves1Part0014 moves1Part0029)
/-- Generated certificate helper. -/
noncomputable def moves1Part0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0033 : MoveTable := (.node moves1Part0031 moves1Part0032)
/-- Generated certificate helper. -/
noncomputable def moves1Part0034 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0036 : MoveTable := (.node moves1Part0034 moves1Part0035)
/-- Generated certificate helper. -/
noncomputable def moves1Part0037 : MoveTable := (.node moves1Part0033 moves1Part0036)
/-- Generated certificate helper. -/
noncomputable def moves1Part0038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0040 : MoveTable := (.node moves1Part0038 moves1Part0039)
/-- Generated certificate helper. -/
noncomputable def moves1Part0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0043 : MoveTable := (.node moves1Part0041 moves1Part0042)
/-- Generated certificate helper. -/
noncomputable def moves1Part0044 : MoveTable := (.node moves1Part0040 moves1Part0043)
/-- Generated certificate helper. -/
noncomputable def moves1Part0045 : MoveTable := (.node moves1Part0037 moves1Part0044)
/-- Generated certificate helper. -/
noncomputable def moves1Part0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0048 : MoveTable := (.node moves1Part0046 moves1Part0047)
/-- Generated certificate helper. -/
noncomputable def moves1Part0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0051 : MoveTable := (.node moves1Part0049 moves1Part0050)
/-- Generated certificate helper. -/
noncomputable def moves1Part0052 : MoveTable := (.node moves1Part0048 moves1Part0051)
/-- Generated certificate helper. -/
noncomputable def moves1Part0053 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0055 : MoveTable := (.node moves1Part0053 moves1Part0054)
/-- Generated certificate helper. -/
noncomputable def moves1Part0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0058 : MoveTable := (.node moves1Part0056 moves1Part0057)
/-- Generated certificate helper. -/
noncomputable def moves1Part0059 : MoveTable := (.node moves1Part0055 moves1Part0058)
/-- Generated certificate helper. -/
noncomputable def moves1Part0060 : MoveTable := (.node moves1Part0052 moves1Part0059)
/-- Generated certificate helper. -/
noncomputable def moves1Part0061 : MoveTable := (.node moves1Part0045 moves1Part0060)
/-- Generated certificate helper. -/
noncomputable def moves1Part0062 : MoveTable := (.node moves1Part0030 moves1Part0061)
/-- Generated certificate helper. -/
noncomputable def moves1Part0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981, 0x40c24114ea6c8c08b9697cd90⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0064 : MoveTable := (.leaf (⟨4, 1,
    (3, 0, 0), ((-3, 0, -4), (0, 5, 0), (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b,
    0x1152022c66706274324f6cd50⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0065 : MoveTable := (.node moves1Part0063 moves1Part0064)
/-- Generated certificate helper. -/
noncomputable def moves1Part0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4,
    0, 3)), 0x39, 0, 0xc43b1e048caa83a285882d, 0x24a230d643c42e82a6d7c988⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0067 : MoveTable := (.leaf (⟨7, 2, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (4, 3, 0)), 0xd2, 0, 0xe5438865b4608452f0b142,
    0x2046851ca201a4d8326f4add1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0068 : MoveTable := (.node moves1Part0066 moves1Part0067)
/-- Generated certificate helper. -/
noncomputable def moves1Part0069 : MoveTable := (.node moves1Part0065 moves1Part0068)
/-- Generated certificate helper. -/
noncomputable def moves1Part0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0, 0), (0, -4,
    3), (0, 3, 4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x38c804292b639af9985191430⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0071 : MoveTable := (.leaf (⟨1,
    5, (0, 1, 0), ((-5, 0, 0), (0, -4, -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x52d09088a694e113b1a3239e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0072 : MoveTable := (.node moves1Part0070 moves1Part0071)
/-- Generated certificate helper. -/
noncomputable def moves1Part0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0075 : MoveTable := (.node moves1Part0073 moves1Part0074)
/-- Generated certificate helper. -/
noncomputable def moves1Part0076 : MoveTable := (.node moves1Part0072 moves1Part0075)
/-- Generated certificate helper. -/
noncomputable def moves1Part0077 : MoveTable := (.node moves1Part0069 moves1Part0076)
/-- Generated certificate helper. -/
noncomputable def moves1Part0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0080 : MoveTable := (.node moves1Part0078 moves1Part0079)
/-- Generated certificate helper. -/
noncomputable def moves1Part0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0082 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0083 : MoveTable := (.node moves1Part0081 moves1Part0082)
/-- Generated certificate helper. -/
noncomputable def moves1Part0084 : MoveTable := (.node moves1Part0080 moves1Part0083)
/-- Generated certificate helper. -/
noncomputable def moves1Part0085 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0087 : MoveTable := (.node moves1Part0085 moves1Part0086)
/-- Generated certificate helper. -/
noncomputable def moves1Part0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0090 : MoveTable := (.node moves1Part0088 moves1Part0089)
/-- Generated certificate helper. -/
noncomputable def moves1Part0091 : MoveTable := (.node moves1Part0087 moves1Part0090)
/-- Generated certificate helper. -/
noncomputable def moves1Part0092 : MoveTable := (.node moves1Part0084 moves1Part0091)
/-- Generated certificate helper. -/
noncomputable def moves1Part0093 : MoveTable := (.node moves1Part0077 moves1Part0092)
/-- Generated certificate helper. -/
noncomputable def moves1Part0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0096 : MoveTable := (.node moves1Part0094 moves1Part0095)
/-- Generated certificate helper. -/
noncomputable def moves1Part0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0098 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0099 : MoveTable := (.node moves1Part0097 moves1Part0098)
/-- Generated certificate helper. -/
noncomputable def moves1Part0100 : MoveTable := (.node moves1Part0096 moves1Part0099)
/-- Generated certificate helper. -/
noncomputable def moves1Part0101 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0103 : MoveTable := (.node moves1Part0101 moves1Part0102)
/-- Generated certificate helper. -/
noncomputable def moves1Part0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0106 : MoveTable := (.node moves1Part0104 moves1Part0105)
/-- Generated certificate helper. -/
noncomputable def moves1Part0107 : MoveTable := (.node moves1Part0103 moves1Part0106)
/-- Generated certificate helper. -/
noncomputable def moves1Part0108 : MoveTable := (.node moves1Part0100 moves1Part0107)
/-- Generated certificate helper. -/
noncomputable def moves1Part0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0111 : MoveTable := (.node moves1Part0109 moves1Part0110)
/-- Generated certificate helper. -/
noncomputable def moves1Part0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0113 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0114 : MoveTable := (.node moves1Part0112 moves1Part0113)
/-- Generated certificate helper. -/
noncomputable def moves1Part0115 : MoveTable := (.node moves1Part0111 moves1Part0114)
/-- Generated certificate helper. -/
noncomputable def moves1Part0116 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0118 : MoveTable := (.node moves1Part0116 moves1Part0117)
/-- Generated certificate helper. -/
noncomputable def moves1Part0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0121 : MoveTable := (.node moves1Part0119 moves1Part0120)
/-- Generated certificate helper. -/
noncomputable def moves1Part0122 : MoveTable := (.node moves1Part0118 moves1Part0121)
/-- Generated certificate helper. -/
noncomputable def moves1Part0123 : MoveTable := (.node moves1Part0115 moves1Part0122)
/-- Generated certificate helper. -/
noncomputable def moves1Part0124 : MoveTable := (.node moves1Part0108 moves1Part0123)
/-- Generated certificate helper. -/
noncomputable def moves1Part0125 : MoveTable := (.node moves1Part0093 moves1Part0124)
/-- Generated certificate helper. -/
noncomputable def moves1Part0126 : MoveTable := (.node moves1Part0062 moves1Part0125)
/-- Generated certificate helper. -/
noncomputable def moves1Part0127 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((15, 8,
    0), (0, 0, 17), (8, -15, 0)), 0x78, 0x3362, 0, 0x82e26025cc7cc8209c656c948⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0128 : MoveTable := (.leaf (⟨9, 2,
    (8, 0, 0), ((15, 0, 8), (0, 17, 0), (-8, 0, 15)), 0x39, 0x1888d, 0,
    0x4067253ced815831440b3248e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0129 : MoveTable := (.node moves1Part0127 moves1Part0128)
/-- Generated certificate helper. -/
noncomputable def moves1Part0130 : MoveTable := (.leaf (⟨9, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8,
    0, 15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0131 : MoveTable := (.leaf (⟨11, 1, (9, 0, 0), ((-15, 8,
    0), (0, 0, 17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x34570639201126f42a4d28ce1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0132 : MoveTable := (.node moves1Part0130 moves1Part0131)
/-- Generated certificate helper. -/
noncomputable def moves1Part0133 : MoveTable := (.node moves1Part0129 moves1Part0132)
/-- Generated certificate helper. -/
noncomputable def moves1Part0134 : MoveTable := (.leaf (⟨7, 4, (16, 0, 0), ((-1, -12, -12), (-12,
    9, -8), (-12, -8, 9)), 0x27, 0x1ab01, 0,
    0x611c60c473414eb4c152681e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0135 : MoveTable := (.leaf (⟨8, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (12,
    8, 9)), 0x72, 0x8ae2, 0, 0x8488608daf12d009aa293b8ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0136 : MoveTable := (.node moves1Part0134 moves1Part0135)
/-- Generated certificate helper. -/
noncomputable def moves1Part0137 : MoveTable := (.leaf (⟨8, 7, (1, 0, 0), ((1,
    -12, 12), (-12, -9, -8), (-12, 8, 9)), 0x8d, 0x851d, 0, 0x312507b46102162615c74c553⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0138 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0,
    0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0139 : MoveTable := (.node moves1Part0137 moves1Part0138)
/-- Generated certificate helper. -/
noncomputable def moves1Part0140 : MoveTable := (.node moves1Part0136 moves1Part0139)
/-- Generated certificate helper. -/
noncomputable def moves1Part0141 : MoveTable := (.node moves1Part0133 moves1Part0140)
/-- Generated certificate helper. -/
noncomputable def moves1Part0142 : MoveTable := (.leaf (⟨11, 12, (2, 0, 0), ((9, -12,
    -8), (8, 12, -9), (-12, -1, -12)), 0x63, 0x1a868, 0, 0x93c7144c49705a48016629d8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0143 : MoveTable := (.leaf (⟨4, 12, (2, 0, 0), ((9, -12, 8), (8, 12,
    9), (-12, -1, 12)), 0x9c, 0x13948, 0,
    0x4cc488bc720b88d040cb3954c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0144 : MoveTable := (.node moves1Part0142 moves1Part0143)
/-- Generated certificate helper. -/
noncomputable def moves1Part0145 : MoveTable := (.leaf (⟨0, 13, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12),
    (-12, -12, -1)), 0x1e, 0xb544, 0, 0x62503839a294405511f30ace6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0146 : MoveTable := (.leaf (⟨3, 10, (2, 0, 0),
    ((9, -8, 12), (-8, 9, 12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x2b5d32296f944471a60c41820⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0147 : MoveTable := (.node moves1Part0145 moves1Part0146)
/-- Generated certificate helper. -/
noncomputable def moves1Part0148 : MoveTable := (.node moves1Part0144 moves1Part0147)
/-- Generated certificate helper. -/
noncomputable def moves1Part0149 : MoveTable := (.leaf (⟨3, 10, (15, 0, 0), ((-9, -8, 12), (8, 9,
    12), (12, -12, 1)), 0x1e,
    0x2959, 0, 0x9b9a57ad4438a32004c864123⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0150 : MoveTable := (.leaf (⟨0, 10, (15, 0, 0), ((-9, -8, -12), (8, 9,
    -12), (12, -12, -1)), 0x4b, 0x108e9, 0, 0x22d4f2b9b311e510810683069⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0151 : MoveTable := (.node moves1Part0149 moves1Part0150)
/-- Generated certificate helper. -/
noncomputable def moves1Part0152 : MoveTable := (.leaf (⟨4, 12,
    (15, 0, 0), ((-9, -12, 8), (-8, 12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x40a6990df1691c1628a759a00⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0153 : MoveTable := (.leaf (⟨11, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12,
    -1, -12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0154 : MoveTable := (.node moves1Part0152 moves1Part0153)
/-- Generated certificate helper. -/
noncomputable def moves1Part0155 : MoveTable := (.node moves1Part0151 moves1Part0154)
/-- Generated certificate helper. -/
noncomputable def moves1Part0156 : MoveTable := (.node moves1Part0148 moves1Part0155)
/-- Generated certificate helper. -/
noncomputable def moves1Part0157 : MoveTable := (.node moves1Part0141 moves1Part0156)
/-- Generated certificate helper. -/
noncomputable def moves1Part0158 : MoveTable := (.leaf (⟨0, 16, (0, 8, 0), ((-17, 0, 0), (0, 15,
    8), (0, 8, -15)), 0x27, 0x254c1, 0,
    0x94e1101067118256290e6ad2f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0159 : MoveTable := (.leaf (⟨1, 16, (0, 2, 0), ((-17, 0, 0), (0, -8,
    -15), (0, 15,
    -8)), 0xe4, 0x2c053, 0, 0x19c0484653298225b9ea4b1a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0160 : MoveTable := (.node moves1Part0158 moves1Part0159)
/-- Generated certificate helper. -/
noncomputable def moves1Part0161 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0162 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0163 : MoveTable := (.node moves1Part0161 moves1Part0162)
/-- Generated certificate helper. -/
noncomputable def moves1Part0164 : MoveTable := (.node moves1Part0160 moves1Part0163)
/-- Generated certificate helper. -/
noncomputable def moves1Part0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0167 : MoveTable := (.node moves1Part0165 moves1Part0166)
/-- Generated certificate helper. -/
noncomputable def moves1Part0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0169 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0170 : MoveTable := (.node moves1Part0168 moves1Part0169)
/-- Generated certificate helper. -/
noncomputable def moves1Part0171 : MoveTable := (.node moves1Part0167 moves1Part0170)
/-- Generated certificate helper. -/
noncomputable def moves1Part0172 : MoveTable := (.node moves1Part0164 moves1Part0171)
/-- Generated certificate helper. -/
noncomputable def moves1Part0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0174 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0175 : MoveTable := (.node moves1Part0173 moves1Part0174)
/-- Generated certificate helper. -/
noncomputable def moves1Part0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0178 : MoveTable := (.node moves1Part0176 moves1Part0177)
/-- Generated certificate helper. -/
noncomputable def moves1Part0179 : MoveTable := (.node moves1Part0175 moves1Part0178)
/-- Generated certificate helper. -/
noncomputable def moves1Part0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0182 : MoveTable := (.node moves1Part0180 moves1Part0181)
/-- Generated certificate helper. -/
noncomputable def moves1Part0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0185 : MoveTable := (.node moves1Part0183 moves1Part0184)
/-- Generated certificate helper. -/
noncomputable def moves1Part0186 : MoveTable := (.node moves1Part0182 moves1Part0185)
/-- Generated certificate helper. -/
noncomputable def moves1Part0187 : MoveTable := (.node moves1Part0179 moves1Part0186)
/-- Generated certificate helper. -/
noncomputable def moves1Part0188 : MoveTable := (.node moves1Part0172 moves1Part0187)
/-- Generated certificate helper. -/
noncomputable def moves1Part0189 : MoveTable := (.node moves1Part0157 moves1Part0188)
/-- Generated certificate helper. -/
noncomputable def moves1Part0190 : MoveTable := (.leaf (⟨3, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4,
    0x23a42, 0xce884035a889809056bcec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0191 : MoveTable := (.leaf (⟨0, 6, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6),
    (6, 6, 17)), 0x4e, 0x4ad1, 0x125144036b1c70c0cf5110b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0192 : MoveTable := (.node moves1Part0190 moves1Part0191)
/-- Generated certificate helper. -/
noncomputable def moves1Part0193 : MoveTable := (.leaf (⟨4, 7, (18, 0, 0),
    ((-1, 6, 18), (-18, -6, 1), (-6, 17, -6)), 0x72, 0x5313, 0x1041b6060bc0c8b8474ad45, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0194 : MoveTable := (.leaf (⟨11, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0195 : MoveTable := (.node moves1Part0193 moves1Part0194)
/-- Generated certificate helper. -/
noncomputable def moves1Part0196 : MoveTable := (.node moves1Part0192 moves1Part0195)
/-- Generated certificate helper. -/
noncomputable def moves1Part0197 : MoveTable := (.leaf (⟨11, 7, (1, 0, 0), ((1, 6, -18), (18,
    -6, -1), (6, 17, 6)), 0x27, 0x28711, 0x880302f8186d11e2e2ad49, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0198 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0),
    ((1, 6, 18), (18, -6, 1), (6, 17, -6)), 0x8d, 0x56a1, 0x104601e1341a3389d12a969, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0199 : MoveTable := (.node moves1Part0197 moves1Part0198)
/-- Generated certificate helper. -/
noncomputable def moves1Part0200 : MoveTable := (.leaf (⟨0, 1, (18, 0, 0), ((-1, -18, 6), (18, 1,
    6), (-6, 6, 17)), 0x4e, 0x1c445,
    0x1c62256a00e214160263ced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0201 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((-1, -18, -6), (18, 1,
    -6), (-6,
    6, -17)), 0x1b, 0x2340d, 0xce4914b180312a05061ded, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0202 : MoveTable := (.node moves1Part0200 moves1Part0201)
/-- Generated certificate helper. -/
noncomputable def moves1Part0203 : MoveTable := (.node moves1Part0199 moves1Part0202)
/-- Generated certificate helper. -/
noncomputable def moves1Part0204 : MoveTable := (.node moves1Part0196 moves1Part0203)
/-- Generated certificate helper. -/
noncomputable def moves1Part0205 : MoveTable := (.leaf (⟨7,
    11, (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953,
    0xc5509011b40f3c22472d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0206 : MoveTable := (.leaf (⟨8, 8, (10, 0, 0), ((-17, 6, -6), (6, -1,
    -18), (6, 18,
    1)), 0x4e, 0x1a868, 0xc50b44f50103810f14b98b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0207 : MoveTable := (.node moves1Part0205 moves1Part0206)
/-- Generated certificate helper. -/
noncomputable def moves1Part0208 : MoveTable := (.leaf (⟨8, 8, (9, 0, 0), ((17, 6,
    -6), (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0xc51a00a789a189c905b1c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0209 : MoveTable := (.leaf (⟨7,
    11, (9, 0, 0), ((17, 6, 6), (6, 1, -18), (6, -18, 1)), 0x1b, 0x86ac, 0xc5781a30a04a246076256e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0210 : MoveTable := (.node moves1Part0208 moves1Part0209)
/-- Generated certificate helper. -/
noncomputable def moves1Part0211 : MoveTable := (.node moves1Part0207 moves1Part0210)
/-- Generated certificate helper. -/
noncomputable def moves1Part0212 : MoveTable := (.leaf (⟨5, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)),
    0xb4, 0x18a54, 0x22a115676c08860dc933c01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0213 : MoveTable := (.leaf (⟨6, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10, -15), (-10, 15, -6)), 0x93, 0x11163, 0x2087b88351a275a582680a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0214 : MoveTable := (.node moves1Part0212 moves1Part0213)
/-- Generated certificate helper. -/
noncomputable def moves1Part0215 : MoveTable := (.leaf (⟨6,
    17, (14, 0, 0), ((15, -6, 10), (6, -10, -15), (10, 15, -6)), 0xc6, 0x11728,
    0x2083c4ca191cf1312b0940d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0216 : MoveTable := (.leaf (⟨5, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15), (6,
    15, -10)), 0x1e, 0x1888d, 0x22a4120d3aca24b86c081e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0217 : MoveTable := (.node moves1Part0215 moves1Part0216)
/-- Generated certificate helper. -/
noncomputable def moves1Part0218 : MoveTable := (.node moves1Part0214 moves1Part0217)
/-- Generated certificate helper. -/
noncomputable def moves1Part0219 : MoveTable := (.node moves1Part0211 moves1Part0218)
/-- Generated certificate helper. -/
noncomputable def moves1Part0220 : MoveTable := (.node moves1Part0204 moves1Part0219)
/-- Generated certificate helper. -/
noncomputable def moves1Part0221 : MoveTable := (.leaf (⟨3, 19, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (-6, -15, -10)), 0x1e, 0x3a8c,
    0x1702a591518247a1a313807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0222 : MoveTable := (.leaf (⟨2, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6),
    (-6, -10, 15)), 0x36, 0x1832a, 0x1906ac463b8b15200f49023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0223 : MoveTable := (.node moves1Part0221 moves1Part0222)
/-- Generated certificate helper. -/
noncomputable def moves1Part0224 : MoveTable := (.leaf (⟨2, 16, (14, 0,
    0), ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0x190895c73096d7810a18489,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0225 : MoveTable := (.leaf (⟨3, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15), (6, -15, -10)), 0xb4, 0x3855,
    0x170204ca8b1251b50f381c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0226 : MoveTable := (.node moves1Part0224 moves1Part0225)
/-- Generated certificate helper. -/
noncomputable def moves1Part0227 : MoveTable := (.node moves1Part0223 moves1Part0226)
/-- Generated certificate helper. -/
noncomputable def moves1Part0228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0230 : MoveTable := (.node moves1Part0228 moves1Part0229)
/-- Generated certificate helper. -/
noncomputable def moves1Part0231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0233 : MoveTable := (.node moves1Part0231 moves1Part0232)
/-- Generated certificate helper. -/
noncomputable def moves1Part0234 : MoveTable := (.node moves1Part0230 moves1Part0233)
/-- Generated certificate helper. -/
noncomputable def moves1Part0235 : MoveTable := (.node moves1Part0227 moves1Part0234)
/-- Generated certificate helper. -/
noncomputable def moves1Part0236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0237 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0238 : MoveTable := (.node moves1Part0236 moves1Part0237)
/-- Generated certificate helper. -/
noncomputable def moves1Part0239 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0240 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0241 : MoveTable := (.node moves1Part0239 moves1Part0240)
/-- Generated certificate helper. -/
noncomputable def moves1Part0242 : MoveTable := (.node moves1Part0238 moves1Part0241)
/-- Generated certificate helper. -/
noncomputable def moves1Part0243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0245 : MoveTable := (.node moves1Part0243 moves1Part0244)
/-- Generated certificate helper. -/
noncomputable def moves1Part0246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0248 : MoveTable := (.node moves1Part0246 moves1Part0247)
/-- Generated certificate helper. -/
noncomputable def moves1Part0249 : MoveTable := (.node moves1Part0245 moves1Part0248)
/-- Generated certificate helper. -/
noncomputable def moves1Part0250 : MoveTable := (.node moves1Part0242 moves1Part0249)
/-- Generated certificate helper. -/
noncomputable def moves1Part0251 : MoveTable := (.node moves1Part0235 moves1Part0250)
/-- Generated certificate helper. -/
noncomputable def moves1Part0252 : MoveTable := (.node moves1Part0220 moves1Part0251)
/-- Generated certificate helper. -/
noncomputable def moves1Part0253 : MoveTable := (.node moves1Part0189 moves1Part0252)
/-- Generated certificate helper. -/
noncomputable def moves1Part0254 : MoveTable := (.node moves1Part0126 moves1Part0253)
/-- Generated certificate helper. -/
noncomputable def moves1Part0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1),
    (2, -1, 2)), 0, 0x1306c, 0x1cb0b4107a62c38864520a6, 0x68540240495be489c5c7618a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0256 : MoveTable := (.leaf (⟨1,
    1, (2, 0, 0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x5b08231d129a54d73c31040a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0257 : MoveTable := (.node moves1Part0255 moves1Part0256)
/-- Generated certificate helper. -/
noncomputable def moves1Part0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2,
    1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b, 0x28de88ac017255020a679198d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0259 : MoveTable := (.leaf (⟨5, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0260 : MoveTable := (.node moves1Part0258 moves1Part0259)
/-- Generated certificate helper. -/
noncomputable def moves1Part0261 : MoveTable := (.node moves1Part0257 moves1Part0260)
/-- Generated certificate helper. -/
noncomputable def moves1Part0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0264 : MoveTable := (.node moves1Part0262 moves1Part0263)
/-- Generated certificate helper. -/
noncomputable def moves1Part0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0267 : MoveTable := (.node moves1Part0265 moves1Part0266)
/-- Generated certificate helper. -/
noncomputable def moves1Part0268 : MoveTable := (.node moves1Part0264 moves1Part0267)
/-- Generated certificate helper. -/
noncomputable def moves1Part0269 : MoveTable := (.node moves1Part0261 moves1Part0268)
/-- Generated certificate helper. -/
noncomputable def moves1Part0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0271 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0272 : MoveTable := (.node moves1Part0270 moves1Part0271)
/-- Generated certificate helper. -/
noncomputable def moves1Part0273 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0275 : MoveTable := (.node moves1Part0273 moves1Part0274)
/-- Generated certificate helper. -/
noncomputable def moves1Part0276 : MoveTable := (.node moves1Part0272 moves1Part0275)
/-- Generated certificate helper. -/
noncomputable def moves1Part0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0279 : MoveTable := (.node moves1Part0277 moves1Part0278)
/-- Generated certificate helper. -/
noncomputable def moves1Part0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0282 : MoveTable := (.node moves1Part0280 moves1Part0281)
/-- Generated certificate helper. -/
noncomputable def moves1Part0283 : MoveTable := (.node moves1Part0279 moves1Part0282)
/-- Generated certificate helper. -/
noncomputable def moves1Part0284 : MoveTable := (.node moves1Part0276 moves1Part0283)
/-- Generated certificate helper. -/
noncomputable def moves1Part0285 : MoveTable := (.node moves1Part0269 moves1Part0284)
/-- Generated certificate helper. -/
noncomputable def moves1Part0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0288 : MoveTable := (.node moves1Part0286 moves1Part0287)
/-- Generated certificate helper. -/
noncomputable def moves1Part0289 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0291 : MoveTable := (.node moves1Part0289 moves1Part0290)
/-- Generated certificate helper. -/
noncomputable def moves1Part0292 : MoveTable := (.node moves1Part0288 moves1Part0291)
/-- Generated certificate helper. -/
noncomputable def moves1Part0293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0295 : MoveTable := (.node moves1Part0293 moves1Part0294)
/-- Generated certificate helper. -/
noncomputable def moves1Part0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0298 : MoveTable := (.node moves1Part0296 moves1Part0297)
/-- Generated certificate helper. -/
noncomputable def moves1Part0299 : MoveTable := (.node moves1Part0295 moves1Part0298)
/-- Generated certificate helper. -/
noncomputable def moves1Part0300 : MoveTable := (.node moves1Part0292 moves1Part0299)
/-- Generated certificate helper. -/
noncomputable def moves1Part0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0303 : MoveTable := (.node moves1Part0301 moves1Part0302)
/-- Generated certificate helper. -/
noncomputable def moves1Part0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0305 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0306 : MoveTable := (.node moves1Part0304 moves1Part0305)
/-- Generated certificate helper. -/
noncomputable def moves1Part0307 : MoveTable := (.node moves1Part0303 moves1Part0306)
/-- Generated certificate helper. -/
noncomputable def moves1Part0308 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0310 : MoveTable := (.node moves1Part0308 moves1Part0309)
/-- Generated certificate helper. -/
noncomputable def moves1Part0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0313 : MoveTable := (.node moves1Part0311 moves1Part0312)
/-- Generated certificate helper. -/
noncomputable def moves1Part0314 : MoveTable := (.node moves1Part0310 moves1Part0313)
/-- Generated certificate helper. -/
noncomputable def moves1Part0315 : MoveTable := (.node moves1Part0307 moves1Part0314)
/-- Generated certificate helper. -/
noncomputable def moves1Part0316 : MoveTable := (.node moves1Part0300 moves1Part0315)
/-- Generated certificate helper. -/
noncomputable def moves1Part0317 : MoveTable := (.node moves1Part0285 moves1Part0316)
/-- Generated certificate helper. -/
noncomputable def moves1Part0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0319 : MoveTable := (.leaf (⟨3, 0,
    (2, 0, 0), ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f,
    0x9963028e2616644b60e7c911⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0320 : MoveTable := (.node moves1Part0318 moves1Part0319)
/-- Generated certificate helper. -/
noncomputable def moves1Part0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0,
    5, 0)), 0x63, 0, 0x8532182684e982a2b78c0e, 0x1acc111d4024cac8a24f741a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0322 : MoveTable := (.leaf (⟨3, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x3880a58c262166c93a2d425f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0323 : MoveTable := (.node moves1Part0321 moves1Part0322)
/-- Generated certificate helper. -/
noncomputable def moves1Part0324 : MoveTable := (.node moves1Part0320 moves1Part0323)
/-- Generated certificate helper. -/
noncomputable def moves1Part0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0, 0), (0, -3,
    -4), (0, 4, -3)), 0x72, 0, 0x230118e3010a17b1686a5ca, 0x104c55a92894271690ef6006e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x52d09088a694e113b1a3239e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0327 : MoveTable := (.node moves1Part0325 moves1Part0326)
/-- Generated certificate helper. -/
noncomputable def moves1Part0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0330 : MoveTable := (.node moves1Part0328 moves1Part0329)
/-- Generated certificate helper. -/
noncomputable def moves1Part0331 : MoveTable := (.node moves1Part0327 moves1Part0330)
/-- Generated certificate helper. -/
noncomputable def moves1Part0332 : MoveTable := (.node moves1Part0324 moves1Part0331)
/-- Generated certificate helper. -/
noncomputable def moves1Part0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0335 : MoveTable := (.node moves1Part0333 moves1Part0334)
/-- Generated certificate helper. -/
noncomputable def moves1Part0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0337 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0338 : MoveTable := (.node moves1Part0336 moves1Part0337)
/-- Generated certificate helper. -/
noncomputable def moves1Part0339 : MoveTable := (.node moves1Part0335 moves1Part0338)
/-- Generated certificate helper. -/
noncomputable def moves1Part0340 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0342 : MoveTable := (.node moves1Part0340 moves1Part0341)
/-- Generated certificate helper. -/
noncomputable def moves1Part0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0345 : MoveTable := (.node moves1Part0343 moves1Part0344)
/-- Generated certificate helper. -/
noncomputable def moves1Part0346 : MoveTable := (.node moves1Part0342 moves1Part0345)
/-- Generated certificate helper. -/
noncomputable def moves1Part0347 : MoveTable := (.node moves1Part0339 moves1Part0346)
/-- Generated certificate helper. -/
noncomputable def moves1Part0348 : MoveTable := (.node moves1Part0332 moves1Part0347)
/-- Generated certificate helper. -/
noncomputable def moves1Part0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0351 : MoveTable := (.node moves1Part0349 moves1Part0350)
/-- Generated certificate helper. -/
noncomputable def moves1Part0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0353 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0354 : MoveTable := (.node moves1Part0352 moves1Part0353)
/-- Generated certificate helper. -/
noncomputable def moves1Part0355 : MoveTable := (.node moves1Part0351 moves1Part0354)
/-- Generated certificate helper. -/
noncomputable def moves1Part0356 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0358 : MoveTable := (.node moves1Part0356 moves1Part0357)
/-- Generated certificate helper. -/
noncomputable def moves1Part0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0361 : MoveTable := (.node moves1Part0359 moves1Part0360)
/-- Generated certificate helper. -/
noncomputable def moves1Part0362 : MoveTable := (.node moves1Part0358 moves1Part0361)
/-- Generated certificate helper. -/
noncomputable def moves1Part0363 : MoveTable := (.node moves1Part0355 moves1Part0362)
/-- Generated certificate helper. -/
noncomputable def moves1Part0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0366 : MoveTable := (.node moves1Part0364 moves1Part0365)
/-- Generated certificate helper. -/
noncomputable def moves1Part0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0368 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0369 : MoveTable := (.node moves1Part0367 moves1Part0368)
/-- Generated certificate helper. -/
noncomputable def moves1Part0370 : MoveTable := (.node moves1Part0366 moves1Part0369)
/-- Generated certificate helper. -/
noncomputable def moves1Part0371 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0373 : MoveTable := (.node moves1Part0371 moves1Part0372)
/-- Generated certificate helper. -/
noncomputable def moves1Part0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0376 : MoveTable := (.node moves1Part0374 moves1Part0375)
/-- Generated certificate helper. -/
noncomputable def moves1Part0377 : MoveTable := (.node moves1Part0373 moves1Part0376)
/-- Generated certificate helper. -/
noncomputable def moves1Part0378 : MoveTable := (.node moves1Part0370 moves1Part0377)
/-- Generated certificate helper. -/
noncomputable def moves1Part0379 : MoveTable := (.node moves1Part0363 moves1Part0378)
/-- Generated certificate helper. -/
noncomputable def moves1Part0380 : MoveTable := (.node moves1Part0348 moves1Part0379)
/-- Generated certificate helper. -/
noncomputable def moves1Part0381 : MoveTable := (.node moves1Part0317 moves1Part0380)
/-- Generated certificate helper. -/
noncomputable def moves1Part0382 : MoveTable := (.leaf (⟨4, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0383 : MoveTable := (.leaf (⟨4,
    3, (9, 0, 0), ((-15, 0, -8), (8, 0, -15), (0, 17, 0)), 0x63, 0xa8c5, 0,
    0x496504388f899a70cc6a12c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0384 : MoveTable := (.node moves1Part0382 moves1Part0383)
/-- Generated certificate helper. -/
noncomputable def moves1Part0385 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15),
    (0, 17, 0)), 0xc9, 0xaa1c, 0, 0x848a9791c83b4d16016250e61⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0386 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15,
    -8, 0), (-8, -15, 0), (0, 0, 17)), 0xe1, 0x11163, 0, 0x23d0e94125399b15a99300443⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0387 : MoveTable := (.node moves1Part0385 moves1Part0386)
/-- Generated certificate helper. -/
noncomputable def moves1Part0388 : MoveTable := (.node moves1Part0384 moves1Part0387)
/-- Generated certificate helper. -/
noncomputable def moves1Part0389 : MoveTable := (.leaf (⟨11, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x88663230ce41cab5352f80a40⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0390 : MoveTable := (.leaf (⟨1, 5, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (-12, 9,
    8)), 0x1b, 0x19aa0, 0, 0x94ce51018d325448ae081bc2e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0391 : MoveTable := (.node moves1Part0389 moves1Part0390)
/-- Generated certificate helper. -/
noncomputable def moves1Part0392 : MoveTable := (.leaf (⟨1, 6, (1, 0, 0), ((1,
    -12, 12), (-12, 8, 9), (12, 9, 8)), 0x1b, 0x270d, 0, 0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0393 : MoveTable := (.leaf (⟨11, 4, (16, 0, 0), ((-1, 12, 12), (-12,
    8, -9), (-12, -9, 8)), 0xe4, 0x1306c, 0,
    0x1cc3171984594e8048507a5aa⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0394 : MoveTable := (.node moves1Part0392 moves1Part0393)
/-- Generated certificate helper. -/
noncomputable def moves1Part0395 : MoveTable := (.node moves1Part0391 moves1Part0394)
/-- Generated certificate helper. -/
noncomputable def moves1Part0396 : MoveTable := (.node moves1Part0388 moves1Part0395)
/-- Generated certificate helper. -/
noncomputable def moves1Part0397 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -12,
    -8), (8, 12, -9), (12, 1, 12)), 0x36, 0x19aa0, 0, 0x7404d4b068902257854721a6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0398 : MoveTable := (.leaf (⟨2,
    15, (2, 0, 0), ((9, -12, 8), (12, 1, -12), (8, 12, 9)), 0xc6, 0x2959, 0,
    0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0399 : MoveTable := (.node moves1Part0397 moves1Part0398)
/-- Generated certificate helper. -/
noncomputable def moves1Part0400 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -8, -12), (8, -9,
    12),
    (12, 12, 1)), 0x1e, 0xb544, 0, 0x62503839a294405511f30ace6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0401 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0),
    ((-9, 8, -12), (-12, -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0, 0x4e0d3291163ce20a5d259065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0402 : MoveTable := (.node moves1Part0400 moves1Part0401)
/-- Generated certificate helper. -/
noncomputable def moves1Part0403 : MoveTable := (.node moves1Part0399 moves1Part0402)
/-- Generated certificate helper. -/
noncomputable def moves1Part0404 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2,
    0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0405 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -8, -12), (-8,
    -9, 12), (-12, 12, 1)), 0xb4, 0xb82a, 0, 0x1a12c135d02823231d619bc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0406 : MoveTable := (.node moves1Part0404 moves1Part0405)
/-- Generated certificate helper. -/
noncomputable def moves1Part0407 : MoveTable := (.leaf (⟨2,
    15, (15, 0, 0), ((-9, -12, 8), (-12, 1, -12), (-8, 12, 9)), 0x93, 0x22ec, 0,
    0x51a28981b061de272c2349644⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0408 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9),
    (-12, 1, 12)), 0x9c, 0x19115, 0, 0x68a0e40d892c4125ccc43a82f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0409 : MoveTable := (.node moves1Part0407 moves1Part0408)
/-- Generated certificate helper. -/
noncomputable def moves1Part0410 : MoveTable := (.node moves1Part0406 moves1Part0409)
/-- Generated certificate helper. -/
noncomputable def moves1Part0411 : MoveTable := (.node moves1Part0403 moves1Part0410)
/-- Generated certificate helper. -/
noncomputable def moves1Part0412 : MoveTable := (.node moves1Part0396 moves1Part0411)
/-- Generated certificate helper. -/
noncomputable def moves1Part0413 : MoveTable := (.leaf (⟨0, 17, (0, 2, 0), ((-17, 0, 0), (0, -8,
    15), (0, -15, -8)), 0xe4, 0x2c053, 0,
    0x635cf2982239060929709a131⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0414 : MoveTable := (.leaf (⟨0, 17, (0, 8, 0), ((-17, 0, 0), (0, 15,
    -8), (0, -8,
    -15)), 0xd8, 0x2521a, 0, 0x314416b1ee38c805ce4954608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0415 : MoveTable := (.node moves1Part0413 moves1Part0414)
/-- Generated certificate helper. -/
noncomputable def moves1Part0416 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0417 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0418 : MoveTable := (.node moves1Part0416 moves1Part0417)
/-- Generated certificate helper. -/
noncomputable def moves1Part0419 : MoveTable := (.node moves1Part0415 moves1Part0418)
/-- Generated certificate helper. -/
noncomputable def moves1Part0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0422 : MoveTable := (.node moves1Part0420 moves1Part0421)
/-- Generated certificate helper. -/
noncomputable def moves1Part0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0424 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0425 : MoveTable := (.node moves1Part0423 moves1Part0424)
/-- Generated certificate helper. -/
noncomputable def moves1Part0426 : MoveTable := (.node moves1Part0422 moves1Part0425)
/-- Generated certificate helper. -/
noncomputable def moves1Part0427 : MoveTable := (.node moves1Part0419 moves1Part0426)
/-- Generated certificate helper. -/
noncomputable def moves1Part0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0429 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0430 : MoveTable := (.node moves1Part0428 moves1Part0429)
/-- Generated certificate helper. -/
noncomputable def moves1Part0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0433 : MoveTable := (.node moves1Part0431 moves1Part0432)
/-- Generated certificate helper. -/
noncomputable def moves1Part0434 : MoveTable := (.node moves1Part0430 moves1Part0433)
/-- Generated certificate helper. -/
noncomputable def moves1Part0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0437 : MoveTable := (.node moves1Part0435 moves1Part0436)
/-- Generated certificate helper. -/
noncomputable def moves1Part0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0440 : MoveTable := (.node moves1Part0438 moves1Part0439)
/-- Generated certificate helper. -/
noncomputable def moves1Part0441 : MoveTable := (.node moves1Part0437 moves1Part0440)
/-- Generated certificate helper. -/
noncomputable def moves1Part0442 : MoveTable := (.node moves1Part0434 moves1Part0441)
/-- Generated certificate helper. -/
noncomputable def moves1Part0443 : MoveTable := (.node moves1Part0427 moves1Part0442)
/-- Generated certificate helper. -/
noncomputable def moves1Part0444 : MoveTable := (.node moves1Part0412 moves1Part0443)
/-- Generated certificate helper. -/
noncomputable def moves1Part0445 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0), ((-1, 18, 6), (6, 6,
    -17), (-18, 1, -6)), 0x27,
    0x298d0, 0xcc80c414bceb881a54288e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0446 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6),
    (-6, -6, -17)), 0x4e, 0x4ad1, 0x125144036b1c70c0cf5110b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0447 : MoveTable := (.node moves1Part0445 moves1Part0446)
/-- Generated certificate helper. -/
noncomputable def moves1Part0448 : MoveTable := (.leaf (⟨2, 3, (18, 0,
    0), ((-1, 6, 18), (6, -17, 6), (-18, -6, 1)), 0x1b, 0xd702, 0x186126071ac2f8b405521c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0449 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (6, -17, -6)), 0x8d, 0x2046b,
    0xa960cf1709a07c0c142d44, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0450 : MoveTable := (.node moves1Part0448 moves1Part0449)
/-- Generated certificate helper. -/
noncomputable def moves1Part0451 : MoveTable := (.node moves1Part0447 moves1Part0450)
/-- Generated certificate helper. -/
noncomputable def moves1Part0452 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, 6, -18), (18,
    -6, -1), (-6, -17, -6)), 0x72, 0x2074a, 0xa90344e89c6c09a0f22968, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0453 : MoveTable := (.leaf (⟨2, 3, (1, 0,
    0), ((1, 6, 18), (-6, -17, 6), (18, -6, 1)), 0xe4, 0xd423, 0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0454 : MoveTable := (.node moves1Part0452 moves1Part0453)
/-- Generated certificate helper. -/
noncomputable def moves1Part0455 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, -18, 6), (-18,
    -1, -6), (6, -6, -17)), 0xb1, 0x429d,
    0x1253b98d1822279a015a08a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0456 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18, 1,
    -6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0457 : MoveTable := (.node moves1Part0455 moves1Part0456)
/-- Generated certificate helper. -/
noncomputable def moves1Part0458 : MoveTable := (.node moves1Part0454 moves1Part0457)
/-- Generated certificate helper. -/
noncomputable def moves1Part0459 : MoveTable := (.node moves1Part0451 moves1Part0458)
/-- Generated certificate helper. -/
noncomputable def moves1Part0460 : MoveTable := (.leaf (⟨11, 11,
    (9, 0, 0), ((17, -6, -6), (6, 18, -1), (6, -1, 18)), 0xd8, 0x1b1a, 0xa640d4013c2d3c6045b989,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0461 : MoveTable := (.leaf (⟨1, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (-6, 1, 18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0462 : MoveTable := (.node moves1Part0460 moves1Part0461)
/-- Generated certificate helper. -/
noncomputable def moves1Part0463 : MoveTable := (.leaf (⟨1, 10, (10, 0, 0), ((-17, -6, 6), (-6,
    18, 1),
    (6, 1, 18)), 0xd8, 0x1035c, 0xe41302e58123894d043daa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0464 : MoveTable := (.leaf (⟨11, 11, (10, 0, 0), ((-17,
    -6, -6), (-6, 18, -1), (-6, -1, 18)), 0x27, 0x14e5, 0xa6685e202868242274b1cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0465 : MoveTable := (.node moves1Part0463 moves1Part0464)
/-- Generated certificate helper. -/
noncomputable def moves1Part0466 : MoveTable := (.node moves1Part0462 moves1Part0465)
/-- Generated certificate helper. -/
noncomputable def moves1Part0467 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4,
    0x22e011054c0cc789aa3ac23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0468 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, -6, 10), (10,
    -15, 6), (-6,
    -10, -15)), 0xc9, 0x3362, 0x20c5b4c271e25429e048483, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0469 : MoveTable := (.node moves1Part0467 moves1Part0468)
/-- Generated certificate helper. -/
noncomputable def moves1Part0470 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0),
    ((15, -6, 10), (-10, -15, 6), (6, -10, -15)), 0x63, 0x3529, 0x20c2c4ee119ab03d4819029, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0471 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -10, -6), (-6,
    -15, 10), (10, 6, 15)), 0x87, 0x1181d,
    0x22e61a092a0805344f18567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0472 : MoveTable := (.node moves1Part0470 moves1Part0471)
/-- Generated certificate helper. -/
noncomputable def moves1Part0473 : MoveTable := (.node moves1Part0469 moves1Part0472)
/-- Generated certificate helper. -/
noncomputable def moves1Part0474 : MoveTable := (.node moves1Part0466 moves1Part0473)
/-- Generated certificate helper. -/
noncomputable def moves1Part0475 : MoveTable := (.node moves1Part0459 moves1Part0474)
/-- Generated certificate helper. -/
noncomputable def moves1Part0476 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0),
    ((-15, 10, -6), (10, 6, -15), (-6, -15, -10)), 0xe1, 0x18a54, 0x190339716944743d400a464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0477 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -6, -10), (6,
    10, -15), (-10, 15, 6)), 0xc6, 0xa760,
    0x1d142406230b07b44a59c61, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0478 : MoveTable := (.node moves1Part0476 moves1Part0477)
/-- Generated certificate helper. -/
noncomputable def moves1Part0479 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -6, -10), (-6,
    10,
    -15), (10, 15, 6)), 0x93, 0xa12b, 0x1d18158430128509af08ceb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0480 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0),
    ((15, 10, -6), (-10, 6, -15), (6, -15, -10)), 0x4b, 0x1888d, 0x190388ad8adc6029e820d21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0481 : MoveTable := (.node moves1Part0479 moves1Part0480)
/-- Generated certificate helper. -/
noncomputable def moves1Part0482 : MoveTable := (.node moves1Part0478 moves1Part0481)
/-- Generated certificate helper. -/
noncomputable def moves1Part0483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0485 : MoveTable := (.node moves1Part0483 moves1Part0484)
/-- Generated certificate helper. -/
noncomputable def moves1Part0486 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0488 : MoveTable := (.node moves1Part0486 moves1Part0487)
/-- Generated certificate helper. -/
noncomputable def moves1Part0489 : MoveTable := (.node moves1Part0485 moves1Part0488)
/-- Generated certificate helper. -/
noncomputable def moves1Part0490 : MoveTable := (.node moves1Part0482 moves1Part0489)
/-- Generated certificate helper. -/
noncomputable def moves1Part0491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0492 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0493 : MoveTable := (.node moves1Part0491 moves1Part0492)
/-- Generated certificate helper. -/
noncomputable def moves1Part0494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0495 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0496 : MoveTable := (.node moves1Part0494 moves1Part0495)
/-- Generated certificate helper. -/
noncomputable def moves1Part0497 : MoveTable := (.node moves1Part0493 moves1Part0496)
/-- Generated certificate helper. -/
noncomputable def moves1Part0498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0500 : MoveTable := (.node moves1Part0498 moves1Part0499)
/-- Generated certificate helper. -/
noncomputable def moves1Part0501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0503 : MoveTable := (.node moves1Part0501 moves1Part0502)
/-- Generated certificate helper. -/
noncomputable def moves1Part0504 : MoveTable := (.node moves1Part0500 moves1Part0503)
/-- Generated certificate helper. -/
noncomputable def moves1Part0505 : MoveTable := (.node moves1Part0497 moves1Part0504)
/-- Generated certificate helper. -/
noncomputable def moves1Part0506 : MoveTable := (.node moves1Part0490 moves1Part0505)
/-- Generated certificate helper. -/
noncomputable def moves1Part0507 : MoveTable := (.node moves1Part0475 moves1Part0506)
/-- Generated certificate helper. -/
noncomputable def moves1Part0508 : MoveTable := (.node moves1Part0444 moves1Part0507)
/-- Generated certificate helper. -/
noncomputable def moves1Part0509 : MoveTable := (.node moves1Part0381 moves1Part0508)
/-- Generated certificate helper. -/
noncomputable def moves1Part0510 : MoveTable := (.node moves1Part0254 moves1Part0509)
/-- Generated certificate helper. -/
noncomputable def moves1Part0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0,
    0x14e5, 0x1891a05152e0e200277b4a6, 0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0512 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x16e686004bd9111c8351506,
    0x4c0440054d7ad128ccee33065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0513 : MoveTable := (.node moves1Part0511 moves1Part0512)
/-- Generated certificate helper. -/
noncomputable def moves1Part0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2),
    (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af, 0x31dc99a86562d1100644809af⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0515 : MoveTable := (.leaf (⟨10,
    3, (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0516 : MoveTable := (.node moves1Part0514 moves1Part0515)
/-- Generated certificate helper. -/
noncomputable def moves1Part0517 : MoveTable := (.node moves1Part0513 moves1Part0516)
/-- Generated certificate helper. -/
noncomputable def moves1Part0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0520 : MoveTable := (.node moves1Part0518 moves1Part0519)
/-- Generated certificate helper. -/
noncomputable def moves1Part0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0523 : MoveTable := (.node moves1Part0521 moves1Part0522)
/-- Generated certificate helper. -/
noncomputable def moves1Part0524 : MoveTable := (.node moves1Part0520 moves1Part0523)
/-- Generated certificate helper. -/
noncomputable def moves1Part0525 : MoveTable := (.node moves1Part0517 moves1Part0524)
/-- Generated certificate helper. -/
noncomputable def moves1Part0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0527 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0528 : MoveTable := (.node moves1Part0526 moves1Part0527)
/-- Generated certificate helper. -/
noncomputable def moves1Part0529 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0531 : MoveTable := (.node moves1Part0529 moves1Part0530)
/-- Generated certificate helper. -/
noncomputable def moves1Part0532 : MoveTable := (.node moves1Part0528 moves1Part0531)
/-- Generated certificate helper. -/
noncomputable def moves1Part0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0535 : MoveTable := (.node moves1Part0533 moves1Part0534)
/-- Generated certificate helper. -/
noncomputable def moves1Part0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0538 : MoveTable := (.node moves1Part0536 moves1Part0537)
/-- Generated certificate helper. -/
noncomputable def moves1Part0539 : MoveTable := (.node moves1Part0535 moves1Part0538)
/-- Generated certificate helper. -/
noncomputable def moves1Part0540 : MoveTable := (.node moves1Part0532 moves1Part0539)
/-- Generated certificate helper. -/
noncomputable def moves1Part0541 : MoveTable := (.node moves1Part0525 moves1Part0540)
/-- Generated certificate helper. -/
noncomputable def moves1Part0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0544 : MoveTable := (.node moves1Part0542 moves1Part0543)
/-- Generated certificate helper. -/
noncomputable def moves1Part0545 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0547 : MoveTable := (.node moves1Part0545 moves1Part0546)
/-- Generated certificate helper. -/
noncomputable def moves1Part0548 : MoveTable := (.node moves1Part0544 moves1Part0547)
/-- Generated certificate helper. -/
noncomputable def moves1Part0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0551 : MoveTable := (.node moves1Part0549 moves1Part0550)
/-- Generated certificate helper. -/
noncomputable def moves1Part0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0554 : MoveTable := (.node moves1Part0552 moves1Part0553)
/-- Generated certificate helper. -/
noncomputable def moves1Part0555 : MoveTable := (.node moves1Part0551 moves1Part0554)
/-- Generated certificate helper. -/
noncomputable def moves1Part0556 : MoveTable := (.node moves1Part0548 moves1Part0555)
/-- Generated certificate helper. -/
noncomputable def moves1Part0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0559 : MoveTable := (.node moves1Part0557 moves1Part0558)
/-- Generated certificate helper. -/
noncomputable def moves1Part0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0562 : MoveTable := (.node moves1Part0560 moves1Part0561)
/-- Generated certificate helper. -/
noncomputable def moves1Part0563 : MoveTable := (.node moves1Part0559 moves1Part0562)
/-- Generated certificate helper. -/
noncomputable def moves1Part0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0566 : MoveTable := (.node moves1Part0564 moves1Part0565)
/-- Generated certificate helper. -/
noncomputable def moves1Part0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0569 : MoveTable := (.node moves1Part0567 moves1Part0568)
/-- Generated certificate helper. -/
noncomputable def moves1Part0570 : MoveTable := (.node moves1Part0566 moves1Part0569)
/-- Generated certificate helper. -/
noncomputable def moves1Part0571 : MoveTable := (.node moves1Part0563 moves1Part0570)
/-- Generated certificate helper. -/
noncomputable def moves1Part0572 : MoveTable := (.node moves1Part0556 moves1Part0571)
/-- Generated certificate helper. -/
noncomputable def moves1Part0573 : MoveTable := (.node moves1Part0541 moves1Part0572)
/-- Generated certificate helper. -/
noncomputable def moves1Part0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x48805190cb8b8e16c9488326f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0575 : MoveTable := (.leaf (⟨6, 2,
    (2, 0, 0), ((3, 0, 4), (0, -5, 0), (-4, 0, 3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x191012a847901a64cdd08b16f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0576 : MoveTable := (.node moves1Part0574 moves1Part0575)
/-- Generated certificate helper. -/
noncomputable def moves1Part0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4,
    0, -3)), 0x39, 0, 0xc43b1e048caa83a285882d, 0x24a230d643c42e82a6d7c988⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0578 : MoveTable := (.leaf (⟨11, 1, (2,
    0, 0), ((3, -4, 0), (0, 0, 5), (4, 3, 0)), 0x2d, 0, 0x867a4e562803845c812da1,
    0x1988b480453862e9be0c521b2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0579 : MoveTable := (.node moves1Part0577 moves1Part0578)
/-- Generated certificate helper. -/
noncomputable def moves1Part0580 : MoveTable := (.node moves1Part0576 moves1Part0579)
/-- Generated certificate helper. -/
noncomputable def moves1Part0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0, 0), (0, -3,
    -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c, 0x21c034a16a6b1ee90833818b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b,
    0x4ad0a200e37b9ac2c6060ce42⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0583 : MoveTable := (.node moves1Part0581 moves1Part0582)
/-- Generated certificate helper. -/
noncomputable def moves1Part0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0586 : MoveTable := (.node moves1Part0584 moves1Part0585)
/-- Generated certificate helper. -/
noncomputable def moves1Part0587 : MoveTable := (.node moves1Part0583 moves1Part0586)
/-- Generated certificate helper. -/
noncomputable def moves1Part0588 : MoveTable := (.node moves1Part0580 moves1Part0587)
/-- Generated certificate helper. -/
noncomputable def moves1Part0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0591 : MoveTable := (.node moves1Part0589 moves1Part0590)
/-- Generated certificate helper. -/
noncomputable def moves1Part0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0593 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0594 : MoveTable := (.node moves1Part0592 moves1Part0593)
/-- Generated certificate helper. -/
noncomputable def moves1Part0595 : MoveTable := (.node moves1Part0591 moves1Part0594)
/-- Generated certificate helper. -/
noncomputable def moves1Part0596 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0598 : MoveTable := (.node moves1Part0596 moves1Part0597)
/-- Generated certificate helper. -/
noncomputable def moves1Part0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0601 : MoveTable := (.node moves1Part0599 moves1Part0600)
/-- Generated certificate helper. -/
noncomputable def moves1Part0602 : MoveTable := (.node moves1Part0598 moves1Part0601)
/-- Generated certificate helper. -/
noncomputable def moves1Part0603 : MoveTable := (.node moves1Part0595 moves1Part0602)
/-- Generated certificate helper. -/
noncomputable def moves1Part0604 : MoveTable := (.node moves1Part0588 moves1Part0603)
/-- Generated certificate helper. -/
noncomputable def moves1Part0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0607 : MoveTable := (.node moves1Part0605 moves1Part0606)
/-- Generated certificate helper. -/
noncomputable def moves1Part0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0609 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0610 : MoveTable := (.node moves1Part0608 moves1Part0609)
/-- Generated certificate helper. -/
noncomputable def moves1Part0611 : MoveTable := (.node moves1Part0607 moves1Part0610)
/-- Generated certificate helper. -/
noncomputable def moves1Part0612 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0614 : MoveTable := (.node moves1Part0612 moves1Part0613)
/-- Generated certificate helper. -/
noncomputable def moves1Part0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0617 : MoveTable := (.node moves1Part0615 moves1Part0616)
/-- Generated certificate helper. -/
noncomputable def moves1Part0618 : MoveTable := (.node moves1Part0614 moves1Part0617)
/-- Generated certificate helper. -/
noncomputable def moves1Part0619 : MoveTable := (.node moves1Part0611 moves1Part0618)
/-- Generated certificate helper. -/
noncomputable def moves1Part0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0622 : MoveTable := (.node moves1Part0620 moves1Part0621)
/-- Generated certificate helper. -/
noncomputable def moves1Part0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0624 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0625 : MoveTable := (.node moves1Part0623 moves1Part0624)
/-- Generated certificate helper. -/
noncomputable def moves1Part0626 : MoveTable := (.node moves1Part0622 moves1Part0625)
/-- Generated certificate helper. -/
noncomputable def moves1Part0627 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0629 : MoveTable := (.node moves1Part0627 moves1Part0628)
/-- Generated certificate helper. -/
noncomputable def moves1Part0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0632 : MoveTable := (.node moves1Part0630 moves1Part0631)
/-- Generated certificate helper. -/
noncomputable def moves1Part0633 : MoveTable := (.node moves1Part0629 moves1Part0632)
/-- Generated certificate helper. -/
noncomputable def moves1Part0634 : MoveTable := (.node moves1Part0626 moves1Part0633)
/-- Generated certificate helper. -/
noncomputable def moves1Part0635 : MoveTable := (.node moves1Part0619 moves1Part0634)
/-- Generated certificate helper. -/
noncomputable def moves1Part0636 : MoveTable := (.node moves1Part0604 moves1Part0635)
/-- Generated certificate helper. -/
noncomputable def moves1Part0637 : MoveTable := (.node moves1Part0573 moves1Part0636)
/-- Generated certificate helper. -/
noncomputable def moves1Part0638 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15,
    -8, 0), (0, 0, 17), (8, -15, 0)), 0x87, 0x18561, 0, 0x9a2413a9af64065300827452b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0639 : MoveTable := (.leaf (⟨2,
    1, (8, 0, 0), ((15, 0, 8), (0, -17, 0), (8, 0, -15)), 0xc6, 0x3855, 0,
    0x59a114b00e989e42c8e80a86d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0640 : MoveTable := (.node moves1Part0638 moves1Part0639)
/-- Generated certificate helper. -/
noncomputable def moves1Part0641 : MoveTable := (.leaf (⟨8, 2, (8, 0, 0), ((15, 0, -8), (0, -17,
    0),
    (-8, 0, -15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0642 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0),
    ((-15, 8, 0), (0, 0, 17), (8, 15, 0)), 0x78, 0x3362, 0, 0x3b54f9c901195904add1208c0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0643 : MoveTable := (.node moves1Part0641 moves1Part0642)
/-- Generated certificate helper. -/
noncomputable def moves1Part0644 : MoveTable := (.node moves1Part0640 moves1Part0643)
/-- Generated certificate helper. -/
noncomputable def moves1Part0645 : MoveTable := (.leaf (⟨7, 6, (16, 0, 0), ((-1, -12, -12), (12,
    8, -9), (-12, 9, -8)), 0xb1,
    0x10b0b, 0, 0x71de5140115046944973611a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0646 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x8c00229dee0a9239226b230cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0647 : MoveTable := (.node moves1Part0645 moves1Part0646)
/-- Generated certificate helper. -/
noncomputable def moves1Part0648 : MoveTable := (.leaf (⟨7, 6, (16,
    0, 0), ((-1, 12, -12), (12, -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0649 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (-12,
    -9, 8)), 0x4e, 0x10665, 0, 0x2bcee8820248c2a3348c9ae48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0650 : MoveTable := (.node moves1Part0648 moves1Part0649)
/-- Generated certificate helper. -/
noncomputable def moves1Part0651 : MoveTable := (.node moves1Part0647 moves1Part0650)
/-- Generated certificate helper. -/
noncomputable def moves1Part0652 : MoveTable := (.node moves1Part0644 moves1Part0651)
/-- Generated certificate helper. -/
noncomputable def moves1Part0653 : MoveTable := (.leaf (⟨7,
    8, (2, 0, 0), ((9, -12, -8), (-12, -1, -12), (-8, -12, 9)), 0xc6, 0xb82a, 0,
    0x838f34c82b615e088d42311a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0654 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, 12, -8), (8, 12,
    9), (-12,
    -1, 12)), 0x63, 0x8953, 0, 0x540ab930913346e3cc280092f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0655 : MoveTable := (.node moves1Part0653 moves1Part0654)
/-- Generated certificate helper. -/
noncomputable def moves1Part0656 : MoveTable := (.leaf (⟨2, 12, (2, 0, 0),
    ((9, -8, -12), (8, -9, 12), (-12, -12, -1)), 0x4b, 0x13305, 0, 0x9a1227ca23734245960c028c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0657 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0,
    0x2b5d32296f944471a60c41820⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0658 : MoveTable := (.node moves1Part0656 moves1Part0657)
/-- Generated certificate helper. -/
noncomputable def moves1Part0659 : MoveTable := (.node moves1Part0655 moves1Part0658)
/-- Generated certificate helper. -/
noncomputable def moves1Part0660 : MoveTable := (.leaf (⟨2, 10, (2, 0, 0), ((9, 8, -12), (-8,
    -9, -12), (-12, 12, -1)), 0x1e, 0x2959, 0, 0x9b9a57ad4438a32004c864123⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0661 : MoveTable := (.leaf (⟨4, 10, (2,
    0, 0), ((9, 8, 12), (-8, -9, 12), (-12, 12, 1)), 0x4b, 0x108e9, 0,
    0x22d4f2b9b311e510810683069⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0662 : MoveTable := (.node moves1Part0660 moves1Part0661)
/-- Generated certificate helper. -/
noncomputable def moves1Part0663 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12),
    (-8, 12, 9)), 0x6c, 0x1942c, 0, 0x4864b81dd3781856a0c450a23⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0664 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0),
    ((-9, -12, -8), (8, -12, 9), (-12, 1, 12)), 0x36, 0x1754, 0,
    0x911915160b1b8cd4bc020a0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0665 : MoveTable := (.node moves1Part0663 moves1Part0664)
/-- Generated certificate helper. -/
noncomputable def moves1Part0666 : MoveTable := (.node moves1Part0662 moves1Part0665)
/-- Generated certificate helper. -/
noncomputable def moves1Part0667 : MoveTable := (.node moves1Part0659 moves1Part0666)
/-- Generated certificate helper. -/
noncomputable def moves1Part0668 : MoveTable := (.node moves1Part0652 moves1Part0667)
/-- Generated certificate helper. -/
noncomputable def moves1Part0669 : MoveTable := (.leaf (⟨3, 16, (0, 2, 0),
    ((17, 0, 0), (0, -8, 15), (0, 15, 8)), 0x4e, 0x25650, 0, 0x84a33180e4088a66a12c7a96e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0670 : MoveTable := (.leaf (⟨3, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    15), (0, -15, 8)), 0xe4, 0x2c053, 0,
    0x19c0484653298225b9ea4b1a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0671 : MoveTable := (.node moves1Part0669 moves1Part0670)
/-- Generated certificate helper. -/
noncomputable def moves1Part0672 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0673 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0674 : MoveTable := (.node moves1Part0672 moves1Part0673)
/-- Generated certificate helper. -/
noncomputable def moves1Part0675 : MoveTable := (.node moves1Part0671 moves1Part0674)
/-- Generated certificate helper. -/
noncomputable def moves1Part0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0678 : MoveTable := (.node moves1Part0676 moves1Part0677)
/-- Generated certificate helper. -/
noncomputable def moves1Part0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0680 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0681 : MoveTable := (.node moves1Part0679 moves1Part0680)
/-- Generated certificate helper. -/
noncomputable def moves1Part0682 : MoveTable := (.node moves1Part0678 moves1Part0681)
/-- Generated certificate helper. -/
noncomputable def moves1Part0683 : MoveTable := (.node moves1Part0675 moves1Part0682)
/-- Generated certificate helper. -/
noncomputable def moves1Part0684 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0686 : MoveTable := (.node moves1Part0684 moves1Part0685)
/-- Generated certificate helper. -/
noncomputable def moves1Part0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0689 : MoveTable := (.node moves1Part0687 moves1Part0688)
/-- Generated certificate helper. -/
noncomputable def moves1Part0690 : MoveTable := (.node moves1Part0686 moves1Part0689)
/-- Generated certificate helper. -/
noncomputable def moves1Part0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0693 : MoveTable := (.node moves1Part0691 moves1Part0692)
/-- Generated certificate helper. -/
noncomputable def moves1Part0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0696 : MoveTable := (.node moves1Part0694 moves1Part0695)
/-- Generated certificate helper. -/
noncomputable def moves1Part0697 : MoveTable := (.node moves1Part0693 moves1Part0696)
/-- Generated certificate helper. -/
noncomputable def moves1Part0698 : MoveTable := (.node moves1Part0690 moves1Part0697)
/-- Generated certificate helper. -/
noncomputable def moves1Part0699 : MoveTable := (.node moves1Part0683 moves1Part0698)
/-- Generated certificate helper. -/
noncomputable def moves1Part0700 : MoveTable := (.node moves1Part0668 moves1Part0699)
/-- Generated certificate helper. -/
noncomputable def moves1Part0701 : MoveTable := (.leaf (⟨4, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4, 0x23a42,
    0xce884035a889809056bcec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0702 : MoveTable := (.leaf (⟨2, 7, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (6, 6,
    17)), 0x1b, 0x58ca, 0x1040c003635e6144ee5952a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0703 : MoveTable := (.node moves1Part0701 moves1Part0702)
/-- Generated certificate helper. -/
noncomputable def moves1Part0704 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -6,
    -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0x1650ba04030488a8666bd27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0705 : MoveTable := (.leaf (⟨1,
    0, (18, 0, 0), ((-1, 6, -18), (18, 6, 1), (6, -17, -6)), 0x27, 0x2b460,
    0xef500b0409634c48173586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0706 : MoveTable := (.node moves1Part0704 moves1Part0705)
/-- Generated certificate helper. -/
noncomputable def moves1Part0707 : MoveTable := (.node moves1Part0703 moves1Part0706)
/-- Generated certificate helper. -/
noncomputable def moves1Part0708 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, 6, -18), (6, 17,
    6), (-18, 6, 1)), 0x4e, 0x2a318, 0xab1200c8102e19a2a3bd2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0709 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0),
    ((-1, -6, -18), (18, -6, 1), (6, 17, -6)), 0x72, 0x1d062, 0x1e758d022c140205313358e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0710 : MoveTable := (.node moves1Part0708 moves1Part0709)
/-- Generated certificate helper. -/
noncomputable def moves1Part0711 : MoveTable := (.leaf (⟨4, 1, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (6, -6, -17)), 0x4e, 0x1c445,
    0x1c62256a00e214160263ced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0712 : MoveTable := (.leaf (⟨2, 1, (1, 0, 0), ((1, 18, 6), (-18, -1,
    6), (6, -6,
    17)), 0x1b, 0x2340d, 0xce4914b180312a05061ded, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0713 : MoveTable := (.node moves1Part0711 moves1Part0712)
/-- Generated certificate helper. -/
noncomputable def moves1Part0714 : MoveTable := (.node moves1Part0710 moves1Part0713)
/-- Generated certificate helper. -/
noncomputable def moves1Part0715 : MoveTable := (.node moves1Part0707 moves1Part0714)
/-- Generated certificate helper. -/
noncomputable def moves1Part0716 : MoveTable := (.leaf (⟨9, 9, (9,
    0, 0), ((17, -6, -6), (-6, -18, 1), (6, -1, 18)), 0x72, 0x19942, 0xe4701831242b2c2266a14f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0717 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6, -1, -18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0718 : MoveTable := (.node moves1Part0716 moves1Part0717)
/-- Generated certificate helper. -/
noncomputable def moves1Part0719 : MoveTable := (.leaf (⟨9, 9, (9, 0, 0), ((17, 6, -6), (-6, 18,
    1),
    (6, 1, 18)), 0x27, 0xb544, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0720 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, 6,
    6), (-6, 18, -1), (6, 1, -18)), 0x8d, 0x1942c, 0xe4585221b00e346057a90d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0721 : MoveTable := (.node moves1Part0719 moves1Part0720)
/-- Generated certificate helper. -/
noncomputable def moves1Part0722 : MoveTable := (.node moves1Part0718 moves1Part0721)
/-- Generated certificate helper. -/
noncomputable def moves1Part0723 : MoveTable := (.leaf (⟨0, 18, (14, 0, 0), ((15, 10, 6), (-6, 15,
    -10), (-10, 6, 15)), 0x87, 0xa8c5,
    0x20f01524444ed7058b32843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0724 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, 6, -10), (-10,
    15, -6), (6,
    10, 15)), 0xc9, 0x3362, 0x20c5b4c271e25429e048483, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0725 : MoveTable := (.node moves1Part0723 moves1Part0724)
/-- Generated certificate helper. -/
noncomputable def moves1Part0726 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0),
    ((-15, 6, -10), (-10, -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0x20b344890954c1a1af01c4e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0727 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15), (-6, -15, 10)), 0xe1, 0x3855,
    0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0728 : MoveTable := (.node moves1Part0726 moves1Part0727)
/-- Generated certificate helper. -/
noncomputable def moves1Part0729 : MoveTable := (.node moves1Part0725 moves1Part0728)
/-- Generated certificate helper. -/
noncomputable def moves1Part0730 : MoveTable := (.node moves1Part0722 moves1Part0729)
/-- Generated certificate helper. -/
noncomputable def moves1Part0731 : MoveTable := (.node moves1Part0715 moves1Part0730)
/-- Generated certificate helper. -/
noncomputable def moves1Part0732 : MoveTable := (.leaf (⟨0, 17, (5, 0, 0),
    ((-15, 10, -6), (-6, -15, -10), (-10, -6, 15)), 0x87, 0xaa1c, 0x110229f171c665b12203425, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0733 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0), ((-15, -6, -10), (-10,
    15, 6), (6, 10, -15)), 0xc9, 0x3529,
    0x17053025224d16bc6871c40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0734 : MoveTable := (.node moves1Part0732 moves1Part0733)
/-- Generated certificate helper. -/
noncomputable def moves1Part0735 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0x190895c73096d7810a18489, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0736 : MoveTable := (.leaf (⟨2, 15, (14,
    0, 0), ((15, 10, -6), (-10, 6, -15), (-6, 15, 10)), 0x1e, 0x18a54, 0x1b13048c829e702dc928d02,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0737 : MoveTable := (.node moves1Part0735 moves1Part0736)
/-- Generated certificate helper. -/
noncomputable def moves1Part0738 : MoveTable := (.node moves1Part0734 moves1Part0737)
/-- Generated certificate helper. -/
noncomputable def moves1Part0739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0741 : MoveTable := (.node moves1Part0739 moves1Part0740)
/-- Generated certificate helper. -/
noncomputable def moves1Part0742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0744 : MoveTable := (.node moves1Part0742 moves1Part0743)
/-- Generated certificate helper. -/
noncomputable def moves1Part0745 : MoveTable := (.node moves1Part0741 moves1Part0744)
/-- Generated certificate helper. -/
noncomputable def moves1Part0746 : MoveTable := (.node moves1Part0738 moves1Part0745)
/-- Generated certificate helper. -/
noncomputable def moves1Part0747 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0748 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0749 : MoveTable := (.node moves1Part0747 moves1Part0748)
/-- Generated certificate helper. -/
noncomputable def moves1Part0750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0751 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0752 : MoveTable := (.node moves1Part0750 moves1Part0751)
/-- Generated certificate helper. -/
noncomputable def moves1Part0753 : MoveTable := (.node moves1Part0749 moves1Part0752)
/-- Generated certificate helper. -/
noncomputable def moves1Part0754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0756 : MoveTable := (.node moves1Part0754 moves1Part0755)
/-- Generated certificate helper. -/
noncomputable def moves1Part0757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0759 : MoveTable := (.node moves1Part0757 moves1Part0758)
/-- Generated certificate helper. -/
noncomputable def moves1Part0760 : MoveTable := (.node moves1Part0756 moves1Part0759)
/-- Generated certificate helper. -/
noncomputable def moves1Part0761 : MoveTable := (.node moves1Part0753 moves1Part0760)
/-- Generated certificate helper. -/
noncomputable def moves1Part0762 : MoveTable := (.node moves1Part0746 moves1Part0761)
/-- Generated certificate helper. -/
noncomputable def moves1Part0763 : MoveTable := (.node moves1Part0731 moves1Part0762)
/-- Generated certificate helper. -/
noncomputable def moves1Part0764 : MoveTable := (.node moves1Part0700 moves1Part0763)
/-- Generated certificate helper. -/
noncomputable def moves1Part0765 : MoveTable := (.node moves1Part0637 moves1Part0764)
/-- Generated certificate helper. -/
noncomputable def moves1Part0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0x16e03c316b20938c44428c5, 0x811220b40a5c9e87326588ce6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((-1, 2,
    -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187,
    0x448c72096c6a5538446f2b801⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0768 : MoveTable := (.node moves1Part0766 moves1Part0767)
/-- Generated certificate helper. -/
noncomputable def moves1Part0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2,
    1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b, 0x28de88ac017255020a679198d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0770 : MoveTable := (.leaf (⟨7, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0771 : MoveTable := (.node moves1Part0769 moves1Part0770)
/-- Generated certificate helper. -/
noncomputable def moves1Part0772 : MoveTable := (.node moves1Part0768 moves1Part0771)
/-- Generated certificate helper. -/
noncomputable def moves1Part0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0775 : MoveTable := (.node moves1Part0773 moves1Part0774)
/-- Generated certificate helper. -/
noncomputable def moves1Part0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0778 : MoveTable := (.node moves1Part0776 moves1Part0777)
/-- Generated certificate helper. -/
noncomputable def moves1Part0779 : MoveTable := (.node moves1Part0775 moves1Part0778)
/-- Generated certificate helper. -/
noncomputable def moves1Part0780 : MoveTable := (.node moves1Part0772 moves1Part0779)
/-- Generated certificate helper. -/
noncomputable def moves1Part0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0782 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0783 : MoveTable := (.node moves1Part0781 moves1Part0782)
/-- Generated certificate helper. -/
noncomputable def moves1Part0784 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0786 : MoveTable := (.node moves1Part0784 moves1Part0785)
/-- Generated certificate helper. -/
noncomputable def moves1Part0787 : MoveTable := (.node moves1Part0783 moves1Part0786)
/-- Generated certificate helper. -/
noncomputable def moves1Part0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0790 : MoveTable := (.node moves1Part0788 moves1Part0789)
/-- Generated certificate helper. -/
noncomputable def moves1Part0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0793 : MoveTable := (.node moves1Part0791 moves1Part0792)
/-- Generated certificate helper. -/
noncomputable def moves1Part0794 : MoveTable := (.node moves1Part0790 moves1Part0793)
/-- Generated certificate helper. -/
noncomputable def moves1Part0795 : MoveTable := (.node moves1Part0787 moves1Part0794)
/-- Generated certificate helper. -/
noncomputable def moves1Part0796 : MoveTable := (.node moves1Part0780 moves1Part0795)
/-- Generated certificate helper. -/
noncomputable def moves1Part0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0799 : MoveTable := (.node moves1Part0797 moves1Part0798)
/-- Generated certificate helper. -/
noncomputable def moves1Part0800 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0802 : MoveTable := (.node moves1Part0800 moves1Part0801)
/-- Generated certificate helper. -/
noncomputable def moves1Part0803 : MoveTable := (.node moves1Part0799 moves1Part0802)
/-- Generated certificate helper. -/
noncomputable def moves1Part0804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0806 : MoveTable := (.node moves1Part0804 moves1Part0805)
/-- Generated certificate helper. -/
noncomputable def moves1Part0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0809 : MoveTable := (.node moves1Part0807 moves1Part0808)
/-- Generated certificate helper. -/
noncomputable def moves1Part0810 : MoveTable := (.node moves1Part0806 moves1Part0809)
/-- Generated certificate helper. -/
noncomputable def moves1Part0811 : MoveTable := (.node moves1Part0803 moves1Part0810)
/-- Generated certificate helper. -/
noncomputable def moves1Part0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0814 : MoveTable := (.node moves1Part0812 moves1Part0813)
/-- Generated certificate helper. -/
noncomputable def moves1Part0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0816 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0817 : MoveTable := (.node moves1Part0815 moves1Part0816)
/-- Generated certificate helper. -/
noncomputable def moves1Part0818 : MoveTable := (.node moves1Part0814 moves1Part0817)
/-- Generated certificate helper. -/
noncomputable def moves1Part0819 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0821 : MoveTable := (.node moves1Part0819 moves1Part0820)
/-- Generated certificate helper. -/
noncomputable def moves1Part0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0824 : MoveTable := (.node moves1Part0822 moves1Part0823)
/-- Generated certificate helper. -/
noncomputable def moves1Part0825 : MoveTable := (.node moves1Part0821 moves1Part0824)
/-- Generated certificate helper. -/
noncomputable def moves1Part0826 : MoveTable := (.node moves1Part0818 moves1Part0825)
/-- Generated certificate helper. -/
noncomputable def moves1Part0827 : MoveTable := (.node moves1Part0811 moves1Part0826)
/-- Generated certificate helper. -/
noncomputable def moves1Part0828 : MoveTable := (.node moves1Part0796 moves1Part0827)
/-- Generated certificate helper. -/
noncomputable def moves1Part0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x48805190cb8b8e16c9488326f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0830 : MoveTable := (.leaf (⟨10, 2,
    (3, 0, 0), ((-3, 0, -4), (0, 5, 0), (4, 0, -3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x191012a847901a64cdd08b16f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0831 : MoveTable := (.node moves1Part0829 moves1Part0830)
/-- Generated certificate helper. -/
noncomputable def moves1Part0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0,
    5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f, 0x128e0199612b0936a5d093e28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0833 : MoveTable := (.leaf (⟨3, 3, (3,
    0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0834 : MoveTable := (.node moves1Part0832 moves1Part0833)
/-- Generated certificate helper. -/
noncomputable def moves1Part0835 : MoveTable := (.node moves1Part0831 moves1Part0834)
/-- Generated certificate helper. -/
noncomputable def moves1Part0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0, 0x230118e3010a17b1686a5ca, 0x104c55a92894271690ef6006e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0837 : MoveTable := (.leaf (⟨3, 5,
    (0, 3, 0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd,
    0x5a548118259c6501b9803bda4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0838 : MoveTable := (.node moves1Part0836 moves1Part0837)
/-- Generated certificate helper. -/
noncomputable def moves1Part0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0841 : MoveTable := (.node moves1Part0839 moves1Part0840)
/-- Generated certificate helper. -/
noncomputable def moves1Part0842 : MoveTable := (.node moves1Part0838 moves1Part0841)
/-- Generated certificate helper. -/
noncomputable def moves1Part0843 : MoveTable := (.node moves1Part0835 moves1Part0842)
/-- Generated certificate helper. -/
noncomputable def moves1Part0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0846 : MoveTable := (.node moves1Part0844 moves1Part0845)
/-- Generated certificate helper. -/
noncomputable def moves1Part0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0848 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0849 : MoveTable := (.node moves1Part0847 moves1Part0848)
/-- Generated certificate helper. -/
noncomputable def moves1Part0850 : MoveTable := (.node moves1Part0846 moves1Part0849)
/-- Generated certificate helper. -/
noncomputable def moves1Part0851 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0853 : MoveTable := (.node moves1Part0851 moves1Part0852)
/-- Generated certificate helper. -/
noncomputable def moves1Part0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0856 : MoveTable := (.node moves1Part0854 moves1Part0855)
/-- Generated certificate helper. -/
noncomputable def moves1Part0857 : MoveTable := (.node moves1Part0853 moves1Part0856)
/-- Generated certificate helper. -/
noncomputable def moves1Part0858 : MoveTable := (.node moves1Part0850 moves1Part0857)
/-- Generated certificate helper. -/
noncomputable def moves1Part0859 : MoveTable := (.node moves1Part0843 moves1Part0858)
/-- Generated certificate helper. -/
noncomputable def moves1Part0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0862 : MoveTable := (.node moves1Part0860 moves1Part0861)
/-- Generated certificate helper. -/
noncomputable def moves1Part0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0864 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0865 : MoveTable := (.node moves1Part0863 moves1Part0864)
/-- Generated certificate helper. -/
noncomputable def moves1Part0866 : MoveTable := (.node moves1Part0862 moves1Part0865)
/-- Generated certificate helper. -/
noncomputable def moves1Part0867 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0869 : MoveTable := (.node moves1Part0867 moves1Part0868)
/-- Generated certificate helper. -/
noncomputable def moves1Part0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0872 : MoveTable := (.node moves1Part0870 moves1Part0871)
/-- Generated certificate helper. -/
noncomputable def moves1Part0873 : MoveTable := (.node moves1Part0869 moves1Part0872)
/-- Generated certificate helper. -/
noncomputable def moves1Part0874 : MoveTable := (.node moves1Part0866 moves1Part0873)
/-- Generated certificate helper. -/
noncomputable def moves1Part0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0877 : MoveTable := (.node moves1Part0875 moves1Part0876)
/-- Generated certificate helper. -/
noncomputable def moves1Part0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0879 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0880 : MoveTable := (.node moves1Part0878 moves1Part0879)
/-- Generated certificate helper. -/
noncomputable def moves1Part0881 : MoveTable := (.node moves1Part0877 moves1Part0880)
/-- Generated certificate helper. -/
noncomputable def moves1Part0882 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0884 : MoveTable := (.node moves1Part0882 moves1Part0883)
/-- Generated certificate helper. -/
noncomputable def moves1Part0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0887 : MoveTable := (.node moves1Part0885 moves1Part0886)
/-- Generated certificate helper. -/
noncomputable def moves1Part0888 : MoveTable := (.node moves1Part0884 moves1Part0887)
/-- Generated certificate helper. -/
noncomputable def moves1Part0889 : MoveTable := (.node moves1Part0881 moves1Part0888)
/-- Generated certificate helper. -/
noncomputable def moves1Part0890 : MoveTable := (.node moves1Part0874 moves1Part0889)
/-- Generated certificate helper. -/
noncomputable def moves1Part0891 : MoveTable := (.node moves1Part0859 moves1Part0890)
/-- Generated certificate helper. -/
noncomputable def moves1Part0892 : MoveTable := (.node moves1Part0828 moves1Part0891)
/-- Generated certificate helper. -/
noncomputable def moves1Part0893 : MoveTable := (.leaf (⟨8, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0894 : MoveTable := (.leaf (⟨10, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8, 0, 15)), 0xc6, 0x3855, 0,
    0x59a114b00e989e42c8e80a86d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0895 : MoveTable := (.node moves1Part0893 moves1Part0894)
/-- Generated certificate helper. -/
noncomputable def moves1Part0896 : MoveTable := (.leaf (⟨3, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8,
    0, 15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0897 : MoveTable := (.leaf (⟨4, 0, (9, 0, 0), ((-15, 8,
    0), (-8, -15, 0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x1b16d8cd42005d2425f0398a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0898 : MoveTable := (.node moves1Part0896 moves1Part0897)
/-- Generated certificate helper. -/
noncomputable def moves1Part0899 : MoveTable := (.node moves1Part0895 moves1Part0898)
/-- Generated certificate helper. -/
noncomputable def moves1Part0900 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x78da1348905880854d3171d85⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0901 : MoveTable := (.leaf (⟨4, 6, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (-12,
    -8, -9)), 0x27, 0x108e9, 0, 0x7b8a700a301a92162da834893⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0902 : MoveTable := (.node moves1Part0900 moves1Part0901)
/-- Generated certificate helper. -/
noncomputable def moves1Part0903 : MoveTable := (.leaf (⟨11, 5, (16, 0, 0),
    ((-1, 12, -12), (-12, 8, 9), (12, 9, 8)), 0xe4, 0x19115, 0, 0x29e726b00222926705e344171⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0904 : MoveTable := (.leaf (⟨3, 7, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9), (-12, -9, 8)), 0x1b, 0x86ac, 0,
    0x240d2685e34080b3c4b3629c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0905 : MoveTable := (.node moves1Part0903 moves1Part0904)
/-- Generated certificate helper. -/
noncomputable def moves1Part0906 : MoveTable := (.node moves1Part0902 moves1Part0905)
/-- Generated certificate helper. -/
noncomputable def moves1Part0907 : MoveTable := (.node moves1Part0899 moves1Part0906)
/-- Generated certificate helper. -/
noncomputable def moves1Part0908 : MoveTable := (.leaf (⟨11, 13, (2, 0, 0), ((9, -12,
    -8), (8, 12, -9), (12, 1, 12)), 0x36, 0x19aa0, 0, 0x7404d4b068902257854721a6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0909 : MoveTable := (.leaf (⟨3,
    9, (2, 0, 0), ((9, -12, 8), (-12, -1, 12), (8, 12, 9)), 0x6c, 0x1ab01, 0,
    0x53808648cf24c301346b29d31⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0910 : MoveTable := (.node moves1Part0908 moves1Part0909)
/-- Generated certificate helper. -/
noncomputable def moves1Part0911 : MoveTable := (.leaf (⟨0, 12, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12),
    (12, 12, 1)), 0x4b, 0x13305, 0, 0x9a1227ca23734245960c028c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0912 : MoveTable := (.leaf (⟨10, 9, (2, 0, 0), ((9,
    -8, 12), (-12, -12, 1), (8, -9, -12)), 0x2d, 0x1306c, 0, 0x33d920214e84c243ae2d488a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0913 : MoveTable := (.node moves1Part0911 moves1Part0912)
/-- Generated certificate helper. -/
noncomputable def moves1Part0914 : MoveTable := (.node moves1Part0910 moves1Part0913)
/-- Generated certificate helper. -/
noncomputable def moves1Part0915 : MoveTable := (.leaf (⟨5, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87,
    0x8953, 0, 0x8bd816a56719a13208aa74900⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0916 : MoveTable := (.leaf (⟨6, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12, -12, -1)), 0x1e, 0x8ae2, 0, 0x2a97024a2c199cd005277cc48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0917 : MoveTable := (.node moves1Part0915 moves1Part0916)
/-- Generated certificate helper. -/
noncomputable def moves1Part0918 : MoveTable := (.leaf (⟨5, 10,
    (2, 0, 0), ((9, 12, -8), (-8, 12, 9), (-12, 1, -12)), 0x9c, 0x10665, 0,
    0x511eb6966e90a278206148186⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0919 : MoveTable := (.leaf (⟨4, 9, (15, 0, 0), ((-9, -12, -8), (12,
    -1, -12), (-8,
    12, -9)), 0xc6, 0x13305, 0, 0x61a4f501c80c0934c4a71ac4d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0920 : MoveTable := (.node moves1Part0918 moves1Part0919)
/-- Generated certificate helper. -/
noncomputable def moves1Part0921 : MoveTable := (.node moves1Part0917 moves1Part0920)
/-- Generated certificate helper. -/
noncomputable def moves1Part0922 : MoveTable := (.node moves1Part0914 moves1Part0921)
/-- Generated certificate helper. -/
noncomputable def moves1Part0923 : MoveTable := (.node moves1Part0907 moves1Part0922)
/-- Generated certificate helper. -/
noncomputable def moves1Part0924 : MoveTable := (.leaf (⟨2, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4, 0x2c053, 0,
    0x635cf2982239060929709a131⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0925 : MoveTable := (.leaf (⟨3, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15,
    8)), 0x4e, 0x25650, 0, 0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0926 : MoveTable := (.node moves1Part0924 moves1Part0925)
/-- Generated certificate helper. -/
noncomputable def moves1Part0927 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0928 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0929 : MoveTable := (.node moves1Part0927 moves1Part0928)
/-- Generated certificate helper. -/
noncomputable def moves1Part0930 : MoveTable := (.node moves1Part0926 moves1Part0929)
/-- Generated certificate helper. -/
noncomputable def moves1Part0931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0933 : MoveTable := (.node moves1Part0931 moves1Part0932)
/-- Generated certificate helper. -/
noncomputable def moves1Part0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0936 : MoveTable := (.node moves1Part0934 moves1Part0935)
/-- Generated certificate helper. -/
noncomputable def moves1Part0937 : MoveTable := (.node moves1Part0933 moves1Part0936)
/-- Generated certificate helper. -/
noncomputable def moves1Part0938 : MoveTable := (.node moves1Part0930 moves1Part0937)
/-- Generated certificate helper. -/
noncomputable def moves1Part0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0940 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0941 : MoveTable := (.node moves1Part0939 moves1Part0940)
/-- Generated certificate helper. -/
noncomputable def moves1Part0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0944 : MoveTable := (.node moves1Part0942 moves1Part0943)
/-- Generated certificate helper. -/
noncomputable def moves1Part0945 : MoveTable := (.node moves1Part0941 moves1Part0944)
/-- Generated certificate helper. -/
noncomputable def moves1Part0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0948 : MoveTable := (.node moves1Part0946 moves1Part0947)
/-- Generated certificate helper. -/
noncomputable def moves1Part0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0951 : MoveTable := (.node moves1Part0949 moves1Part0950)
/-- Generated certificate helper. -/
noncomputable def moves1Part0952 : MoveTable := (.node moves1Part0948 moves1Part0951)
/-- Generated certificate helper. -/
noncomputable def moves1Part0953 : MoveTable := (.node moves1Part0945 moves1Part0952)
/-- Generated certificate helper. -/
noncomputable def moves1Part0954 : MoveTable := (.node moves1Part0938 moves1Part0953)
/-- Generated certificate helper. -/
noncomputable def moves1Part0955 : MoveTable := (.node moves1Part0923 moves1Part0954)
/-- Generated certificate helper. -/
noncomputable def moves1Part0956 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (18, -1, 6)), 0x8d,
    0x21a13, 0x8a880417a4ad80d67730c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0957 : MoveTable := (.leaf (⟨0, 7, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6),
    (-6, -6, -17)), 0x1b, 0x58ca, 0x1040c003635e6144ee5952a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0958 : MoveTable := (.node moves1Part0956 moves1Part0957)
/-- Generated certificate helper. -/
noncomputable def moves1Part0959 : MoveTable := (.leaf (⟨5, 1, (1, 0,
    0), ((1, -6, -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0x1c602e240a46a820457b587, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0960 : MoveTable := (.leaf (⟨4, 5, (18, 0, 0), ((-1, 6, -18), (-6, 17,
    6), (-18, -6, -1)), 0xe4, 0x210ea,
    0x8a788b1681215c0e3621c6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0961 : MoveTable := (.node moves1Part0959 moves1Part0960)
/-- Generated certificate helper. -/
noncomputable def moves1Part0962 : MoveTable := (.node moves1Part0958 moves1Part0961)
/-- Generated certificate helper. -/
noncomputable def moves1Part0963 : MoveTable := (.leaf (⟨11, 6, (1, 0, 0), ((1, 6, -18), (18,
    -6, -1), (-6, -17, -6)), 0x72, 0x2074a, 0xa90344e89c6c09a0f22968, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0964 : MoveTable := (.leaf (⟨3, 5, (1, 0,
    0), ((1, 6, 18), (6, 17, -6), (18, -6, 1)), 0x4e, 0xc4e8, 0x144485a02c5e238d70321cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0965 : MoveTable := (.node moves1Part0963 moves1Part0964)
/-- Generated certificate helper. -/
noncomputable def moves1Part0966 : MoveTable := (.leaf (⟨6, 0, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (-6, 6, 17)), 0x1b, 0x1d284,
    0x1e72a14b00e02492216b8cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0967 : MoveTable := (.leaf (⟨5, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (18,
    1, -6)), 0x8d, 0x2205d, 0xed519c8104712301079569, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0968 : MoveTable := (.node moves1Part0966 moves1Part0967)
/-- Generated certificate helper. -/
noncomputable def moves1Part0969 : MoveTable := (.node moves1Part0965 moves1Part0968)
/-- Generated certificate helper. -/
noncomputable def moves1Part0970 : MoveTable := (.node moves1Part0962 moves1Part0969)
/-- Generated certificate helper. -/
noncomputable def moves1Part0971 : MoveTable := (.leaf (⟨3, 8,
    (10, 0, 0), ((-17, 6, 6), (6, 18, -1), (6, -1, 18)), 0x27, 0x1ab01, 0xc5781a30a04a246076256e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0972 : MoveTable := (.leaf (⟨11, 10, (9, 0, 0), ((17, -6, 6), (6, 18,
    1), (-6, 1, 18)), 0x27, 0x108e9,
    0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0973 : MoveTable := (.node moves1Part0971 moves1Part0972)
/-- Generated certificate helper. -/
noncomputable def moves1Part0974 : MoveTable := (.leaf (⟨4, 9, (9, 0, 0), ((17, 6, -6), (-6, -1,
    -18),
    (6, -18, -1)), 0xe4, 0x19115, 0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0975 : MoveTable := (.leaf (⟨7, 8, (10, 0, 0), ((-17,
    -6, -6), (6, 1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0xa640d4013c2d3c6045b989, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0976 : MoveTable := (.node moves1Part0974 moves1Part0975)
/-- Generated certificate helper. -/
noncomputable def moves1Part0977 : MoveTable := (.node moves1Part0973 moves1Part0976)
/-- Generated certificate helper. -/
noncomputable def moves1Part0978 : MoveTable := (.leaf (⟨10, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2,
    0x11ac4, 0x22e011054c0cc789aa3ac23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0979 : MoveTable := (.leaf (⟨7, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10,
    -15), (-10, 15, -6)), 0x93, 0x11163, 0x2087b88351a275a582680a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0980 : MoveTable := (.node moves1Part0978 moves1Part0979)
/-- Generated certificate helper. -/
noncomputable def moves1Part0981 : MoveTable := (.leaf (⟨9, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163,
    0x22e2c08c01909129ed09c6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0982 : MoveTable := (.leaf (⟨10, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6,
    15, -10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0983 : MoveTable := (.node moves1Part0981 moves1Part0982)
/-- Generated certificate helper. -/
noncomputable def moves1Part0984 : MoveTable := (.node moves1Part0980 moves1Part0983)
/-- Generated certificate helper. -/
noncomputable def moves1Part0985 : MoveTable := (.node moves1Part0977 moves1Part0984)
/-- Generated certificate helper. -/
noncomputable def moves1Part0986 : MoveTable := (.node moves1Part0970 moves1Part0985)
/-- Generated certificate helper. -/
noncomputable def moves1Part0987 : MoveTable := (.leaf (⟨3, 16, (14, 0, 0), ((15, -10, 6), (-10,
    -6, 15), (6, 15, 10)), 0xe1, 0x18a54,
    0x190339716944743d400a464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0988 : MoveTable := (.leaf (⟨8, 15, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6), (6,
    10, -15)), 0x63, 0x18561, 0x1b16282733c905a40e41443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0989 : MoveTable := (.node moves1Part0987 moves1Part0988)
/-- Generated certificate helper. -/
noncomputable def moves1Part0990 : MoveTable := (.leaf (⟨11, 13, (14, 0, 0),
    ((15, -6, -10), (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0x1318196728dcf685481008c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0991 : MoveTable := (.leaf (⟨0, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15), (6, -15, -10)), 0xb4, 0x3855,
    0x170204ca8b1251b50f381c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0992 : MoveTable := (.node moves1Part0990 moves1Part0991)
/-- Generated certificate helper. -/
noncomputable def moves1Part0993 : MoveTable := (.node moves1Part0989 moves1Part0992)
/-- Generated certificate helper. -/
noncomputable def moves1Part0994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0996 : MoveTable := (.node moves1Part0994 moves1Part0995)
/-- Generated certificate helper. -/
noncomputable def moves1Part0997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part0999 : MoveTable := (.node moves1Part0997 moves1Part0998)
/-- Generated certificate helper. -/
noncomputable def moves1Part1000 : MoveTable := (.node moves1Part0996 moves1Part0999)
/-- Generated certificate helper. -/
noncomputable def moves1Part1001 : MoveTable := (.node moves1Part0993 moves1Part1000)
/-- Generated certificate helper. -/
noncomputable def moves1Part1002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1003 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1004 : MoveTable := (.node moves1Part1002 moves1Part1003)
/-- Generated certificate helper. -/
noncomputable def moves1Part1005 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1006 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1007 : MoveTable := (.node moves1Part1005 moves1Part1006)
/-- Generated certificate helper. -/
noncomputable def moves1Part1008 : MoveTable := (.node moves1Part1004 moves1Part1007)
/-- Generated certificate helper. -/
noncomputable def moves1Part1009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1011 : MoveTable := (.node moves1Part1009 moves1Part1010)
/-- Generated certificate helper. -/
noncomputable def moves1Part1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1014 : MoveTable := (.node moves1Part1012 moves1Part1013)
/-- Generated certificate helper. -/
noncomputable def moves1Part1015 : MoveTable := (.node moves1Part1011 moves1Part1014)
/-- Generated certificate helper. -/
noncomputable def moves1Part1016 : MoveTable := (.node moves1Part1008 moves1Part1015)
/-- Generated certificate helper. -/
noncomputable def moves1Part1017 : MoveTable := (.node moves1Part1001 moves1Part1016)
/-- Generated certificate helper. -/
noncomputable def moves1Part1018 : MoveTable := (.node moves1Part0986 moves1Part1017)
/-- Generated certificate helper. -/
noncomputable def moves1Part1019 : MoveTable := (.node moves1Part0955 moves1Part1018)
/-- Generated certificate helper. -/
noncomputable def moves1Part1020 : MoveTable := (.node moves1Part0892 moves1Part1019)
/-- Generated certificate helper. -/
noncomputable def moves1Part1021 : MoveTable := (.node moves1Part0765 moves1Part1020)
/-- Generated certificate helper. -/
noncomputable def moves1Part1022 : MoveTable := (.node moves1Part0510 moves1Part1021)
/-- Generated certificate helper. -/
noncomputable def moves1Part1023 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, -2,
    -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x795030442b53a0994d84688c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2,
    -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x448c72096c6a5538446f2b801⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1025 : MoveTable := (.node moves1Part1023 moves1Part1024)
/-- Generated certificate helper. -/
noncomputable def moves1Part1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x1118b920e66a93319600885ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0), ((1, 2,
    2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0x22c4c41a4754da9004ae1be11⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1028 : MoveTable := (.node moves1Part1026 moves1Part1027)
/-- Generated certificate helper. -/
noncomputable def moves1Part1029 : MoveTable := (.node moves1Part1025 moves1Part1028)
/-- Generated certificate helper. -/
noncomputable def moves1Part1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1032 : MoveTable := (.node moves1Part1030 moves1Part1031)
/-- Generated certificate helper. -/
noncomputable def moves1Part1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1035 : MoveTable := (.node moves1Part1033 moves1Part1034)
/-- Generated certificate helper. -/
noncomputable def moves1Part1036 : MoveTable := (.node moves1Part1032 moves1Part1035)
/-- Generated certificate helper. -/
noncomputable def moves1Part1037 : MoveTable := (.node moves1Part1029 moves1Part1036)
/-- Generated certificate helper. -/
noncomputable def moves1Part1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1039 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1040 : MoveTable := (.node moves1Part1038 moves1Part1039)
/-- Generated certificate helper. -/
noncomputable def moves1Part1041 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1043 : MoveTable := (.node moves1Part1041 moves1Part1042)
/-- Generated certificate helper. -/
noncomputable def moves1Part1044 : MoveTable := (.node moves1Part1040 moves1Part1043)
/-- Generated certificate helper. -/
noncomputable def moves1Part1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1047 : MoveTable := (.node moves1Part1045 moves1Part1046)
/-- Generated certificate helper. -/
noncomputable def moves1Part1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1050 : MoveTable := (.node moves1Part1048 moves1Part1049)
/-- Generated certificate helper. -/
noncomputable def moves1Part1051 : MoveTable := (.node moves1Part1047 moves1Part1050)
/-- Generated certificate helper. -/
noncomputable def moves1Part1052 : MoveTable := (.node moves1Part1044 moves1Part1051)
/-- Generated certificate helper. -/
noncomputable def moves1Part1053 : MoveTable := (.node moves1Part1037 moves1Part1052)
/-- Generated certificate helper. -/
noncomputable def moves1Part1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1056 : MoveTable := (.node moves1Part1054 moves1Part1055)
/-- Generated certificate helper. -/
noncomputable def moves1Part1057 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1059 : MoveTable := (.node moves1Part1057 moves1Part1058)
/-- Generated certificate helper. -/
noncomputable def moves1Part1060 : MoveTable := (.node moves1Part1056 moves1Part1059)
/-- Generated certificate helper. -/
noncomputable def moves1Part1061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1063 : MoveTable := (.node moves1Part1061 moves1Part1062)
/-- Generated certificate helper. -/
noncomputable def moves1Part1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1066 : MoveTable := (.node moves1Part1064 moves1Part1065)
/-- Generated certificate helper. -/
noncomputable def moves1Part1067 : MoveTable := (.node moves1Part1063 moves1Part1066)
/-- Generated certificate helper. -/
noncomputable def moves1Part1068 : MoveTable := (.node moves1Part1060 moves1Part1067)
/-- Generated certificate helper. -/
noncomputable def moves1Part1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1071 : MoveTable := (.node moves1Part1069 moves1Part1070)
/-- Generated certificate helper. -/
noncomputable def moves1Part1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1074 : MoveTable := (.node moves1Part1072 moves1Part1073)
/-- Generated certificate helper. -/
noncomputable def moves1Part1075 : MoveTable := (.node moves1Part1071 moves1Part1074)
/-- Generated certificate helper. -/
noncomputable def moves1Part1076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1078 : MoveTable := (.node moves1Part1076 moves1Part1077)
/-- Generated certificate helper. -/
noncomputable def moves1Part1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1081 : MoveTable := (.node moves1Part1079 moves1Part1080)
/-- Generated certificate helper. -/
noncomputable def moves1Part1082 : MoveTable := (.node moves1Part1078 moves1Part1081)
/-- Generated certificate helper. -/
noncomputable def moves1Part1083 : MoveTable := (.node moves1Part1075 moves1Part1082)
/-- Generated certificate helper. -/
noncomputable def moves1Part1084 : MoveTable := (.node moves1Part1068 moves1Part1083)
/-- Generated certificate helper. -/
noncomputable def moves1Part1085 : MoveTable := (.node moves1Part1053 moves1Part1084)
/-- Generated certificate helper. -/
noncomputable def moves1Part1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1087 : MoveTable := (.leaf (⟨0, 2,
    (2, 0, 0), ((3, 0, 4), (0, 5, 0), (-4, 0, 3)), 0x93, 0, 0xa76980e1a1647c5305082c,
    0x289471a08169a405be2c74133⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1088 : MoveTable := (.node moves1Part1086 moves1Part1087)
/-- Generated certificate helper. -/
noncomputable def moves1Part1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4,
    0, 3)), 0xc6, 0, 0xa722d03700cd8262f6044a, 0x3a84509103048cd9a60e645eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1090 : MoveTable := (.leaf (⟨8, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x3880a58c262166c93a2d425f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1091 : MoveTable := (.node moves1Part1089 moves1Part1090)
/-- Generated certificate helper. -/
noncomputable def moves1Part1092 : MoveTable := (.node moves1Part1088 moves1Part1091)
/-- Generated certificate helper. -/
noncomputable def moves1Part1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0, 0), (0, 4,
    -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x38c804292b639af9985191430⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x52d09088a694e113b1a3239e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1095 : MoveTable := (.node moves1Part1093 moves1Part1094)
/-- Generated certificate helper. -/
noncomputable def moves1Part1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1098 : MoveTable := (.node moves1Part1096 moves1Part1097)
/-- Generated certificate helper. -/
noncomputable def moves1Part1099 : MoveTable := (.node moves1Part1095 moves1Part1098)
/-- Generated certificate helper. -/
noncomputable def moves1Part1100 : MoveTable := (.node moves1Part1092 moves1Part1099)
/-- Generated certificate helper. -/
noncomputable def moves1Part1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1103 : MoveTable := (.node moves1Part1101 moves1Part1102)
/-- Generated certificate helper. -/
noncomputable def moves1Part1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1105 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1106 : MoveTable := (.node moves1Part1104 moves1Part1105)
/-- Generated certificate helper. -/
noncomputable def moves1Part1107 : MoveTable := (.node moves1Part1103 moves1Part1106)
/-- Generated certificate helper. -/
noncomputable def moves1Part1108 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1110 : MoveTable := (.node moves1Part1108 moves1Part1109)
/-- Generated certificate helper. -/
noncomputable def moves1Part1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1113 : MoveTable := (.node moves1Part1111 moves1Part1112)
/-- Generated certificate helper. -/
noncomputable def moves1Part1114 : MoveTable := (.node moves1Part1110 moves1Part1113)
/-- Generated certificate helper. -/
noncomputable def moves1Part1115 : MoveTable := (.node moves1Part1107 moves1Part1114)
/-- Generated certificate helper. -/
noncomputable def moves1Part1116 : MoveTable := (.node moves1Part1100 moves1Part1115)
/-- Generated certificate helper. -/
noncomputable def moves1Part1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1119 : MoveTable := (.node moves1Part1117 moves1Part1118)
/-- Generated certificate helper. -/
noncomputable def moves1Part1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1121 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1122 : MoveTable := (.node moves1Part1120 moves1Part1121)
/-- Generated certificate helper. -/
noncomputable def moves1Part1123 : MoveTable := (.node moves1Part1119 moves1Part1122)
/-- Generated certificate helper. -/
noncomputable def moves1Part1124 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1126 : MoveTable := (.node moves1Part1124 moves1Part1125)
/-- Generated certificate helper. -/
noncomputable def moves1Part1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1129 : MoveTable := (.node moves1Part1127 moves1Part1128)
/-- Generated certificate helper. -/
noncomputable def moves1Part1130 : MoveTable := (.node moves1Part1126 moves1Part1129)
/-- Generated certificate helper. -/
noncomputable def moves1Part1131 : MoveTable := (.node moves1Part1123 moves1Part1130)
/-- Generated certificate helper. -/
noncomputable def moves1Part1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1134 : MoveTable := (.node moves1Part1132 moves1Part1133)
/-- Generated certificate helper. -/
noncomputable def moves1Part1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1137 : MoveTable := (.node moves1Part1135 moves1Part1136)
/-- Generated certificate helper. -/
noncomputable def moves1Part1138 : MoveTable := (.node moves1Part1134 moves1Part1137)
/-- Generated certificate helper. -/
noncomputable def moves1Part1139 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1141 : MoveTable := (.node moves1Part1139 moves1Part1140)
/-- Generated certificate helper. -/
noncomputable def moves1Part1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1144 : MoveTable := (.node moves1Part1142 moves1Part1143)
/-- Generated certificate helper. -/
noncomputable def moves1Part1145 : MoveTable := (.node moves1Part1141 moves1Part1144)
/-- Generated certificate helper. -/
noncomputable def moves1Part1146 : MoveTable := (.node moves1Part1138 moves1Part1145)
/-- Generated certificate helper. -/
noncomputable def moves1Part1147 : MoveTable := (.node moves1Part1131 moves1Part1146)
/-- Generated certificate helper. -/
noncomputable def moves1Part1148 : MoveTable := (.node moves1Part1116 moves1Part1147)
/-- Generated certificate helper. -/
noncomputable def moves1Part1149 : MoveTable := (.node moves1Part1085 moves1Part1148)
/-- Generated certificate helper. -/
noncomputable def moves1Part1150 : MoveTable := (.leaf (⟨3, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1151 : MoveTable := (.leaf (⟨6,
    0, (8, 0, 0), ((15, 0, 8), (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0,
    0x50a335b46c905c0340892a0ef⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1152 : MoveTable := (.node moves1Part1150 moves1Part1151)
/-- Generated certificate helper. -/
noncomputable def moves1Part1153 : MoveTable := (.leaf (⟨9, 1, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0),
    (-8, 0, -15)), 0x39, 0x1888d, 0, 0x7300989a0b14c8f91507505a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1154 : MoveTable := (.leaf (⟨1, 2, (8, 0, 0),
    ((15, -8, 0), (0, 0, 17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0xc9137b54728e0c5a62e11006⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1155 : MoveTable := (.node moves1Part1153 moves1Part1154)
/-- Generated certificate helper. -/
noncomputable def moves1Part1156 : MoveTable := (.node moves1Part1152 moves1Part1155)
/-- Generated certificate helper. -/
noncomputable def moves1Part1157 : MoveTable := (.leaf (⟨7, 5, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (-12, 9, -8)), 0x4e,
    0xbb10, 0, 0x681822ccf24988a5c51078dc1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1158 : MoveTable := (.leaf (⟨4, 5, (16, 0, 0), ((-1, -12, 12), (-12,
    9,
    8), (12, 8, 9)), 0xd8, 0xb82a, 0, 0x6344039653225467a1cb0c470⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1159 : MoveTable := (.node moves1Part1157 moves1Part1158)
/-- Generated certificate helper. -/
noncomputable def moves1Part1160 : MoveTable := (.leaf (⟨3, 5, (16,
    0, 0), ((-1, 12, -12), (-12, -9, -8), (12, -8, -9)), 0x27, 0xb544, 0,
    0x9ac9c8a73292480e215b90f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1161 : MoveTable := (.leaf (⟨10, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8,
    9)), 0xd8, 0x1a225, 0, 0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1162 : MoveTable := (.node moves1Part1160 moves1Part1161)
/-- Generated certificate helper. -/
noncomputable def moves1Part1163 : MoveTable := (.node moves1Part1159 moves1Part1162)
/-- Generated certificate helper. -/
noncomputable def moves1Part1164 : MoveTable := (.node moves1Part1156 moves1Part1163)
/-- Generated certificate helper. -/
noncomputable def moves1Part1165 : MoveTable := (.leaf (⟨7, 14,
    (2, 0, 0), ((9, -12, -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1166 : MoveTable := (.leaf (⟨3, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12), (-8,
    -12, -9)), 0xc6, 0x2959, 0, 0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1167 : MoveTable := (.node moves1Part1165 moves1Part1166)
/-- Generated certificate helper. -/
noncomputable def moves1Part1168 : MoveTable := (.leaf (⟨2, 13, (2, 0, 0),
    ((9, -8, -12), (8, -9, 12), (12, 12, 1)), 0x1e, 0xb544, 0, 0x62503839a294405511f30ace6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1169 : MoveTable := (.leaf (⟨10, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0,
    0x4e0d3291163ce20a5d259065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1170 : MoveTable := (.node moves1Part1168 moves1Part1169)
/-- Generated certificate helper. -/
noncomputable def moves1Part1171 : MoveTable := (.node moves1Part1167 moves1Part1170)
/-- Generated certificate helper. -/
noncomputable def moves1Part1172 : MoveTable := (.leaf (⟨0, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87, 0x8953, 0, 0x8bd816a56719a13208aa74900⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1173 : MoveTable := (.leaf (⟨10, 11, (2, 0,
    0), ((9, 8, 12), (-8, -9, 12), (12, -12, -1)), 0x1e, 0x8ae2, 0,
    0x2a97024a2c199cd005277cc48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1174 : MoveTable := (.node moves1Part1172 moves1Part1173)
/-- Generated certificate helper. -/
noncomputable def moves1Part1175 : MoveTable := (.leaf (⟨9, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1,
    -12), (8, -12, -9)), 0xc6, 0x14e5, 0, 0x59da96062f99a0392802411c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1176 : MoveTable := (.leaf (⟨7, 13, (2, 0,
    0), ((9, 12, 8), (8, -12, 9), (12, -1, -12)), 0x9c, 0x19115, 0,
    0x68a0e40d892c4125ccc43a82f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1177 : MoveTable := (.node moves1Part1175 moves1Part1176)
/-- Generated certificate helper. -/
noncomputable def moves1Part1178 : MoveTable := (.node moves1Part1174 moves1Part1177)
/-- Generated certificate helper. -/
noncomputable def moves1Part1179 : MoveTable := (.node moves1Part1171 moves1Part1178)
/-- Generated certificate helper. -/
noncomputable def moves1Part1180 : MoveTable := (.node moves1Part1164 moves1Part1179)
/-- Generated certificate helper. -/
noncomputable def moves1Part1181 : MoveTable := (.leaf (⟨5, 17, (0, 2, 0),
    ((17, 0, 0), (0, -8, 15), (0, -15, -8)), 0x1b, 0x2c688, 0, 0x7b9ac104c500c878a51382d52⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1182 : MoveTable := (.leaf (⟨4, 17, (0, 9, 0), ((17, 0, 0), (0, -15,
    8), (0, 8, 15)), 0xd8, 0x2521a, 0,
    0x314416b1ee38c805ce4954608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1183 : MoveTable := (.node moves1Part1181 moves1Part1182)
/-- Generated certificate helper. -/
noncomputable def moves1Part1184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1185 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1186 : MoveTable := (.node moves1Part1184 moves1Part1185)
/-- Generated certificate helper. -/
noncomputable def moves1Part1187 : MoveTable := (.node moves1Part1183 moves1Part1186)
/-- Generated certificate helper. -/
noncomputable def moves1Part1188 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1190 : MoveTable := (.node moves1Part1188 moves1Part1189)
/-- Generated certificate helper. -/
noncomputable def moves1Part1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1193 : MoveTable := (.node moves1Part1191 moves1Part1192)
/-- Generated certificate helper. -/
noncomputable def moves1Part1194 : MoveTable := (.node moves1Part1190 moves1Part1193)
/-- Generated certificate helper. -/
noncomputable def moves1Part1195 : MoveTable := (.node moves1Part1187 moves1Part1194)
/-- Generated certificate helper. -/
noncomputable def moves1Part1196 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1198 : MoveTable := (.node moves1Part1196 moves1Part1197)
/-- Generated certificate helper. -/
noncomputable def moves1Part1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1201 : MoveTable := (.node moves1Part1199 moves1Part1200)
/-- Generated certificate helper. -/
noncomputable def moves1Part1202 : MoveTable := (.node moves1Part1198 moves1Part1201)
/-- Generated certificate helper. -/
noncomputable def moves1Part1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1205 : MoveTable := (.node moves1Part1203 moves1Part1204)
/-- Generated certificate helper. -/
noncomputable def moves1Part1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1208 : MoveTable := (.node moves1Part1206 moves1Part1207)
/-- Generated certificate helper. -/
noncomputable def moves1Part1209 : MoveTable := (.node moves1Part1205 moves1Part1208)
/-- Generated certificate helper. -/
noncomputable def moves1Part1210 : MoveTable := (.node moves1Part1202 moves1Part1209)
/-- Generated certificate helper. -/
noncomputable def moves1Part1211 : MoveTable := (.node moves1Part1195 moves1Part1210)
/-- Generated certificate helper. -/
noncomputable def moves1Part1212 : MoveTable := (.node moves1Part1180 moves1Part1211)
/-- Generated certificate helper. -/
noncomputable def moves1Part1213 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((-1, 18, 6), (6, 6,
    -17), (-18, 1, -6)), 0x27, 0x298d0,
    0xcc80c414bceb881a54288e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1214 : MoveTable := (.leaf (⟨2, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (-6, -6,
    -17)), 0x4e, 0x4ad1, 0x125144036b1c70c0cf5110b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1215 : MoveTable := (.node moves1Part1213 moves1Part1214)
/-- Generated certificate helper. -/
noncomputable def moves1Part1216 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((-1,
    6, 18), (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0x1a70a2261a84e830045a5e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1217 : MoveTable := (.leaf (⟨7,
    6, (1, 0, 0), ((1, -6, 18), (18, 6, 1), (-6, 17, 6)), 0x8d, 0x2046b, 0xa960cf1709a07c0c142d44,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1218 : MoveTable := (.node moves1Part1216 moves1Part1217)
/-- Generated certificate helper. -/
noncomputable def moves1Part1219 : MoveTable := (.node moves1Part1215 moves1Part1218)
/-- Generated certificate helper. -/
noncomputable def moves1Part1220 : MoveTable := (.leaf (⟨7, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)),
    0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1221 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((-1, -6, -18), (6,
    17, -6), (-18, 6, -1)), 0xe4, 0xd423, 0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1222 : MoveTable := (.node moves1Part1220 moves1Part1221)
/-- Generated certificate helper. -/
noncomputable def moves1Part1223 : MoveTable := (.leaf (⟨10, 0,
    (1, 0, 0), ((1, 18, -6), (-18, -1, -6), (-6, 6, 17)), 0x1b, 0x1d284,
    0x1e72a14b00e02492216b8cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1224 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (18,
    1, -6)), 0x8d, 0x2205d, 0xed519c8104712301079569, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1225 : MoveTable := (.node moves1Part1223 moves1Part1224)
/-- Generated certificate helper. -/
noncomputable def moves1Part1226 : MoveTable := (.node moves1Part1222 moves1Part1225)
/-- Generated certificate helper. -/
noncomputable def moves1Part1227 : MoveTable := (.node moves1Part1219 moves1Part1226)
/-- Generated certificate helper. -/
noncomputable def moves1Part1228 : MoveTable := (.leaf (⟨10,
    11, (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953,
    0xc5509011b40f3c22472d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1229 : MoveTable := (.leaf (⟨3, 10, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (-6,
    -18, -1)), 0xe4, 0x2a63, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1230 : MoveTable := (.node moves1Part1228 moves1Part1229)
/-- Generated certificate helper. -/
noncomputable def moves1Part1231 : MoveTable := (.leaf (⟨4, 10, (9, 0, 0),
    ((17, 6, -6), (6, 1, 18), (-6, 18, 1)), 0x1b, 0x270d, 0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1232 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (6, 1, -18)), 0x72, 0x22ec,
    0x87609c102c692c606435ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1233 : MoveTable := (.node moves1Part1231 moves1Part1232)
/-- Generated certificate helper. -/
noncomputable def moves1Part1234 : MoveTable := (.node moves1Part1230 moves1Part1233)
/-- Generated certificate helper. -/
noncomputable def moves1Part1235 : MoveTable := (.leaf (⟨7, 12, (5, 0, 0), ((-15, -10, -6),
    (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0x22a115676c08860dc933c01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1236 : MoveTable := (.leaf (⟨10, 17,
    (14, 0, 0), ((15, 6, -10), (6, 10, 15), (10, -15, 6)), 0x93, 0x11163,
    0x2087b88351a275a582680a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1237 : MoveTable := (.node moves1Part1235 moves1Part1236)
/-- Generated certificate helper. -/
noncomputable def moves1Part1238 : MoveTable := (.leaf (⟨6, 19, (5, 0, 0), ((-15, 6, -10), (-10,
    -15,
    6), (6, -10, -15)), 0x9c, 0x1832a, 0x20b344890954c1a1af01c4e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1239 : MoveTable := (.leaf (⟨11, 15, (14, 0,
    0), ((15, -10, -6), (-10, -6, -15), (-6, -15, 10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1240 : MoveTable := (.node moves1Part1238 moves1Part1239)
/-- Generated certificate helper. -/
noncomputable def moves1Part1241 : MoveTable := (.node moves1Part1237 moves1Part1240)
/-- Generated certificate helper. -/
noncomputable def moves1Part1242 : MoveTable := (.node moves1Part1234 moves1Part1241)
/-- Generated certificate helper. -/
noncomputable def moves1Part1243 : MoveTable := (.node moves1Part1227 moves1Part1242)
/-- Generated certificate helper. -/
noncomputable def moves1Part1244 : MoveTable := (.leaf (⟨1, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15),
    (-6, -15, -10)), 0xe1, 0x18a54, 0x190339716944743d400a464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1245 : MoveTable := (.leaf (⟨9, 15, (14, 0, 0),
    ((15, 6, 10), (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0x1b16282733c905a40e41443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1246 : MoveTable := (.node moves1Part1244 moves1Part1245)
/-- Generated certificate helper. -/
noncomputable def moves1Part1247 : MoveTable := (.leaf (⟨5, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b,
    0x1d18158430128509af08ceb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1248 : MoveTable := (.leaf (⟨4, 19, (14, 0, 0), ((15, 10, -6), (10,
    -6, 15), (-6,
    15, 10)), 0xb4, 0x3855, 0x170204ca8b1251b50f381c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1249 : MoveTable := (.node moves1Part1247 moves1Part1248)
/-- Generated certificate helper. -/
noncomputable def moves1Part1250 : MoveTable := (.node moves1Part1246 moves1Part1249)
/-- Generated certificate helper. -/
noncomputable def moves1Part1251 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1252 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1253 : MoveTable := (.node moves1Part1251 moves1Part1252)
/-- Generated certificate helper. -/
noncomputable def moves1Part1254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1255 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1256 : MoveTable := (.node moves1Part1254 moves1Part1255)
/-- Generated certificate helper. -/
noncomputable def moves1Part1257 : MoveTable := (.node moves1Part1253 moves1Part1256)
/-- Generated certificate helper. -/
noncomputable def moves1Part1258 : MoveTable := (.node moves1Part1250 moves1Part1257)
/-- Generated certificate helper. -/
noncomputable def moves1Part1259 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1261 : MoveTable := (.node moves1Part1259 moves1Part1260)
/-- Generated certificate helper. -/
noncomputable def moves1Part1262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1263 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1264 : MoveTable := (.node moves1Part1262 moves1Part1263)
/-- Generated certificate helper. -/
noncomputable def moves1Part1265 : MoveTable := (.node moves1Part1261 moves1Part1264)
/-- Generated certificate helper. -/
noncomputable def moves1Part1266 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1268 : MoveTable := (.node moves1Part1266 moves1Part1267)
/-- Generated certificate helper. -/
noncomputable def moves1Part1269 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1271 : MoveTable := (.node moves1Part1269 moves1Part1270)
/-- Generated certificate helper. -/
noncomputable def moves1Part1272 : MoveTable := (.node moves1Part1268 moves1Part1271)
/-- Generated certificate helper. -/
noncomputable def moves1Part1273 : MoveTable := (.node moves1Part1265 moves1Part1272)
/-- Generated certificate helper. -/
noncomputable def moves1Part1274 : MoveTable := (.node moves1Part1258 moves1Part1273)
/-- Generated certificate helper. -/
noncomputable def moves1Part1275 : MoveTable := (.node moves1Part1243 moves1Part1274)
/-- Generated certificate helper. -/
noncomputable def moves1Part1276 : MoveTable := (.node moves1Part1212 moves1Part1275)
/-- Generated certificate helper. -/
noncomputable def moves1Part1277 : MoveTable := (.node moves1Part1149 moves1Part1276)
/-- Generated certificate helper. -/
noncomputable def moves1Part1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1,
    -2, -2), (2, 2, -1), (2, -1, 2)), 0, 0x1306c, 0x1cb0b4107a62c38864520a6,
    0x68540240495be489c5c7618a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1279 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2,
    -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x448c72096c6a5538446f2b801⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1280 : MoveTable := (.node moves1Part1278 moves1Part1279)
/-- Generated certificate helper. -/
noncomputable def moves1Part1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x1118b920e66a93319600885ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2,
    -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1283 : MoveTable := (.node moves1Part1281 moves1Part1282)
/-- Generated certificate helper. -/
noncomputable def moves1Part1284 : MoveTable := (.node moves1Part1280 moves1Part1283)
/-- Generated certificate helper. -/
noncomputable def moves1Part1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1287 : MoveTable := (.node moves1Part1285 moves1Part1286)
/-- Generated certificate helper. -/
noncomputable def moves1Part1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1290 : MoveTable := (.node moves1Part1288 moves1Part1289)
/-- Generated certificate helper. -/
noncomputable def moves1Part1291 : MoveTable := (.node moves1Part1287 moves1Part1290)
/-- Generated certificate helper. -/
noncomputable def moves1Part1292 : MoveTable := (.node moves1Part1284 moves1Part1291)
/-- Generated certificate helper. -/
noncomputable def moves1Part1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1294 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1295 : MoveTable := (.node moves1Part1293 moves1Part1294)
/-- Generated certificate helper. -/
noncomputable def moves1Part1296 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1298 : MoveTable := (.node moves1Part1296 moves1Part1297)
/-- Generated certificate helper. -/
noncomputable def moves1Part1299 : MoveTable := (.node moves1Part1295 moves1Part1298)
/-- Generated certificate helper. -/
noncomputable def moves1Part1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1302 : MoveTable := (.node moves1Part1300 moves1Part1301)
/-- Generated certificate helper. -/
noncomputable def moves1Part1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1305 : MoveTable := (.node moves1Part1303 moves1Part1304)
/-- Generated certificate helper. -/
noncomputable def moves1Part1306 : MoveTable := (.node moves1Part1302 moves1Part1305)
/-- Generated certificate helper. -/
noncomputable def moves1Part1307 : MoveTable := (.node moves1Part1299 moves1Part1306)
/-- Generated certificate helper. -/
noncomputable def moves1Part1308 : MoveTable := (.node moves1Part1292 moves1Part1307)
/-- Generated certificate helper. -/
noncomputable def moves1Part1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1311 : MoveTable := (.node moves1Part1309 moves1Part1310)
/-- Generated certificate helper. -/
noncomputable def moves1Part1312 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1314 : MoveTable := (.node moves1Part1312 moves1Part1313)
/-- Generated certificate helper. -/
noncomputable def moves1Part1315 : MoveTable := (.node moves1Part1311 moves1Part1314)
/-- Generated certificate helper. -/
noncomputable def moves1Part1316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1318 : MoveTable := (.node moves1Part1316 moves1Part1317)
/-- Generated certificate helper. -/
noncomputable def moves1Part1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1321 : MoveTable := (.node moves1Part1319 moves1Part1320)
/-- Generated certificate helper. -/
noncomputable def moves1Part1322 : MoveTable := (.node moves1Part1318 moves1Part1321)
/-- Generated certificate helper. -/
noncomputable def moves1Part1323 : MoveTable := (.node moves1Part1315 moves1Part1322)
/-- Generated certificate helper. -/
noncomputable def moves1Part1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1326 : MoveTable := (.node moves1Part1324 moves1Part1325)
/-- Generated certificate helper. -/
noncomputable def moves1Part1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1329 : MoveTable := (.node moves1Part1327 moves1Part1328)
/-- Generated certificate helper. -/
noncomputable def moves1Part1330 : MoveTable := (.node moves1Part1326 moves1Part1329)
/-- Generated certificate helper. -/
noncomputable def moves1Part1331 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1333 : MoveTable := (.node moves1Part1331 moves1Part1332)
/-- Generated certificate helper. -/
noncomputable def moves1Part1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1336 : MoveTable := (.node moves1Part1334 moves1Part1335)
/-- Generated certificate helper. -/
noncomputable def moves1Part1337 : MoveTable := (.node moves1Part1333 moves1Part1336)
/-- Generated certificate helper. -/
noncomputable def moves1Part1338 : MoveTable := (.node moves1Part1330 moves1Part1337)
/-- Generated certificate helper. -/
noncomputable def moves1Part1339 : MoveTable := (.node moves1Part1323 moves1Part1338)
/-- Generated certificate helper. -/
noncomputable def moves1Part1340 : MoveTable := (.node moves1Part1308 moves1Part1339)
/-- Generated certificate helper. -/
noncomputable def moves1Part1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1342 : MoveTable := (.leaf (⟨7, 0,
    (2, 0, 0), ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f,
    0x9963028e2616644b60e7c911⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1343 : MoveTable := (.node moves1Part1341 moves1Part1342)
/-- Generated certificate helper. -/
noncomputable def moves1Part1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0,
    5, 0)), 0x63, 0, 0x8532182684e982a2b78c0e, 0x1acc111d4024cac8a24f741a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1345 : MoveTable := (.leaf (⟨10, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x3880a58c262166c93a2d425f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1346 : MoveTable := (.node moves1Part1344 moves1Part1345)
/-- Generated certificate helper. -/
noncomputable def moves1Part1347 : MoveTable := (.node moves1Part1343 moves1Part1346)
/-- Generated certificate helper. -/
noncomputable def moves1Part1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0, 0), (0, 4,
    -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x38c804292b639af9985191430⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec,
    0x5216919c04635cf14a6134225⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1350 : MoveTable := (.node moves1Part1348 moves1Part1349)
/-- Generated certificate helper. -/
noncomputable def moves1Part1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1353 : MoveTable := (.node moves1Part1351 moves1Part1352)
/-- Generated certificate helper. -/
noncomputable def moves1Part1354 : MoveTable := (.node moves1Part1350 moves1Part1353)
/-- Generated certificate helper. -/
noncomputable def moves1Part1355 : MoveTable := (.node moves1Part1347 moves1Part1354)
/-- Generated certificate helper. -/
noncomputable def moves1Part1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1358 : MoveTable := (.node moves1Part1356 moves1Part1357)
/-- Generated certificate helper. -/
noncomputable def moves1Part1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1360 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1361 : MoveTable := (.node moves1Part1359 moves1Part1360)
/-- Generated certificate helper. -/
noncomputable def moves1Part1362 : MoveTable := (.node moves1Part1358 moves1Part1361)
/-- Generated certificate helper. -/
noncomputable def moves1Part1363 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1365 : MoveTable := (.node moves1Part1363 moves1Part1364)
/-- Generated certificate helper. -/
noncomputable def moves1Part1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1368 : MoveTable := (.node moves1Part1366 moves1Part1367)
/-- Generated certificate helper. -/
noncomputable def moves1Part1369 : MoveTable := (.node moves1Part1365 moves1Part1368)
/-- Generated certificate helper. -/
noncomputable def moves1Part1370 : MoveTable := (.node moves1Part1362 moves1Part1369)
/-- Generated certificate helper. -/
noncomputable def moves1Part1371 : MoveTable := (.node moves1Part1355 moves1Part1370)
/-- Generated certificate helper. -/
noncomputable def moves1Part1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1374 : MoveTable := (.node moves1Part1372 moves1Part1373)
/-- Generated certificate helper. -/
noncomputable def moves1Part1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1376 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1377 : MoveTable := (.node moves1Part1375 moves1Part1376)
/-- Generated certificate helper. -/
noncomputable def moves1Part1378 : MoveTable := (.node moves1Part1374 moves1Part1377)
/-- Generated certificate helper. -/
noncomputable def moves1Part1379 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1381 : MoveTable := (.node moves1Part1379 moves1Part1380)
/-- Generated certificate helper. -/
noncomputable def moves1Part1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1384 : MoveTable := (.node moves1Part1382 moves1Part1383)
/-- Generated certificate helper. -/
noncomputable def moves1Part1385 : MoveTable := (.node moves1Part1381 moves1Part1384)
/-- Generated certificate helper. -/
noncomputable def moves1Part1386 : MoveTable := (.node moves1Part1378 moves1Part1385)
/-- Generated certificate helper. -/
noncomputable def moves1Part1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1389 : MoveTable := (.node moves1Part1387 moves1Part1388)
/-- Generated certificate helper. -/
noncomputable def moves1Part1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1391 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1392 : MoveTable := (.node moves1Part1390 moves1Part1391)
/-- Generated certificate helper. -/
noncomputable def moves1Part1393 : MoveTable := (.node moves1Part1389 moves1Part1392)
/-- Generated certificate helper. -/
noncomputable def moves1Part1394 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1396 : MoveTable := (.node moves1Part1394 moves1Part1395)
/-- Generated certificate helper. -/
noncomputable def moves1Part1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1399 : MoveTable := (.node moves1Part1397 moves1Part1398)
/-- Generated certificate helper. -/
noncomputable def moves1Part1400 : MoveTable := (.node moves1Part1396 moves1Part1399)
/-- Generated certificate helper. -/
noncomputable def moves1Part1401 : MoveTable := (.node moves1Part1393 moves1Part1400)
/-- Generated certificate helper. -/
noncomputable def moves1Part1402 : MoveTable := (.node moves1Part1386 moves1Part1401)
/-- Generated certificate helper. -/
noncomputable def moves1Part1403 : MoveTable := (.node moves1Part1371 moves1Part1402)
/-- Generated certificate helper. -/
noncomputable def moves1Part1404 : MoveTable := (.node moves1Part1340 moves1Part1403)
/-- Generated certificate helper. -/
noncomputable def moves1Part1405 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1406 : MoveTable := (.leaf (⟨7,
    3, (9, 0, 0), ((-15, 0, -8), (8, 0, -15), (0, 17, 0)), 0x63, 0xa8c5, 0,
    0x496504388f899a70cc6a12c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1407 : MoveTable := (.node moves1Part1405 moves1Part1406)
/-- Generated certificate helper. -/
noncomputable def moves1Part1408 : MoveTable := (.leaf (⟨5, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15),
    (0, 17, 0)), 0xc9, 0xaa1c, 0, 0x848a9791c83b4d16016250e61⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1409 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((15,
    -8, 0), (0, 0, 17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0xc9137b54728e0c5a62e11006⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1410 : MoveTable := (.node moves1Part1408 moves1Part1409)
/-- Generated certificate helper. -/
noncomputable def moves1Part1411 : MoveTable := (.node moves1Part1407 moves1Part1410)
/-- Generated certificate helper. -/
noncomputable def moves1Part1412 : MoveTable := (.leaf (⟨5, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x88663230ce41cab5352f80a40⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1413 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (-12, -8,
    -9)), 0x72, 0x8ae2, 0, 0x8488608daf12d009aa293b8ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1414 : MoveTable := (.node moves1Part1412 moves1Part1413)
/-- Generated certificate helper. -/
noncomputable def moves1Part1415 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1,
    -12, 12), (-12, 8, 9), (-12, -9, -8)), 0x4e, 0x1754, 0, 0x185ed940c41216089e655312e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1416 : MoveTable := (.leaf (⟨11, 7, (16, 0, 0), ((-1, 12, 12), (12,
    -8, 9), (12, 9, -8)), 0x1b, 0x86ac, 0,
    0x240d2685e34080b3c4b3629c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1417 : MoveTable := (.node moves1Part1415 moves1Part1416)
/-- Generated certificate helper. -/
noncomputable def moves1Part1418 : MoveTable := (.node moves1Part1414 moves1Part1417)
/-- Generated certificate helper. -/
noncomputable def moves1Part1419 : MoveTable := (.node moves1Part1411 moves1Part1418)
/-- Generated certificate helper. -/
noncomputable def moves1Part1420 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -12,
    -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0, 0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1421 : MoveTable := (.leaf (⟨8,
    12, (15, 0, 0), ((-9, 12, -8), (-8, -12, -9), (12, 1, -12)), 0x9c, 0x13948, 0,
    0x4cc488bc720b88d040cb3954c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1422 : MoveTable := (.node moves1Part1420 moves1Part1421)
/-- Generated certificate helper. -/
noncomputable def moves1Part1423 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -8, -12), (12, 12,
    1),
    (-8, 9, -12)), 0x78, 0x1754, 0, 0x6ad278b1e184c66401d22a882⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1424 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0),
    ((-9, 8, -12), (-8, 9, 12), (12, 12, -1)), 0x1e, 0x1a225, 0, 0x1ca2f121336b8812ad90500e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1425 : MoveTable := (.node moves1Part1423 moves1Part1424)
/-- Generated certificate helper. -/
noncomputable def moves1Part1426 : MoveTable := (.node moves1Part1422 moves1Part1425)
/-- Generated certificate helper. -/
noncomputable def moves1Part1427 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, -8, 12), (-8,
    -9, -12), (12, -12, 1)), 0xb4,
    0x1ab01, 0, 0x7c6439a502091cd31c0a83165⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1428 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (-12, 12, 1)), 0xe1, 0x13a21, 0, 0x125131c64f205ae39940640ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1429 : MoveTable := (.node moves1Part1427 moves1Part1428)
/-- Generated certificate helper. -/
noncomputable def moves1Part1430 : MoveTable := (.leaf (⟨3, 12,
    (15, 0, 0), ((-9, -12, 8), (-8, 12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x40a6990df1691c1628a759a00⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1431 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (-12, 1,
    12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1432 : MoveTable := (.node moves1Part1430 moves1Part1431)
/-- Generated certificate helper. -/
noncomputable def moves1Part1433 : MoveTable := (.node moves1Part1429 moves1Part1432)
/-- Generated certificate helper. -/
noncomputable def moves1Part1434 : MoveTable := (.node moves1Part1426 moves1Part1433)
/-- Generated certificate helper. -/
noncomputable def moves1Part1435 : MoveTable := (.node moves1Part1419 moves1Part1434)
/-- Generated certificate helper. -/
noncomputable def moves1Part1436 : MoveTable := (.leaf (⟨4, 16, (0, 9, 0), ((17, 0, 0), (0, -15,
    -8), (0, -8, 15)), 0x27, 0x254c1, 0,
    0x94e1101067118256290e6ad2f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1437 : MoveTable := (.leaf (⟨4, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, 15,
    -8)), 0x1b, 0x2c688, 0, 0x200e39ca30104c54358953dcb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1438 : MoveTable := (.node moves1Part1436 moves1Part1437)
/-- Generated certificate helper. -/
noncomputable def moves1Part1439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1440 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1441 : MoveTable := (.node moves1Part1439 moves1Part1440)
/-- Generated certificate helper. -/
noncomputable def moves1Part1442 : MoveTable := (.node moves1Part1438 moves1Part1441)
/-- Generated certificate helper. -/
noncomputable def moves1Part1443 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1445 : MoveTable := (.node moves1Part1443 moves1Part1444)
/-- Generated certificate helper. -/
noncomputable def moves1Part1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1448 : MoveTable := (.node moves1Part1446 moves1Part1447)
/-- Generated certificate helper. -/
noncomputable def moves1Part1449 : MoveTable := (.node moves1Part1445 moves1Part1448)
/-- Generated certificate helper. -/
noncomputable def moves1Part1450 : MoveTable := (.node moves1Part1442 moves1Part1449)
/-- Generated certificate helper. -/
noncomputable def moves1Part1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1452 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1453 : MoveTable := (.node moves1Part1451 moves1Part1452)
/-- Generated certificate helper. -/
noncomputable def moves1Part1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1456 : MoveTable := (.node moves1Part1454 moves1Part1455)
/-- Generated certificate helper. -/
noncomputable def moves1Part1457 : MoveTable := (.node moves1Part1453 moves1Part1456)
/-- Generated certificate helper. -/
noncomputable def moves1Part1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1460 : MoveTable := (.node moves1Part1458 moves1Part1459)
/-- Generated certificate helper. -/
noncomputable def moves1Part1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1463 : MoveTable := (.node moves1Part1461 moves1Part1462)
/-- Generated certificate helper. -/
noncomputable def moves1Part1464 : MoveTable := (.node moves1Part1460 moves1Part1463)
/-- Generated certificate helper. -/
noncomputable def moves1Part1465 : MoveTable := (.node moves1Part1457 moves1Part1464)
/-- Generated certificate helper. -/
noncomputable def moves1Part1466 : MoveTable := (.node moves1Part1450 moves1Part1465)
/-- Generated certificate helper. -/
noncomputable def moves1Part1467 : MoveTable := (.node moves1Part1435 moves1Part1466)
/-- Generated certificate helper. -/
noncomputable def moves1Part1468 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 18, 6), (-18, 1,
    -6), (-6, -6, 17)), 0x4e,
    0x2885a, 0x88804606b0cf889c75a4aa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1469 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, -18, 6), (-6, -6,
    -17),
    (-18, 1, 6)), 0xd8, 0x14a58, 0x1a71c441721460408c4956f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1470 : MoveTable := (.node moves1Part1468 moves1Part1469)
/-- Generated certificate helper. -/
noncomputable def moves1Part1471 : MoveTable := (.leaf (⟨3, 7, (18, 0,
    0), ((-1, 6, 18), (-18, -6, 1), (-6, 17, -6)), 0x72, 0x5313, 0x1041b6060bc0c8b8474ad45, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1472 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (6, -17, -6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1473 : MoveTable := (.node moves1Part1471 moves1Part1472)
/-- Generated certificate helper. -/
noncomputable def moves1Part1474 : MoveTable := (.node moves1Part1470 moves1Part1473)
/-- Generated certificate helper. -/
noncomputable def moves1Part1475 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, 6, -18), (-6,
    -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1476 : MoveTable := (.leaf (⟨8, 7, (18, 0,
    0), ((-1, -6, -18), (-18, 6, -1), (-6, -17, 6)), 0x8d, 0x56a1, 0x104601e1341a3389d12a969,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1477 : MoveTable := (.node moves1Part1475 moves1Part1476)
/-- Generated certificate helper. -/
noncomputable def moves1Part1478 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (6, -6, -17)), 0xe4, 0x545c,
    0x10433dac1820171e22524ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1479 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -18, -6), (-18,
    -1, 6), (-6,
    6, -17)), 0xb1, 0x284cc, 0x887998d00c303b8515152b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1480 : MoveTable := (.node moves1Part1478 moves1Part1479)
/-- Generated certificate helper. -/
noncomputable def moves1Part1481 : MoveTable := (.node moves1Part1477 moves1Part1480)
/-- Generated certificate helper. -/
noncomputable def moves1Part1482 : MoveTable := (.node moves1Part1474 moves1Part1481)
/-- Generated certificate helper. -/
noncomputable def moves1Part1483 : MoveTable := (.leaf (⟨11,
    8, (9, 0, 0), ((17, -6, -6), (-6, -18, 1), (-6, 1, -18)), 0x27, 0x1ab01,
    0xc5781a30a04a246076256e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1484 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (6, -1,
    -18)), 0x8d, 0x13a21, 0xa603c6d40542890f062d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1485 : MoveTable := (.node moves1Part1483 moves1Part1484)
/-- Generated certificate helper. -/
noncomputable def moves1Part1486 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17,
    -6, 6), (6, 1, 18), (6, -18, -1)), 0xb1, 0x1a14c, 0xc51a00a789a189c905b1c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1487 : MoveTable := (.leaf (⟨5,
    11, (10, 0, 0), ((-17, -6, -6), (-6, 18, -1), (-6, -1, 18)), 0x27, 0x14e5,
    0xa6685e202868242274b1cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1488 : MoveTable := (.node moves1Part1486 moves1Part1487)
/-- Generated certificate helper. -/
noncomputable def moves1Part1489 : MoveTable := (.node moves1Part1485 moves1Part1488)
/-- Generated certificate helper. -/
noncomputable def moves1Part1490 : MoveTable := (.leaf (⟨0, 15, (14, 0, 0), ((15, 10, 6), (-10,
    6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0x22d09984540ef5812e2a062, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1491 : MoveTable := (.leaf (⟨9, 12, (14, 0,
    0), ((15, 6, -10), (10, -15, 6), (6, 10, 15)), 0x63, 0x1832a, 0x22a6ac824160773123784c0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1492 : MoveTable := (.node moves1Part1490 moves1Part1491)
/-- Generated certificate helper. -/
noncomputable def moves1Part1493 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, 6, -10), (6,
    -10, -15), (10, 15, -6)), 0x39, 0xa12b,
    0x20f244ad01d280adcc1186a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1494 : MoveTable := (.leaf (⟨5, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15),
    (-6, -15, 10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1495 : MoveTable := (.node moves1Part1493 moves1Part1494)
/-- Generated certificate helper. -/
noncomputable def moves1Part1496 : MoveTable := (.node moves1Part1492 moves1Part1495)
/-- Generated certificate helper. -/
noncomputable def moves1Part1497 : MoveTable := (.node moves1Part1489 moves1Part1496)
/-- Generated certificate helper. -/
noncomputable def moves1Part1498 : MoveTable := (.node moves1Part1482 moves1Part1497)
/-- Generated certificate helper. -/
noncomputable def moves1Part1499 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (6, 15, 10)), 0x4b, 0x3855,
    0x151221b059c45725830bc06, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1500 : MoveTable := (.leaf (⟨0, 12, (5, 0, 0), ((-15, -6, -10), (-10,
    15, 6), (-6,
    -10, 15)), 0x9c, 0x3362, 0x1515b4442a0f06386979820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1501 : MoveTable := (.node moves1Part1499 moves1Part1500)
/-- Generated certificate helper. -/
noncomputable def moves1Part1502 : MoveTable := (.leaf (⟨5, 18, (14, 0, 0),
    ((15, -6, -10), (-6, 10, -15), (-10, -15, -6)), 0xc6, 0x11163, 0x1f0891a5381095858e10cca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1503 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10), (10, -6, 15)), 0x2d, 0x1181d,
    0x1f0280898a1a70b96c30943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1504 : MoveTable := (.node moves1Part1502 moves1Part1503)
/-- Generated certificate helper. -/
noncomputable def moves1Part1505 : MoveTable := (.node moves1Part1501 moves1Part1504)
/-- Generated certificate helper. -/
noncomputable def moves1Part1506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1507 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1508 : MoveTable := (.node moves1Part1506 moves1Part1507)
/-- Generated certificate helper. -/
noncomputable def moves1Part1509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1510 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1511 : MoveTable := (.node moves1Part1509 moves1Part1510)
/-- Generated certificate helper. -/
noncomputable def moves1Part1512 : MoveTable := (.node moves1Part1508 moves1Part1511)
/-- Generated certificate helper. -/
noncomputable def moves1Part1513 : MoveTable := (.node moves1Part1505 moves1Part1512)
/-- Generated certificate helper. -/
noncomputable def moves1Part1514 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1515 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1516 : MoveTable := (.node moves1Part1514 moves1Part1515)
/-- Generated certificate helper. -/
noncomputable def moves1Part1517 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1519 : MoveTable := (.node moves1Part1517 moves1Part1518)
/-- Generated certificate helper. -/
noncomputable def moves1Part1520 : MoveTable := (.node moves1Part1516 moves1Part1519)
/-- Generated certificate helper. -/
noncomputable def moves1Part1521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1523 : MoveTable := (.node moves1Part1521 moves1Part1522)
/-- Generated certificate helper. -/
noncomputable def moves1Part1524 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1526 : MoveTable := (.node moves1Part1524 moves1Part1525)
/-- Generated certificate helper. -/
noncomputable def moves1Part1527 : MoveTable := (.node moves1Part1523 moves1Part1526)
/-- Generated certificate helper. -/
noncomputable def moves1Part1528 : MoveTable := (.node moves1Part1520 moves1Part1527)
/-- Generated certificate helper. -/
noncomputable def moves1Part1529 : MoveTable := (.node moves1Part1513 moves1Part1528)
/-- Generated certificate helper. -/
noncomputable def moves1Part1530 : MoveTable := (.node moves1Part1498 moves1Part1529)
/-- Generated certificate helper. -/
noncomputable def moves1Part1531 : MoveTable := (.node moves1Part1467 moves1Part1530)
/-- Generated certificate helper. -/
noncomputable def moves1Part1532 : MoveTable := (.node moves1Part1404 moves1Part1531)
/-- Generated certificate helper. -/
noncomputable def moves1Part1533 : MoveTable := (.node moves1Part1277 moves1Part1532)
/-- Generated certificate helper. -/
noncomputable def moves1Part1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2,
    1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6, 0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1535 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115,
    0x14f60a20439b0098a359127, 0x43c65081718292e6b0d23cc44⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1536 : MoveTable := (.node moves1Part1534 moves1Part1535)
/-- Generated certificate helper. -/
noncomputable def moves1Part1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0),
    ((1, 2, -2), (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af,
    0x31dc99a86562d1100644809af⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1,
    -2)), 0, 0xbb10, 0x1ea6c10e8818228c263912b, 0xac1140de54ba0a110f3349ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1539 : MoveTable := (.node moves1Part1537 moves1Part1538)
/-- Generated certificate helper. -/
noncomputable def moves1Part1540 : MoveTable := (.node moves1Part1536 moves1Part1539)
/-- Generated certificate helper. -/
noncomputable def moves1Part1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1542 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1543 : MoveTable := (.node moves1Part1541 moves1Part1542)
/-- Generated certificate helper. -/
noncomputable def moves1Part1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1546 : MoveTable := (.node moves1Part1544 moves1Part1545)
/-- Generated certificate helper. -/
noncomputable def moves1Part1547 : MoveTable := (.node moves1Part1543 moves1Part1546)
/-- Generated certificate helper. -/
noncomputable def moves1Part1548 : MoveTable := (.node moves1Part1540 moves1Part1547)
/-- Generated certificate helper. -/
noncomputable def moves1Part1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1551 : MoveTable := (.node moves1Part1549 moves1Part1550)
/-- Generated certificate helper. -/
noncomputable def moves1Part1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1554 : MoveTable := (.node moves1Part1552 moves1Part1553)
/-- Generated certificate helper. -/
noncomputable def moves1Part1555 : MoveTable := (.node moves1Part1551 moves1Part1554)
/-- Generated certificate helper. -/
noncomputable def moves1Part1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1557 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1558 : MoveTable := (.node moves1Part1556 moves1Part1557)
/-- Generated certificate helper. -/
noncomputable def moves1Part1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1561 : MoveTable := (.node moves1Part1559 moves1Part1560)
/-- Generated certificate helper. -/
noncomputable def moves1Part1562 : MoveTable := (.node moves1Part1558 moves1Part1561)
/-- Generated certificate helper. -/
noncomputable def moves1Part1563 : MoveTable := (.node moves1Part1555 moves1Part1562)
/-- Generated certificate helper. -/
noncomputable def moves1Part1564 : MoveTable := (.node moves1Part1548 moves1Part1563)
/-- Generated certificate helper. -/
noncomputable def moves1Part1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1567 : MoveTable := (.node moves1Part1565 moves1Part1566)
/-- Generated certificate helper. -/
noncomputable def moves1Part1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1570 : MoveTable := (.node moves1Part1568 moves1Part1569)
/-- Generated certificate helper. -/
noncomputable def moves1Part1571 : MoveTable := (.node moves1Part1567 moves1Part1570)
/-- Generated certificate helper. -/
noncomputable def moves1Part1572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1573 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1574 : MoveTable := (.node moves1Part1572 moves1Part1573)
/-- Generated certificate helper. -/
noncomputable def moves1Part1575 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1577 : MoveTable := (.node moves1Part1575 moves1Part1576)
/-- Generated certificate helper. -/
noncomputable def moves1Part1578 : MoveTable := (.node moves1Part1574 moves1Part1577)
/-- Generated certificate helper. -/
noncomputable def moves1Part1579 : MoveTable := (.node moves1Part1571 moves1Part1578)
/-- Generated certificate helper. -/
noncomputable def moves1Part1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1582 : MoveTable := (.node moves1Part1580 moves1Part1581)
/-- Generated certificate helper. -/
noncomputable def moves1Part1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1585 : MoveTable := (.node moves1Part1583 moves1Part1584)
/-- Generated certificate helper. -/
noncomputable def moves1Part1586 : MoveTable := (.node moves1Part1582 moves1Part1585)
/-- Generated certificate helper. -/
noncomputable def moves1Part1587 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1588 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1589 : MoveTable := (.node moves1Part1587 moves1Part1588)
/-- Generated certificate helper. -/
noncomputable def moves1Part1590 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1592 : MoveTable := (.node moves1Part1590 moves1Part1591)
/-- Generated certificate helper. -/
noncomputable def moves1Part1593 : MoveTable := (.node moves1Part1589 moves1Part1592)
/-- Generated certificate helper. -/
noncomputable def moves1Part1594 : MoveTable := (.node moves1Part1586 moves1Part1593)
/-- Generated certificate helper. -/
noncomputable def moves1Part1595 : MoveTable := (.node moves1Part1579 moves1Part1594)
/-- Generated certificate helper. -/
noncomputable def moves1Part1596 : MoveTable := (.node moves1Part1564 moves1Part1595)
/-- Generated certificate helper. -/
noncomputable def moves1Part1597 : MoveTable := (.leaf (⟨9, 2, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x40c24114ea6c8c08b9697cd90⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0x289471a08169a405be2c74133⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1599 : MoveTable := (.node moves1Part1597 moves1Part1598)
/-- Generated certificate helper. -/
noncomputable def moves1Part1600 : MoveTable := (.leaf (⟨2, 1,
    (2, 0, 0), ((3, 0, -4), (0, -5, 0), (4, 0, 3)), 0x93, 0, 0x862a923780ec8a20e6882b,
    0x32c64015220b8f1621f29b60a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)),
    0x78, 0, 0xa7720c46ac038c1e90a982, 0x11caa40464301b2641f35a62e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1602 : MoveTable := (.node moves1Part1600 moves1Part1601)
/-- Generated certificate helper. -/
noncomputable def moves1Part1603 : MoveTable := (.node moves1Part1599 moves1Part1602)
/-- Generated certificate helper. -/
noncomputable def moves1Part1604 : MoveTable := (.leaf (⟨7,
    5, (0, 2, 0), ((5, 0, 0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x230118e3010a17b1686a5ca,
    0x104c55a92894271690ef6006e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)),
    0x27, 0, 0x2112840438c465a1ec525cd, 0x5a548118259c6501b9803bda4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1606 : MoveTable := (.node moves1Part1604 moves1Part1605)
/-- Generated certificate helper. -/
noncomputable def moves1Part1607 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1609 : MoveTable := (.node moves1Part1607 moves1Part1608)
/-- Generated certificate helper. -/
noncomputable def moves1Part1610 : MoveTable := (.node moves1Part1606 moves1Part1609)
/-- Generated certificate helper. -/
noncomputable def moves1Part1611 : MoveTable := (.node moves1Part1603 moves1Part1610)
/-- Generated certificate helper. -/
noncomputable def moves1Part1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1614 : MoveTable := (.node moves1Part1612 moves1Part1613)
/-- Generated certificate helper. -/
noncomputable def moves1Part1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1617 : MoveTable := (.node moves1Part1615 moves1Part1616)
/-- Generated certificate helper. -/
noncomputable def moves1Part1618 : MoveTable := (.node moves1Part1614 moves1Part1617)
/-- Generated certificate helper. -/
noncomputable def moves1Part1619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1621 : MoveTable := (.node moves1Part1619 moves1Part1620)
/-- Generated certificate helper. -/
noncomputable def moves1Part1622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1624 : MoveTable := (.node moves1Part1622 moves1Part1623)
/-- Generated certificate helper. -/
noncomputable def moves1Part1625 : MoveTable := (.node moves1Part1621 moves1Part1624)
/-- Generated certificate helper. -/
noncomputable def moves1Part1626 : MoveTable := (.node moves1Part1618 moves1Part1625)
/-- Generated certificate helper. -/
noncomputable def moves1Part1627 : MoveTable := (.node moves1Part1611 moves1Part1626)
/-- Generated certificate helper. -/
noncomputable def moves1Part1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1630 : MoveTable := (.node moves1Part1628 moves1Part1629)
/-- Generated certificate helper. -/
noncomputable def moves1Part1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1633 : MoveTable := (.node moves1Part1631 moves1Part1632)
/-- Generated certificate helper. -/
noncomputable def moves1Part1634 : MoveTable := (.node moves1Part1630 moves1Part1633)
/-- Generated certificate helper. -/
noncomputable def moves1Part1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1637 : MoveTable := (.node moves1Part1635 moves1Part1636)
/-- Generated certificate helper. -/
noncomputable def moves1Part1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1640 : MoveTable := (.node moves1Part1638 moves1Part1639)
/-- Generated certificate helper. -/
noncomputable def moves1Part1641 : MoveTable := (.node moves1Part1637 moves1Part1640)
/-- Generated certificate helper. -/
noncomputable def moves1Part1642 : MoveTable := (.node moves1Part1634 moves1Part1641)
/-- Generated certificate helper. -/
noncomputable def moves1Part1643 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1645 : MoveTable := (.node moves1Part1643 moves1Part1644)
/-- Generated certificate helper. -/
noncomputable def moves1Part1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1648 : MoveTable := (.node moves1Part1646 moves1Part1647)
/-- Generated certificate helper. -/
noncomputable def moves1Part1649 : MoveTable := (.node moves1Part1645 moves1Part1648)
/-- Generated certificate helper. -/
noncomputable def moves1Part1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1652 : MoveTable := (.node moves1Part1650 moves1Part1651)
/-- Generated certificate helper. -/
noncomputable def moves1Part1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1655 : MoveTable := (.node moves1Part1653 moves1Part1654)
/-- Generated certificate helper. -/
noncomputable def moves1Part1656 : MoveTable := (.node moves1Part1652 moves1Part1655)
/-- Generated certificate helper. -/
noncomputable def moves1Part1657 : MoveTable := (.node moves1Part1649 moves1Part1656)
/-- Generated certificate helper. -/
noncomputable def moves1Part1658 : MoveTable := (.node moves1Part1642 moves1Part1657)
/-- Generated certificate helper. -/
noncomputable def moves1Part1659 : MoveTable := (.node moves1Part1627 moves1Part1658)
/-- Generated certificate helper. -/
noncomputable def moves1Part1660 : MoveTable := (.node moves1Part1596 moves1Part1659)
/-- Generated certificate helper. -/
noncomputable def moves1Part1661 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, 8, 0), (0, 0, 17),
    (8, -15, 0)), 0x78, 0x3362, 0,
    0x82e26025cc7cc8209c656c948⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1662 : MoveTable := (.leaf (⟨8, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8, 0,
    15)), 0x6c, 0x18a54, 0, 0x4818e5c0d1792621b42a3a0b2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1663 : MoveTable := (.node moves1Part1661 moves1Part1662)
/-- Generated certificate helper. -/
noncomputable def moves1Part1664 : MoveTable := (.leaf (⟨6, 2, (9, 0, 0),
    ((-15, 0, 8), (0, -17, 0), (8, 0, 15)), 0xc6, 0x3855, 0, 0x6bcea906682c06c88960499c4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1665 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8, 15, 0)), 0x87, 0x18561, 0,
    0x392c84566209f3521b219427⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1666 : MoveTable := (.node moves1Part1664 moves1Part1665)
/-- Generated certificate helper. -/
noncomputable def moves1Part1667 : MoveTable := (.node moves1Part1663 moves1Part1666)
/-- Generated certificate helper. -/
noncomputable def moves1Part1668 : MoveTable := (.leaf (⟨6, 6, (16, 0, 0), ((-1, -12, -12), (12,
    -9, 8), (-12, -8, 9)), 0x8d, 0x2959, 0, 0x80a203b8af50c295b10d91a64⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1669 : MoveTable := (.leaf (⟨9, 4, (1, 0,
    0), ((1, 12, -12), (12, -9, -8), (12, 8, 9)), 0x8d, 0x13a21, 0,
    0x9c461311cc2a1678264a0344f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1670 : MoveTable := (.node moves1Part1668 moves1Part1669)
/-- Generated certificate helper. -/
noncomputable def moves1Part1671 : MoveTable := (.leaf (⟨6, 4, (16, 0, 0), ((-1, 12, -12), (-12,
    -9,
    -8), (-12, 8, 9)), 0x72, 0x13305, 0, 0x8e33638863ad05789a054930⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1672 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0),
    ((1, -12, -12), (12, 9, -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1673 : MoveTable := (.node moves1Part1671 moves1Part1672)
/-- Generated certificate helper. -/
noncomputable def moves1Part1674 : MoveTable := (.node moves1Part1670 moves1Part1673)
/-- Generated certificate helper. -/
noncomputable def moves1Part1675 : MoveTable := (.node moves1Part1667 moves1Part1674)
/-- Generated certificate helper. -/
noncomputable def moves1Part1676 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (-12, -1, -12)),
    0xc9, 0x2a63, 0, 0x6ccae53c8b89e426192018608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1677 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, -12, 8), (-8,
    -12, -9), (12, 1, -12)), 0x63, 0x8953, 0, 0x540ab930913346e3cc280092f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1678 : MoveTable := (.node moves1Part1676 moves1Part1677)
/-- Generated certificate helper. -/
noncomputable def moves1Part1679 : MoveTable := (.leaf (⟨7,
    15, (15, 0, 0), ((-9, 8, 12), (-12, -12, -1), (-8, 9, -12)), 0x2d, 0x270d, 0,
    0x8a9066ce007b0474864e22ca3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1680 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12, 12,
    -1)), 0x4b, 0x1942c, 0, 0x139b01a50c8c8a022a6f584c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1681 : MoveTable := (.node moves1Part1679 moves1Part1680)
/-- Generated certificate helper. -/
noncomputable def moves1Part1682 : MoveTable := (.node moves1Part1678 moves1Part1681)
/-- Generated certificate helper. -/
noncomputable def moves1Part1683 : MoveTable := (.leaf (⟨7, 15, (15, 0,
    0), ((-9, -8, 12), (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0,
    0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1684 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (12, -12,
    -1)), 0xb4, 0xb82a, 0, 0x1a12c135d02823231d619bc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1685 : MoveTable := (.node moves1Part1683 moves1Part1684)
/-- Generated certificate helper. -/
noncomputable def moves1Part1686 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9,
    12, -8), (-8, 12, 9), (-12, 1, -12)), 0x9c, 0x10665, 0, 0x511eb6966e90a278206148186⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1687 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, 12, 8), (-8, 12,
    -9), (12, -1, -12)), 0x36, 0x1754, 0,
    0x911915160b1b8cd4bc020a0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1688 : MoveTable := (.node moves1Part1686 moves1Part1687)
/-- Generated certificate helper. -/
noncomputable def moves1Part1689 : MoveTable := (.node moves1Part1685 moves1Part1688)
/-- Generated certificate helper. -/
noncomputable def moves1Part1690 : MoveTable := (.node moves1Part1682 moves1Part1689)
/-- Generated certificate helper. -/
noncomputable def moves1Part1691 : MoveTable := (.node moves1Part1675 moves1Part1690)
/-- Generated certificate helper. -/
noncomputable def moves1Part1692 : MoveTable := (.leaf (⟨7, 17, (0, 15, 0),
    ((17, 0, 0), (0, 8, -15), (0, 15, 8)), 0xe4, 0x2c053, 0, 0x635cf2982239060929709a131⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1693 : MoveTable := (.leaf (⟨7, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15, 8)), 0x4e, 0x25650, 0,
    0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1694 : MoveTable := (.node moves1Part1692 moves1Part1693)
/-- Generated certificate helper. -/
noncomputable def moves1Part1695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1696 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1697 : MoveTable := (.node moves1Part1695 moves1Part1696)
/-- Generated certificate helper. -/
noncomputable def moves1Part1698 : MoveTable := (.node moves1Part1694 moves1Part1697)
/-- Generated certificate helper. -/
noncomputable def moves1Part1699 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1701 : MoveTable := (.node moves1Part1699 moves1Part1700)
/-- Generated certificate helper. -/
noncomputable def moves1Part1702 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1704 : MoveTable := (.node moves1Part1702 moves1Part1703)
/-- Generated certificate helper. -/
noncomputable def moves1Part1705 : MoveTable := (.node moves1Part1701 moves1Part1704)
/-- Generated certificate helper. -/
noncomputable def moves1Part1706 : MoveTable := (.node moves1Part1698 moves1Part1705)
/-- Generated certificate helper. -/
noncomputable def moves1Part1707 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1709 : MoveTable := (.node moves1Part1707 moves1Part1708)
/-- Generated certificate helper. -/
noncomputable def moves1Part1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1712 : MoveTable := (.node moves1Part1710 moves1Part1711)
/-- Generated certificate helper. -/
noncomputable def moves1Part1713 : MoveTable := (.node moves1Part1709 moves1Part1712)
/-- Generated certificate helper. -/
noncomputable def moves1Part1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1716 : MoveTable := (.node moves1Part1714 moves1Part1715)
/-- Generated certificate helper. -/
noncomputable def moves1Part1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1719 : MoveTable := (.node moves1Part1717 moves1Part1718)
/-- Generated certificate helper. -/
noncomputable def moves1Part1720 : MoveTable := (.node moves1Part1716 moves1Part1719)
/-- Generated certificate helper. -/
noncomputable def moves1Part1721 : MoveTable := (.node moves1Part1713 moves1Part1720)
/-- Generated certificate helper. -/
noncomputable def moves1Part1722 : MoveTable := (.node moves1Part1706 moves1Part1721)
/-- Generated certificate helper. -/
noncomputable def moves1Part1723 : MoveTable := (.node moves1Part1691 moves1Part1722)
/-- Generated certificate helper. -/
noncomputable def moves1Part1724 : MoveTable := (.leaf (⟨3, 6, (1, 0, 0), ((1, -18, -6), (18, -1,
    6), (-6, -6, 17)), 0x1b, 0x20a99,
    0xa988860634ee805e65208b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1725 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, 18, -6), (6, 6,
    17), (-18, 1,
    6)), 0x8d, 0xd898, 0x1861c0227a567044ad4114e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1726 : MoveTable := (.node moves1Part1724 moves1Part1725)
/-- Generated certificate helper. -/
noncomputable def moves1Part1727 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, -6,
    -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0x1c602e240a46a820457b587, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1728 : MoveTable := (.leaf (⟨8,
    0, (1, 0, 0), ((1, -6, 18), (-18, -6, -1), (-6, 17, 6)), 0x27, 0x2b460,
    0xef500b0409634c48173586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1729 : MoveTable := (.node moves1Part1727 moves1Part1728)
/-- Generated certificate helper. -/
noncomputable def moves1Part1730 : MoveTable := (.node moves1Part1726 moves1Part1729)
/-- Generated certificate helper. -/
noncomputable def moves1Part1731 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, 6, -18), (-18,
    6, 1), (6, 17, 6)), 0x8d, 0x23151, 0xce1a8298900b116083b58f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1732 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0),
    ((1, 6, 18), (-18, 6, -1), (-6, -17, 6)), 0x72, 0x1d062, 0x1e758d022c140205313358e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1733 : MoveTable := (.node moves1Part1731 moves1Part1732)
/-- Generated certificate helper. -/
noncomputable def moves1Part1734 : MoveTable := (.leaf (⟨3, 6, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (-6, 6, 17)), 0xb1, 0x429d,
    0x1253b98d1822279a015a08a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1735 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18,
    -1, 6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1736 : MoveTable := (.node moves1Part1734 moves1Part1735)
/-- Generated certificate helper. -/
noncomputable def moves1Part1737 : MoveTable := (.node moves1Part1733 moves1Part1736)
/-- Generated certificate helper. -/
noncomputable def moves1Part1738 : MoveTable := (.node moves1Part1730 moves1Part1737)
/-- Generated certificate helper. -/
noncomputable def moves1Part1739 : MoveTable := (.leaf (⟨9, 11,
    (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953, 0xc5509011b40f3c22472d2c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1740 : MoveTable := (.leaf (⟨6, 11, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (6, 18, 1)), 0xb1, 0x18ab,
    0xa61282868de081c917256c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1741 : MoveTable := (.node moves1Part1739 moves1Part1740)
/-- Generated certificate helper. -/
noncomputable def moves1Part1742 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((-17, -6, 6), (-6,
    -1,
    -18), (-6, 18, 1)), 0x4e, 0x1754, 0xa603c6d40542890f062d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1743 : MoveTable := (.leaf (⟨6, 9, (9, 0, 0),
    ((17, 6, 6), (-6, -1, 18), (6, -18, 1)), 0xb1, 0xb0a5, 0x8748d600b84c3422553da8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1744 : MoveTable := (.node moves1Part1742 moves1Part1743)
/-- Generated certificate helper. -/
noncomputable def moves1Part1745 : MoveTable := (.node moves1Part1741 moves1Part1744)
/-- Generated certificate helper. -/
noncomputable def moves1Part1746 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0), ((15, 10, 6), (-6,
    15, -10), (-10, 6, 15)), 0x87, 0xa8c5,
    0x20f01524444ed7058b32843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1747 : MoveTable := (.leaf (⟨6, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0x20f424e0696246396150cc2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1748 : MoveTable := (.node moves1Part1746 moves1Part1747)
/-- Generated certificate helper. -/
noncomputable def moves1Part1749 : MoveTable := (.leaf (⟨0, 14, (14, 0,
    0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0x22e2c08c01909129ed09c6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1750 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, 10, 6), (6, 15,
    -10), (-10, -6, -15)), 0x87, 0x1181d,
    0x22e61a092a0805344f18567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1751 : MoveTable := (.node moves1Part1749 moves1Part1750)
/-- Generated certificate helper. -/
noncomputable def moves1Part1752 : MoveTable := (.node moves1Part1748 moves1Part1751)
/-- Generated certificate helper. -/
noncomputable def moves1Part1753 : MoveTable := (.node moves1Part1745 moves1Part1752)
/-- Generated certificate helper. -/
noncomputable def moves1Part1754 : MoveTable := (.node moves1Part1738 moves1Part1753)
/-- Generated certificate helper. -/
noncomputable def moves1Part1755 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0),
    ((15, -10, 6), (-6, -15, -10), (-10, -6, 15)), 0x78, 0x11ac4, 0x1f03b5114900562dc11a846, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1756 : MoveTable := (.leaf (⟨0, 13, (5, 0, 0), ((-15, -6, -10), (-6,
    -10, 15), (10, -15, -6)), 0x39, 0x11163,
    0x1317b8653acd04282d61002, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1757 : MoveTable := (.node moves1Part1755 moves1Part1756)
/-- Generated certificate helper. -/
noncomputable def moves1Part1758 : MoveTable := (.leaf (⟨6, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10,
    15), (-10, -15, -6)), 0x6c, 0x11728, 0x1318196728dcf685481008c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1759 : MoveTable := (.leaf (⟨4, 14, (5, 0,
    0), ((-15, -10, 6), (6, -15, -10), (-10, 6, -15)), 0x78, 0xaa1c, 0x1d1200a88258613d4d38563,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1760 : MoveTable := (.node moves1Part1758 moves1Part1759)
/-- Generated certificate helper. -/
noncomputable def moves1Part1761 : MoveTable := (.node moves1Part1757 moves1Part1760)
/-- Generated certificate helper. -/
noncomputable def moves1Part1762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1763 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1764 : MoveTable := (.node moves1Part1762 moves1Part1763)
/-- Generated certificate helper. -/
noncomputable def moves1Part1765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1766 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1767 : MoveTable := (.node moves1Part1765 moves1Part1766)
/-- Generated certificate helper. -/
noncomputable def moves1Part1768 : MoveTable := (.node moves1Part1764 moves1Part1767)
/-- Generated certificate helper. -/
noncomputable def moves1Part1769 : MoveTable := (.node moves1Part1761 moves1Part1768)
/-- Generated certificate helper. -/
noncomputable def moves1Part1770 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1772 : MoveTable := (.node moves1Part1770 moves1Part1771)
/-- Generated certificate helper. -/
noncomputable def moves1Part1773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1775 : MoveTable := (.node moves1Part1773 moves1Part1774)
/-- Generated certificate helper. -/
noncomputable def moves1Part1776 : MoveTable := (.node moves1Part1772 moves1Part1775)
/-- Generated certificate helper. -/
noncomputable def moves1Part1777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1779 : MoveTable := (.node moves1Part1777 moves1Part1778)
/-- Generated certificate helper. -/
noncomputable def moves1Part1780 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1782 : MoveTable := (.node moves1Part1780 moves1Part1781)
/-- Generated certificate helper. -/
noncomputable def moves1Part1783 : MoveTable := (.node moves1Part1779 moves1Part1782)
/-- Generated certificate helper. -/
noncomputable def moves1Part1784 : MoveTable := (.node moves1Part1776 moves1Part1783)
/-- Generated certificate helper. -/
noncomputable def moves1Part1785 : MoveTable := (.node moves1Part1769 moves1Part1784)
/-- Generated certificate helper. -/
noncomputable def moves1Part1786 : MoveTable := (.node moves1Part1754 moves1Part1785)
/-- Generated certificate helper. -/
noncomputable def moves1Part1787 : MoveTable := (.node moves1Part1723 moves1Part1786)
/-- Generated certificate helper. -/
noncomputable def moves1Part1788 : MoveTable := (.node moves1Part1660 moves1Part1787)
/-- Generated certificate helper. -/
noncomputable def moves1Part1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0), ((-1, 2,
    -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x18950a0372171090e0699e5,
    0x54ca33992e621719400d0bc82⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1791 : MoveTable := (.node moves1Part1789 moves1Part1790)
/-- Generated certificate helper. -/
noncomputable def moves1Part1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2),
    (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9, 0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1793 : MoveTable := (.leaf (⟨3,
    3, (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1794 : MoveTable := (.node moves1Part1792 moves1Part1793)
/-- Generated certificate helper. -/
noncomputable def moves1Part1795 : MoveTable := (.node moves1Part1791 moves1Part1794)
/-- Generated certificate helper. -/
noncomputable def moves1Part1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1798 : MoveTable := (.node moves1Part1796 moves1Part1797)
/-- Generated certificate helper. -/
noncomputable def moves1Part1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1801 : MoveTable := (.node moves1Part1799 moves1Part1800)
/-- Generated certificate helper. -/
noncomputable def moves1Part1802 : MoveTable := (.node moves1Part1798 moves1Part1801)
/-- Generated certificate helper. -/
noncomputable def moves1Part1803 : MoveTable := (.node moves1Part1795 moves1Part1802)
/-- Generated certificate helper. -/
noncomputable def moves1Part1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1805 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1806 : MoveTable := (.node moves1Part1804 moves1Part1805)
/-- Generated certificate helper. -/
noncomputable def moves1Part1807 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1809 : MoveTable := (.node moves1Part1807 moves1Part1808)
/-- Generated certificate helper. -/
noncomputable def moves1Part1810 : MoveTable := (.node moves1Part1806 moves1Part1809)
/-- Generated certificate helper. -/
noncomputable def moves1Part1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1813 : MoveTable := (.node moves1Part1811 moves1Part1812)
/-- Generated certificate helper. -/
noncomputable def moves1Part1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1816 : MoveTable := (.node moves1Part1814 moves1Part1815)
/-- Generated certificate helper. -/
noncomputable def moves1Part1817 : MoveTable := (.node moves1Part1813 moves1Part1816)
/-- Generated certificate helper. -/
noncomputable def moves1Part1818 : MoveTable := (.node moves1Part1810 moves1Part1817)
/-- Generated certificate helper. -/
noncomputable def moves1Part1819 : MoveTable := (.node moves1Part1803 moves1Part1818)
/-- Generated certificate helper. -/
noncomputable def moves1Part1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1822 : MoveTable := (.node moves1Part1820 moves1Part1821)
/-- Generated certificate helper. -/
noncomputable def moves1Part1823 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1825 : MoveTable := (.node moves1Part1823 moves1Part1824)
/-- Generated certificate helper. -/
noncomputable def moves1Part1826 : MoveTable := (.node moves1Part1822 moves1Part1825)
/-- Generated certificate helper. -/
noncomputable def moves1Part1827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1829 : MoveTable := (.node moves1Part1827 moves1Part1828)
/-- Generated certificate helper. -/
noncomputable def moves1Part1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1832 : MoveTable := (.node moves1Part1830 moves1Part1831)
/-- Generated certificate helper. -/
noncomputable def moves1Part1833 : MoveTable := (.node moves1Part1829 moves1Part1832)
/-- Generated certificate helper. -/
noncomputable def moves1Part1834 : MoveTable := (.node moves1Part1826 moves1Part1833)
/-- Generated certificate helper. -/
noncomputable def moves1Part1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1837 : MoveTable := (.node moves1Part1835 moves1Part1836)
/-- Generated certificate helper. -/
noncomputable def moves1Part1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1840 : MoveTable := (.node moves1Part1838 moves1Part1839)
/-- Generated certificate helper. -/
noncomputable def moves1Part1841 : MoveTable := (.node moves1Part1837 moves1Part1840)
/-- Generated certificate helper. -/
noncomputable def moves1Part1842 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1844 : MoveTable := (.node moves1Part1842 moves1Part1843)
/-- Generated certificate helper. -/
noncomputable def moves1Part1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1847 : MoveTable := (.node moves1Part1845 moves1Part1846)
/-- Generated certificate helper. -/
noncomputable def moves1Part1848 : MoveTable := (.node moves1Part1844 moves1Part1847)
/-- Generated certificate helper. -/
noncomputable def moves1Part1849 : MoveTable := (.node moves1Part1841 moves1Part1848)
/-- Generated certificate helper. -/
noncomputable def moves1Part1850 : MoveTable := (.node moves1Part1834 moves1Part1849)
/-- Generated certificate helper. -/
noncomputable def moves1Part1851 : MoveTable := (.node moves1Part1819 moves1Part1850)
/-- Generated certificate helper. -/
noncomputable def moves1Part1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x48805190cb8b8e16c9488326f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1853 : MoveTable := (.leaf (⟨7, 1,
    (3, 0, 0), ((-3, 0, -4), (0, 5, 0), (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b,
    0x1152022c66706274324f6cd50⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1854 : MoveTable := (.node moves1Part1852 moves1Part1853)
/-- Generated certificate helper. -/
noncomputable def moves1Part1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0,
    5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f, 0x128e0199612b0936a5d093e28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1856 : MoveTable := (.leaf (⟨10, 3, (3,
    0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1857 : MoveTable := (.node moves1Part1855 moves1Part1856)
/-- Generated certificate helper. -/
noncomputable def moves1Part1858 : MoveTable := (.node moves1Part1854 moves1Part1857)
/-- Generated certificate helper. -/
noncomputable def moves1Part1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0, 0), (0, -3,
    -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c, 0x21c034a16a6b1ee90833818b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b,
    0x4ad0a200e37b9ac2c6060ce42⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1861 : MoveTable := (.node moves1Part1859 moves1Part1860)
/-- Generated certificate helper. -/
noncomputable def moves1Part1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1864 : MoveTable := (.node moves1Part1862 moves1Part1863)
/-- Generated certificate helper. -/
noncomputable def moves1Part1865 : MoveTable := (.node moves1Part1861 moves1Part1864)
/-- Generated certificate helper. -/
noncomputable def moves1Part1866 : MoveTable := (.node moves1Part1858 moves1Part1865)
/-- Generated certificate helper. -/
noncomputable def moves1Part1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1869 : MoveTable := (.node moves1Part1867 moves1Part1868)
/-- Generated certificate helper. -/
noncomputable def moves1Part1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1871 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1872 : MoveTable := (.node moves1Part1870 moves1Part1871)
/-- Generated certificate helper. -/
noncomputable def moves1Part1873 : MoveTable := (.node moves1Part1869 moves1Part1872)
/-- Generated certificate helper. -/
noncomputable def moves1Part1874 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1876 : MoveTable := (.node moves1Part1874 moves1Part1875)
/-- Generated certificate helper. -/
noncomputable def moves1Part1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1879 : MoveTable := (.node moves1Part1877 moves1Part1878)
/-- Generated certificate helper. -/
noncomputable def moves1Part1880 : MoveTable := (.node moves1Part1876 moves1Part1879)
/-- Generated certificate helper. -/
noncomputable def moves1Part1881 : MoveTable := (.node moves1Part1873 moves1Part1880)
/-- Generated certificate helper. -/
noncomputable def moves1Part1882 : MoveTable := (.node moves1Part1866 moves1Part1881)
/-- Generated certificate helper. -/
noncomputable def moves1Part1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1885 : MoveTable := (.node moves1Part1883 moves1Part1884)
/-- Generated certificate helper. -/
noncomputable def moves1Part1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1887 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1888 : MoveTable := (.node moves1Part1886 moves1Part1887)
/-- Generated certificate helper. -/
noncomputable def moves1Part1889 : MoveTable := (.node moves1Part1885 moves1Part1888)
/-- Generated certificate helper. -/
noncomputable def moves1Part1890 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1892 : MoveTable := (.node moves1Part1890 moves1Part1891)
/-- Generated certificate helper. -/
noncomputable def moves1Part1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1895 : MoveTable := (.node moves1Part1893 moves1Part1894)
/-- Generated certificate helper. -/
noncomputable def moves1Part1896 : MoveTable := (.node moves1Part1892 moves1Part1895)
/-- Generated certificate helper. -/
noncomputable def moves1Part1897 : MoveTable := (.node moves1Part1889 moves1Part1896)
/-- Generated certificate helper. -/
noncomputable def moves1Part1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1900 : MoveTable := (.node moves1Part1898 moves1Part1899)
/-- Generated certificate helper. -/
noncomputable def moves1Part1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1902 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1903 : MoveTable := (.node moves1Part1901 moves1Part1902)
/-- Generated certificate helper. -/
noncomputable def moves1Part1904 : MoveTable := (.node moves1Part1900 moves1Part1903)
/-- Generated certificate helper. -/
noncomputable def moves1Part1905 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1907 : MoveTable := (.node moves1Part1905 moves1Part1906)
/-- Generated certificate helper. -/
noncomputable def moves1Part1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1910 : MoveTable := (.node moves1Part1908 moves1Part1909)
/-- Generated certificate helper. -/
noncomputable def moves1Part1911 : MoveTable := (.node moves1Part1907 moves1Part1910)
/-- Generated certificate helper. -/
noncomputable def moves1Part1912 : MoveTable := (.node moves1Part1904 moves1Part1911)
/-- Generated certificate helper. -/
noncomputable def moves1Part1913 : MoveTable := (.node moves1Part1897 moves1Part1912)
/-- Generated certificate helper. -/
noncomputable def moves1Part1914 : MoveTable := (.node moves1Part1882 moves1Part1913)
/-- Generated certificate helper. -/
noncomputable def moves1Part1915 : MoveTable := (.node moves1Part1851 moves1Part1914)
/-- Generated certificate helper. -/
noncomputable def moves1Part1916 : MoveTable := (.leaf (⟨10, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1917 : MoveTable := (.leaf (⟨11, 3, (8, 0, 0), ((15, 0, 8), (-8, 0,
    15), (0, 17, 0)), 0x36, 0x11ac4, 0,
    0x411cf4c8b069e260304b1a833⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1918 : MoveTable := (.node moves1Part1916 moves1Part1917)
/-- Generated certificate helper. -/
noncomputable def moves1Part1919 : MoveTable := (.leaf (⟨2, 0, (9, 0, 0), ((-15, 0, 8), (-8, 0,
    -15),
    (0, 17, 0)), 0x36, 0x11ac4, 0, 0x9c44a60dab0383279d0549206⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1920 : MoveTable := (.leaf (⟨5, 1, (9, 0, 0), ((-15,
    8, 0), (0, 0, 17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x34570639201126f42a4d28ce1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1921 : MoveTable := (.node moves1Part1919 moves1Part1920)
/-- Generated certificate helper. -/
noncomputable def moves1Part1922 : MoveTable := (.node moves1Part1918 moves1Part1921)
/-- Generated certificate helper. -/
noncomputable def moves1Part1923 : MoveTable := (.leaf (⟨0, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x78da1348905880854d3171d85⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1924 : MoveTable := (.leaf (⟨4, 4, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (12, -9,
    -8)), 0x4e, 0x1a868, 0, 0x730c4186713a1656a9e914012⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1925 : MoveTable := (.node moves1Part1923 moves1Part1924)
/-- Generated certificate helper. -/
noncomputable def moves1Part1926 : MoveTable := (.leaf (⟨2, 6, (16, 0, 0),
    ((-1, 12, -12), (12, -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0, 0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1927 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0,
    0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1928 : MoveTable := (.node moves1Part1926 moves1Part1927)
/-- Generated certificate helper. -/
noncomputable def moves1Part1929 : MoveTable := (.node moves1Part1925 moves1Part1928)
/-- Generated certificate helper. -/
noncomputable def moves1Part1930 : MoveTable := (.node moves1Part1922 moves1Part1929)
/-- Generated certificate helper. -/
noncomputable def moves1Part1931 : MoveTable := (.leaf (⟨2, 14, (2, 0, 0), ((9, -12,
    -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0, 0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1932 : MoveTable := (.leaf (⟨9,
    10, (15, 0, 0), ((-9, 12, -8), (8, 12, 9), (12, 1, -12)), 0x36, 0x10b0b, 0,
    0x5bc8a74cad3c4523300908d10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1933 : MoveTable := (.node moves1Part1931 moves1Part1932)
/-- Generated certificate helper. -/
noncomputable def moves1Part1934 : MoveTable := (.leaf (⟨8, 8, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1),
    (8, -9, 12)), 0xd2, 0x19115, 0, 0x925617426763ca051a2d1a044⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1935 : MoveTable := (.leaf (⟨10, 14, (2, 0, 0),
    ((9, -8, 12), (12, 12, -1), (-8, 9, 12)), 0xd2, 0x86ac, 0, 0xb1f13ad2d9c0c30224e51444⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1936 : MoveTable := (.node moves1Part1934 moves1Part1935)
/-- Generated certificate helper. -/
noncomputable def moves1Part1937 : MoveTable := (.node moves1Part1933 moves1Part1936)
/-- Generated certificate helper. -/
noncomputable def moves1Part1938 : MoveTable := (.leaf (⟨9, 9, (2, 0, 0), ((9, 8, -12), (-12, 12,
    -1), (8, 9, 12)), 0x78,
    0x13948, 0, 0x931e67290020670194496c567⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1939 : MoveTable := (.leaf (⟨4, 15, (2, 0, 0), ((9, 8, 12), (12, -12,
    -1), (8, 9, -12)), 0x78, 0x2a63, 0, 0x321510426d3898f1956474829⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1940 : MoveTable := (.node moves1Part1938 moves1Part1939)
/-- Generated certificate helper. -/
noncomputable def moves1Part1941 : MoveTable := (.leaf (⟨4, 8, (2,
    0, 0), ((9, 12, -8), (-12, 1, -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x4864b81dd3781856a0c450a23⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1942 : MoveTable := (.leaf (⟨6, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12,
    -1, -12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1943 : MoveTable := (.node moves1Part1941 moves1Part1942)
/-- Generated certificate helper. -/
noncomputable def moves1Part1944 : MoveTable := (.node moves1Part1940 moves1Part1943)
/-- Generated certificate helper. -/
noncomputable def moves1Part1945 : MoveTable := (.node moves1Part1937 moves1Part1944)
/-- Generated certificate helper. -/
noncomputable def moves1Part1946 : MoveTable := (.node moves1Part1930 moves1Part1945)
/-- Generated certificate helper. -/
noncomputable def moves1Part1947 : MoveTable := (.leaf (⟨7, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)), 0x4e, 0x25650, 0,
    0x84a33180e4088a66a12c7a96e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1948 : MoveTable := (.leaf (⟨6, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15,
    8)), 0x4e, 0x25650, 0, 0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1949 : MoveTable := (.node moves1Part1947 moves1Part1948)
/-- Generated certificate helper. -/
noncomputable def moves1Part1950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1951 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1952 : MoveTable := (.node moves1Part1950 moves1Part1951)
/-- Generated certificate helper. -/
noncomputable def moves1Part1953 : MoveTable := (.node moves1Part1949 moves1Part1952)
/-- Generated certificate helper. -/
noncomputable def moves1Part1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1956 : MoveTable := (.node moves1Part1954 moves1Part1955)
/-- Generated certificate helper. -/
noncomputable def moves1Part1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1958 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1959 : MoveTable := (.node moves1Part1957 moves1Part1958)
/-- Generated certificate helper. -/
noncomputable def moves1Part1960 : MoveTable := (.node moves1Part1956 moves1Part1959)
/-- Generated certificate helper. -/
noncomputable def moves1Part1961 : MoveTable := (.node moves1Part1953 moves1Part1960)
/-- Generated certificate helper. -/
noncomputable def moves1Part1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1963 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1964 : MoveTable := (.node moves1Part1962 moves1Part1963)
/-- Generated certificate helper. -/
noncomputable def moves1Part1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1967 : MoveTable := (.node moves1Part1965 moves1Part1966)
/-- Generated certificate helper. -/
noncomputable def moves1Part1968 : MoveTable := (.node moves1Part1964 moves1Part1967)
/-- Generated certificate helper. -/
noncomputable def moves1Part1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1971 : MoveTable := (.node moves1Part1969 moves1Part1970)
/-- Generated certificate helper. -/
noncomputable def moves1Part1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1974 : MoveTable := (.node moves1Part1972 moves1Part1973)
/-- Generated certificate helper. -/
noncomputable def moves1Part1975 : MoveTable := (.node moves1Part1971 moves1Part1974)
/-- Generated certificate helper. -/
noncomputable def moves1Part1976 : MoveTable := (.node moves1Part1968 moves1Part1975)
/-- Generated certificate helper. -/
noncomputable def moves1Part1977 : MoveTable := (.node moves1Part1961 moves1Part1976)
/-- Generated certificate helper. -/
noncomputable def moves1Part1978 : MoveTable := (.node moves1Part1946 moves1Part1977)
/-- Generated certificate helper. -/
noncomputable def moves1Part1979 : MoveTable := (.leaf (⟨10, 2, (1, 0, 0), ((1, -18, -6), (-6, -6,
    17), (-18, 1, -6)), 0x72,
    0x22ac8, 0xed88c22438ca801844acaf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1980 : MoveTable := (.leaf (⟨8, 4, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17), (18, -1, -6)), 0x72, 0x15843, 0x16504041439841c4ca79da9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1981 : MoveTable := (.node moves1Part1979 moves1Part1980)
/-- Generated certificate helper. -/
noncomputable def moves1Part1982 : MoveTable := (.leaf (⟨4, 4, (1,
    0, 0), ((1, -6, -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0x1650ba04030488a8666bd27,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1983 : MoveTable := (.leaf (⟨6, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1984 : MoveTable := (.node moves1Part1982 moves1Part1983)
/-- Generated certificate helper. -/
noncomputable def moves1Part1985 : MoveTable := (.node moves1Part1981 moves1Part1984)
/-- Generated certificate helper. -/
noncomputable def moves1Part1986 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, 6, -18), (-6,
    -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1987 : MoveTable := (.leaf (⟨9, 1, (18, 0,
    0), ((-1, -6, -18), (18, -6, 1), (-6, -17, 6)), 0x27, 0x1c0a9, 0x1c650d2124560289103b1af,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1988 : MoveTable := (.node moves1Part1986 moves1Part1987)
/-- Generated certificate helper. -/
noncomputable def moves1Part1989 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, 18, -6), (-6, 6,
    17), (18, 1, 6)), 0x72, 0xd0d4,
    0x1863ad2f106036962072888, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1990 : MoveTable := (.leaf (⟨9, 5, (1, 0, 0), ((1, 18, 6), (6, -6,
    17), (18, 1,
    -6)), 0x72, 0x21685, 0x8a6952f088113ac704198e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1991 : MoveTable := (.node moves1Part1989 moves1Part1990)
/-- Generated certificate helper. -/
noncomputable def moves1Part1992 : MoveTable := (.node moves1Part1988 moves1Part1991)
/-- Generated certificate helper. -/
noncomputable def moves1Part1993 : MoveTable := (.node moves1Part1985 moves1Part1992)
/-- Generated certificate helper. -/
noncomputable def moves1Part1994 : MoveTable := (.leaf (⟨3, 11,
    (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953, 0xc5509011b40f3c22472d2c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1995 : MoveTable := (.leaf (⟨2, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6, -1, -18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1996 : MoveTable := (.node moves1Part1994 moves1Part1995)
/-- Generated certificate helper. -/
noncomputable def moves1Part1997 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((-17, -6, 6), (-6,
    18, 1),
    (-6, -1, -18)), 0x8d, 0x851d, 0xc50b44f50103810f14b98b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1998 : MoveTable := (.leaf (⟨0, 8, (10, 0, 0), ((-17,
    -6, -6), (6, 1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0xa640d4013c2d3c6045b989, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part1999 : MoveTable := (.node moves1Part1997 moves1Part1998)
/-- Generated certificate helper. -/
noncomputable def moves1Part2000 : MoveTable := (.node moves1Part1996 moves1Part1999)
/-- Generated certificate helper. -/
noncomputable def moves1Part2001 : MoveTable := (.leaf (⟨4, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)), 0xb4,
    0x18a54, 0x22a115676c08860dc933c01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2002 : MoveTable := (.leaf (⟨7, 13, (14, 0, 0), ((15, 6, -10), (6, 10,
    15), (-10, 15, -6)), 0xc6, 0xa12b, 0x22973ca359e06521a160082, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2003 : MoveTable := (.node moves1Part2001 moves1Part2002)
/-- Generated certificate helper. -/
noncomputable def moves1Part2004 : MoveTable := (.leaf (⟨1, 18,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (-10, -15, 6)), 0x39, 0xa12b,
    0x20f244ad01d280adcc1186a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2005 : MoveTable := (.leaf (⟨11, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15), (6,
    15, -10)), 0x1e, 0x1888d, 0x22a4120d3aca24b86c081e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2006 : MoveTable := (.node moves1Part2004 moves1Part2005)
/-- Generated certificate helper. -/
noncomputable def moves1Part2007 : MoveTable := (.node moves1Part2003 moves1Part2006)
/-- Generated certificate helper. -/
noncomputable def moves1Part2008 : MoveTable := (.node moves1Part2000 moves1Part2007)
/-- Generated certificate helper. -/
noncomputable def moves1Part2009 : MoveTable := (.node moves1Part1993 moves1Part2008)
/-- Generated certificate helper. -/
noncomputable def moves1Part2010 : MoveTable := (.leaf (⟨9, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10, -6, 15)), 0x87, 0xaa1c,
    0x110229f171c665b12203425, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2011 : MoveTable := (.leaf (⟨3, 13, (5, 0, 0), ((-15, -6, -10), (-6,
    -10, 15),
    (10, -15, -6)), 0x39, 0x11163, 0x1317b8653acd04282d61002, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2012 : MoveTable := (.node moves1Part2010 moves1Part2011)
/-- Generated certificate helper. -/
noncomputable def moves1Part2013 : MoveTable := (.leaf (⟨9, 13, (14, 0,
    0), ((15, -6, -10), (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0x1318196728dcf685481008c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2014 : MoveTable := (.leaf (⟨8, 13, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (10, -6, 15)), 0x87, 0x11ac4,
    0x13138ccf839650a1aa20980, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2015 : MoveTable := (.node moves1Part2013 moves1Part2014)
/-- Generated certificate helper. -/
noncomputable def moves1Part2016 : MoveTable := (.node moves1Part2012 moves1Part2015)
/-- Generated certificate helper. -/
noncomputable def moves1Part2017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2019 : MoveTable := (.node moves1Part2017 moves1Part2018)
/-- Generated certificate helper. -/
noncomputable def moves1Part2020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2021 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2022 : MoveTable := (.node moves1Part2020 moves1Part2021)
/-- Generated certificate helper. -/
noncomputable def moves1Part2023 : MoveTable := (.node moves1Part2019 moves1Part2022)
/-- Generated certificate helper. -/
noncomputable def moves1Part2024 : MoveTable := (.node moves1Part2016 moves1Part2023)
/-- Generated certificate helper. -/
noncomputable def moves1Part2025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2026 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2027 : MoveTable := (.node moves1Part2025 moves1Part2026)
/-- Generated certificate helper. -/
noncomputable def moves1Part2028 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2030 : MoveTable := (.node moves1Part2028 moves1Part2029)
/-- Generated certificate helper. -/
noncomputable def moves1Part2031 : MoveTable := (.node moves1Part2027 moves1Part2030)
/-- Generated certificate helper. -/
noncomputable def moves1Part2032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2034 : MoveTable := (.node moves1Part2032 moves1Part2033)
/-- Generated certificate helper. -/
noncomputable def moves1Part2035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2037 : MoveTable := (.node moves1Part2035 moves1Part2036)
/-- Generated certificate helper. -/
noncomputable def moves1Part2038 : MoveTable := (.node moves1Part2034 moves1Part2037)
/-- Generated certificate helper. -/
noncomputable def moves1Part2039 : MoveTable := (.node moves1Part2031 moves1Part2038)
/-- Generated certificate helper. -/
noncomputable def moves1Part2040 : MoveTable := (.node moves1Part2024 moves1Part2039)
/-- Generated certificate helper. -/
noncomputable def moves1Part2041 : MoveTable := (.node moves1Part2009 moves1Part2040)
/-- Generated certificate helper. -/
noncomputable def moves1Part2042 : MoveTable := (.node moves1Part1978 moves1Part2041)
/-- Generated certificate helper. -/
noncomputable def moves1Part2043 : MoveTable := (.node moves1Part1915 moves1Part2042)
/-- Generated certificate helper. -/
noncomputable def moves1Part2044 : MoveTable := (.node moves1Part1788 moves1Part2043)
/-- Generated certificate helper. -/
noncomputable def moves1Part2045 : MoveTable := (.node moves1Part1533 moves1Part2044)
/-- Generated certificate helper. -/
noncomputable def moves1Part2046 : MoveTable := (.node moves1Part1022 moves1Part2045)
/-- Generated certificate helper. -/
noncomputable def moves1Part2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0),
    ((-1, 2, 2), (-2, 1, -2), (2, 2, -1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x795030442b53a0994d84688c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)),
    0, 0x13305, 0x1cb782216353019c8241945, 0x534011113092d0f638b31c4c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2049 : MoveTable := (.node moves1Part2047 moves1Part2048)
/-- Generated certificate helper. -/
noncomputable def moves1Part2050 : MoveTable := (.leaf (⟨10, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)),
    0, 0x2959, 0x1a87c54b80523308053918e, 0x22c4c41a4754da9004ae1be11⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2052 : MoveTable := (.node moves1Part2050 moves1Part2051)
/-- Generated certificate helper. -/
noncomputable def moves1Part2053 : MoveTable := (.node moves1Part2049 moves1Part2052)
/-- Generated certificate helper. -/
noncomputable def moves1Part2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2056 : MoveTable := (.node moves1Part2054 moves1Part2055)
/-- Generated certificate helper. -/
noncomputable def moves1Part2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2059 : MoveTable := (.node moves1Part2057 moves1Part2058)
/-- Generated certificate helper. -/
noncomputable def moves1Part2060 : MoveTable := (.node moves1Part2056 moves1Part2059)
/-- Generated certificate helper. -/
noncomputable def moves1Part2061 : MoveTable := (.node moves1Part2053 moves1Part2060)
/-- Generated certificate helper. -/
noncomputable def moves1Part2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2064 : MoveTable := (.node moves1Part2062 moves1Part2063)
/-- Generated certificate helper. -/
noncomputable def moves1Part2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2067 : MoveTable := (.node moves1Part2065 moves1Part2066)
/-- Generated certificate helper. -/
noncomputable def moves1Part2068 : MoveTable := (.node moves1Part2064 moves1Part2067)
/-- Generated certificate helper. -/
noncomputable def moves1Part2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2070 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2071 : MoveTable := (.node moves1Part2069 moves1Part2070)
/-- Generated certificate helper. -/
noncomputable def moves1Part2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2074 : MoveTable := (.node moves1Part2072 moves1Part2073)
/-- Generated certificate helper. -/
noncomputable def moves1Part2075 : MoveTable := (.node moves1Part2071 moves1Part2074)
/-- Generated certificate helper. -/
noncomputable def moves1Part2076 : MoveTable := (.node moves1Part2068 moves1Part2075)
/-- Generated certificate helper. -/
noncomputable def moves1Part2077 : MoveTable := (.node moves1Part2061 moves1Part2076)
/-- Generated certificate helper. -/
noncomputable def moves1Part2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2080 : MoveTable := (.node moves1Part2078 moves1Part2079)
/-- Generated certificate helper. -/
noncomputable def moves1Part2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2083 : MoveTable := (.node moves1Part2081 moves1Part2082)
/-- Generated certificate helper. -/
noncomputable def moves1Part2084 : MoveTable := (.node moves1Part2080 moves1Part2083)
/-- Generated certificate helper. -/
noncomputable def moves1Part2085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2087 : MoveTable := (.node moves1Part2085 moves1Part2086)
/-- Generated certificate helper. -/
noncomputable def moves1Part2088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2090 : MoveTable := (.node moves1Part2088 moves1Part2089)
/-- Generated certificate helper. -/
noncomputable def moves1Part2091 : MoveTable := (.node moves1Part2087 moves1Part2090)
/-- Generated certificate helper. -/
noncomputable def moves1Part2092 : MoveTable := (.node moves1Part2084 moves1Part2091)
/-- Generated certificate helper. -/
noncomputable def moves1Part2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2095 : MoveTable := (.node moves1Part2093 moves1Part2094)
/-- Generated certificate helper. -/
noncomputable def moves1Part2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2098 : MoveTable := (.node moves1Part2096 moves1Part2097)
/-- Generated certificate helper. -/
noncomputable def moves1Part2099 : MoveTable := (.node moves1Part2095 moves1Part2098)
/-- Generated certificate helper. -/
noncomputable def moves1Part2100 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2101 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2102 : MoveTable := (.node moves1Part2100 moves1Part2101)
/-- Generated certificate helper. -/
noncomputable def moves1Part2103 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2105 : MoveTable := (.node moves1Part2103 moves1Part2104)
/-- Generated certificate helper. -/
noncomputable def moves1Part2106 : MoveTable := (.node moves1Part2102 moves1Part2105)
/-- Generated certificate helper. -/
noncomputable def moves1Part2107 : MoveTable := (.node moves1Part2099 moves1Part2106)
/-- Generated certificate helper. -/
noncomputable def moves1Part2108 : MoveTable := (.node moves1Part2092 moves1Part2107)
/-- Generated certificate helper. -/
noncomputable def moves1Part2109 : MoveTable := (.node moves1Part2077 moves1Part2108)
/-- Generated certificate helper. -/
noncomputable def moves1Part2110 : MoveTable := (.leaf (⟨4, 3, (3, 0,
    0), ((-3, -4, 0), (4, -3, 0), (0, 0, 5)), 0x1e, 0, 0xc7105cf2154b636301a500,
    0x49ca0098887c0439b14b749b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0x289471a08169a405be2c74133⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2112 : MoveTable := (.node moves1Part2110 moves1Part2111)
/-- Generated certificate helper. -/
noncomputable def moves1Part2113 : MoveTable := (.leaf (⟨6, 1,
    (3, 0, 0), ((-3, 0, 4), (0, -5, 0), (-4, 0, -3)), 0x39, 0, 0xc43b1e048caa83a285882d,
    0x24a230d643c42e82a6d7c988⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)),
    0xe1, 0, 0xe652c8573c418c18d02503, 0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2115 : MoveTable := (.node moves1Part2113 moves1Part2114)
/-- Generated certificate helper. -/
noncomputable def moves1Part2116 : MoveTable := (.node moves1Part2112 moves1Part2115)
/-- Generated certificate helper. -/
noncomputable def moves1Part2117 : MoveTable := (.leaf (⟨9,
    4, (0, 2, 0), ((5, 0, 0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x180e452d0973d8d894d098452⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)),
    0x72, 0, 0x2302080530c27525cd5a1ec, 0x5216919c04635cf14a6134225⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2119 : MoveTable := (.node moves1Part2117 moves1Part2118)
/-- Generated certificate helper. -/
noncomputable def moves1Part2120 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2122 : MoveTable := (.node moves1Part2120 moves1Part2121)
/-- Generated certificate helper. -/
noncomputable def moves1Part2123 : MoveTable := (.node moves1Part2119 moves1Part2122)
/-- Generated certificate helper. -/
noncomputable def moves1Part2124 : MoveTable := (.node moves1Part2116 moves1Part2123)
/-- Generated certificate helper. -/
noncomputable def moves1Part2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2127 : MoveTable := (.node moves1Part2125 moves1Part2126)
/-- Generated certificate helper. -/
noncomputable def moves1Part2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2129 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2130 : MoveTable := (.node moves1Part2128 moves1Part2129)
/-- Generated certificate helper. -/
noncomputable def moves1Part2131 : MoveTable := (.node moves1Part2127 moves1Part2130)
/-- Generated certificate helper. -/
noncomputable def moves1Part2132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2133 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2134 : MoveTable := (.node moves1Part2132 moves1Part2133)
/-- Generated certificate helper. -/
noncomputable def moves1Part2135 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2137 : MoveTable := (.node moves1Part2135 moves1Part2136)
/-- Generated certificate helper. -/
noncomputable def moves1Part2138 : MoveTable := (.node moves1Part2134 moves1Part2137)
/-- Generated certificate helper. -/
noncomputable def moves1Part2139 : MoveTable := (.node moves1Part2131 moves1Part2138)
/-- Generated certificate helper. -/
noncomputable def moves1Part2140 : MoveTable := (.node moves1Part2124 moves1Part2139)
/-- Generated certificate helper. -/
noncomputable def moves1Part2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2143 : MoveTable := (.node moves1Part2141 moves1Part2142)
/-- Generated certificate helper. -/
noncomputable def moves1Part2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2146 : MoveTable := (.node moves1Part2144 moves1Part2145)
/-- Generated certificate helper. -/
noncomputable def moves1Part2147 : MoveTable := (.node moves1Part2143 moves1Part2146)
/-- Generated certificate helper. -/
noncomputable def moves1Part2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2150 : MoveTable := (.node moves1Part2148 moves1Part2149)
/-- Generated certificate helper. -/
noncomputable def moves1Part2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2153 : MoveTable := (.node moves1Part2151 moves1Part2152)
/-- Generated certificate helper. -/
noncomputable def moves1Part2154 : MoveTable := (.node moves1Part2150 moves1Part2153)
/-- Generated certificate helper. -/
noncomputable def moves1Part2155 : MoveTable := (.node moves1Part2147 moves1Part2154)
/-- Generated certificate helper. -/
noncomputable def moves1Part2156 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2158 : MoveTable := (.node moves1Part2156 moves1Part2157)
/-- Generated certificate helper. -/
noncomputable def moves1Part2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2161 : MoveTable := (.node moves1Part2159 moves1Part2160)
/-- Generated certificate helper. -/
noncomputable def moves1Part2162 : MoveTable := (.node moves1Part2158 moves1Part2161)
/-- Generated certificate helper. -/
noncomputable def moves1Part2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2165 : MoveTable := (.node moves1Part2163 moves1Part2164)
/-- Generated certificate helper. -/
noncomputable def moves1Part2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2168 : MoveTable := (.node moves1Part2166 moves1Part2167)
/-- Generated certificate helper. -/
noncomputable def moves1Part2169 : MoveTable := (.node moves1Part2165 moves1Part2168)
/-- Generated certificate helper. -/
noncomputable def moves1Part2170 : MoveTable := (.node moves1Part2162 moves1Part2169)
/-- Generated certificate helper. -/
noncomputable def moves1Part2171 : MoveTable := (.node moves1Part2155 moves1Part2170)
/-- Generated certificate helper. -/
noncomputable def moves1Part2172 : MoveTable := (.node moves1Part2140 moves1Part2171)
/-- Generated certificate helper. -/
noncomputable def moves1Part2173 : MoveTable := (.node moves1Part2109 moves1Part2172)
/-- Generated certificate helper. -/
noncomputable def moves1Part2174 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, -8, 0), (-8, 15,
    0), (0, 0, 17)), 0xe1, 0x11163, 0,
    0x8aa621ad8d74801290e67c109⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2175 : MoveTable := (.leaf (⟨6, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8, 0,
    15)), 0x6c, 0x18a54, 0, 0x4818e5c0d1792621b42a3a0b2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2176 : MoveTable := (.node moves1Part2174 moves1Part2175)
/-- Generated certificate helper. -/
noncomputable def moves1Part2177 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((15,
    0, -8), (0, -17, 0), (-8, 0, -15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2178 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0,
    0x1b16d8cd42005d2425f0398a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2179 : MoveTable := (.node moves1Part2177 moves1Part2178)
/-- Generated certificate helper. -/
noncomputable def moves1Part2180 : MoveTable := (.node moves1Part2176 moves1Part2179)
/-- Generated certificate helper. -/
noncomputable def moves1Part2181 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, 12, 12), (12,
    8, -9), (-12, 9, -8)), 0x4e, 0xbb10, 0, 0x681822ccf24988a5c51078dc1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2182 : MoveTable := (.leaf (⟨0, 6, (1, 0,
    0), ((1, 12, -12), (-12, 9, 8), (12, 8, 9)), 0x27, 0x108e9, 0, 0x7b8a700a301a92162da834893⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2183 : MoveTable := (.node moves1Part2181 moves1Part2182)
/-- Generated certificate helper. -/
noncomputable def moves1Part2184 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, -12, 12), (12, -8,
    -9), (-12, -9, -8)), 0xe4, 0x19115,
    0, 0x29e726b00222926705e344171⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2185 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, -12, -12), (-12,
    -9, 8), (12,
    -8, 9)), 0x72, 0x22ec, 0, 0x4450795c74846a24cd26a18b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2186 : MoveTable := (.node moves1Part2184 moves1Part2185)
/-- Generated certificate helper. -/
noncomputable def moves1Part2187 : MoveTable := (.node moves1Part2183 moves1Part2186)
/-- Generated certificate helper. -/
noncomputable def moves1Part2188 : MoveTable := (.node moves1Part2180 moves1Part2187)
/-- Generated certificate helper. -/
noncomputable def moves1Part2189 : MoveTable := (.leaf (⟨7,
    10, (15, 0, 0), ((-9, 12, 8), (8, 12, -9), (12, 1, 12)), 0xc9, 0x2a63, 0,
    0x6ccae53c8b89e426192018608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2190 : MoveTable := (.leaf (⟨8, 15, (2, 0, 0), ((9, -12, 8), (12, 1,
    -12), (8, 12,
    9)), 0xc6, 0x2959, 0, 0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2191 : MoveTable := (.node moves1Part2189 moves1Part2190)
/-- Generated certificate helper. -/
noncomputable def moves1Part2192 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9,
    8, 12), (12, 12, 1), (-8, 9, -12)), 0x87, 0x1a14c, 0, 0x7214093d869c08159db112465⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2193 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (8, -9, -12)), 0x2d, 0x1306c, 0,
    0x33d920214e84c243ae2d488a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2194 : MoveTable := (.node moves1Part2192 moves1Part2193)
/-- Generated certificate helper. -/
noncomputable def moves1Part2195 : MoveTable := (.node moves1Part2191 moves1Part2194)
/-- Generated certificate helper. -/
noncomputable def moves1Part2196 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9, -8, 12), (12,
    -12, 1), (-8, -9, -12)), 0x78, 0x13948, 0, 0x931e67290020670194496c567⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2197 : MoveTable := (.leaf (⟨6, 9, (2,
    0, 0), ((9, 8, 12), (-12, 12, 1), (8, 9, -12)), 0xd2, 0x1a868, 0,
    0x290e331f20921328d228b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2198 : MoveTable := (.node moves1Part2196 moves1Part2197)
/-- Generated certificate helper. -/
noncomputable def moves1Part2199 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, -12, 8), (8,
    -12, -9),
    (12, -1, 12)), 0x9c, 0x10665, 0, 0x511eb6966e90a278206148186⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2200 : MoveTable := (.leaf (⟨8, 9, (2, 0, 0), ((9,
    12, 8), (-12, 1, 12), (8, -12, 9)), 0xc6, 0x13305, 0, 0x61a4f501c80c0934c4a71ac4d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2201 : MoveTable := (.node moves1Part2199 moves1Part2200)
/-- Generated certificate helper. -/
noncomputable def moves1Part2202 : MoveTable := (.node moves1Part2198 moves1Part2201)
/-- Generated certificate helper. -/
noncomputable def moves1Part2203 : MoveTable := (.node moves1Part2195 moves1Part2202)
/-- Generated certificate helper. -/
noncomputable def moves1Part2204 : MoveTable := (.node moves1Part2188 moves1Part2203)
/-- Generated certificate helper. -/
noncomputable def moves1Part2205 : MoveTable := (.leaf (⟨9, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15,
    -8)), 0xb1, 0x2508b, 0, 0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2206 : MoveTable := (.leaf (⟨9, 16, (0, 2, 0), ((17, 0, 0),
    (0, -8, -15), (0, 15, -8)), 0x1b, 0x2c688, 0, 0x200e39ca30104c54358953dcb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2207 : MoveTable := (.node moves1Part2205 moves1Part2206)
/-- Generated certificate helper. -/
noncomputable def moves1Part2208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2209 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2210 : MoveTable := (.node moves1Part2208 moves1Part2209)
/-- Generated certificate helper. -/
noncomputable def moves1Part2211 : MoveTable := (.node moves1Part2207 moves1Part2210)
/-- Generated certificate helper. -/
noncomputable def moves1Part2212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2214 : MoveTable := (.node moves1Part2212 moves1Part2213)
/-- Generated certificate helper. -/
noncomputable def moves1Part2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2217 : MoveTable := (.node moves1Part2215 moves1Part2216)
/-- Generated certificate helper. -/
noncomputable def moves1Part2218 : MoveTable := (.node moves1Part2214 moves1Part2217)
/-- Generated certificate helper. -/
noncomputable def moves1Part2219 : MoveTable := (.node moves1Part2211 moves1Part2218)
/-- Generated certificate helper. -/
noncomputable def moves1Part2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2222 : MoveTable := (.node moves1Part2220 moves1Part2221)
/-- Generated certificate helper. -/
noncomputable def moves1Part2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2224 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2225 : MoveTable := (.node moves1Part2223 moves1Part2224)
/-- Generated certificate helper. -/
noncomputable def moves1Part2226 : MoveTable := (.node moves1Part2222 moves1Part2225)
/-- Generated certificate helper. -/
noncomputable def moves1Part2227 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2229 : MoveTable := (.node moves1Part2227 moves1Part2228)
/-- Generated certificate helper. -/
noncomputable def moves1Part2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2232 : MoveTable := (.node moves1Part2230 moves1Part2231)
/-- Generated certificate helper. -/
noncomputable def moves1Part2233 : MoveTable := (.node moves1Part2229 moves1Part2232)
/-- Generated certificate helper. -/
noncomputable def moves1Part2234 : MoveTable := (.node moves1Part2226 moves1Part2233)
/-- Generated certificate helper. -/
noncomputable def moves1Part2235 : MoveTable := (.node moves1Part2219 moves1Part2234)
/-- Generated certificate helper. -/
noncomputable def moves1Part2236 : MoveTable := (.node moves1Part2204 moves1Part2235)
/-- Generated certificate helper. -/
noncomputable def moves1Part2237 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (18, -1, 6)), 0x8d, 0x21a13, 0x8a880417a4ad80d67730c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2238 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0),
    ((-1, 18, -6), (-6, -6, -17), (-18, 1, 6)), 0x27, 0xca83, 0x144044224bda51c0eb71988, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2239 : MoveTable := (.node moves1Part2237 moves1Part2238)
/-- Generated certificate helper. -/
noncomputable def moves1Part2240 : MoveTable := (.leaf (⟨7, 1, (18, 0, 0), ((-1, 6, 18), (18, 6,
    -1), (-6, 17, -6)), 0xd8, 0x1c350,
    0x1c602e240a46a820457b587, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2241 : MoveTable := (.leaf (⟨8, 5, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (18, 6,
    1)), 0xe4, 0x210ea, 0x8a788b1681215c0e3621c6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2242 : MoveTable := (.node moves1Part2240 moves1Part2241)
/-- Generated certificate helper. -/
noncomputable def moves1Part2243 : MoveTable := (.node moves1Part2239 moves1Part2242)
/-- Generated certificate helper. -/
noncomputable def moves1Part2244 : MoveTable := (.leaf (⟨7, 1, (18, 0, 0),
    ((-1, -6, 18), (18, -6, -1), (-6, -17, -6)), 0x8d, 0x23151, 0xce1a8298900b116083b58f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2245 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, 6, 18), (-6, -17,
    6), (18, -6, 1)), 0xe4, 0xd423,
    0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2246 : MoveTable := (.node moves1Part2244 moves1Part2245)
/-- Generated certificate helper. -/
noncomputable def moves1Part2247 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 18, -6), (6, -6,
    -17),
    (18, 1, 6)), 0xd8, 0xc615, 0x1442b5e91062059e03430ce, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2248 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1,
    -18, -6), (-6, 6, -17), (-18, -1, 6)), 0x72, 0x21685, 0x8a6952f088113ac704198e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2249 : MoveTable := (.node moves1Part2247 moves1Part2248)
/-- Generated certificate helper. -/
noncomputable def moves1Part2250 : MoveTable := (.node moves1Part2246 moves1Part2249)
/-- Generated certificate helper. -/
noncomputable def moves1Part2251 : MoveTable := (.node moves1Part2243 moves1Part2250)
/-- Generated certificate helper. -/
noncomputable def moves1Part2252 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((-17, 6, 6), (6, -1,
    18), (-6, -18, 1)), 0x4e,
    0xbb10, 0x87609c102c692c606435ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2253 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, 6, -6), (-6,
    -18,
    -1), (6, -1, -18)), 0x27, 0x108e9, 0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2254 : MoveTable := (.node moves1Part2252 moves1Part2253)
/-- Generated certificate helper. -/
noncomputable def moves1Part2255 : MoveTable := (.leaf (⟨0, 9, (10,
    0, 0), ((-17, -6, 6), (6, 1, 18), (-6, 18, 1)), 0xe4, 0x19115, 0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2256 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (6, 1, -18)), 0x72, 0x22ec,
    0x87609c102c692c606435ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2257 : MoveTable := (.node moves1Part2255 moves1Part2256)
/-- Generated certificate helper. -/
noncomputable def moves1Part2258 : MoveTable := (.node moves1Part2254 moves1Part2257)
/-- Generated certificate helper. -/
noncomputable def moves1Part2259 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, 10, 6), (10,
    -6, -15), (-6, 15, -10)), 0xe1, 0x1888d, 0x20b09146644a968de83b802, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2260 : MoveTable := (.leaf (⟨7, 19, (5,
    0, 0), ((-15, -6, 10), (-10, 15, -6), (6, 10, 15)), 0x36, 0x18561, 0x20b628a1492267b503708e0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2261 : MoveTable := (.node moves1Part2259 moves1Part2260)
/-- Generated certificate helper. -/
noncomputable def moves1Part2262 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, 6, -10), (6,
    -10, -15), (10, 15, -6)), 0x39,
    0xa12b, 0x20f244ad01d280adcc1186a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2263 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, 10, 6), (-6,
    -15,
    10), (-10, -6, -15)), 0x2d, 0x11ac4, 0x2085122f3b8c362c49005a5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2264 : MoveTable := (.node moves1Part2262 moves1Part2263)
/-- Generated certificate helper. -/
noncomputable def moves1Part2265 : MoveTable := (.node moves1Part2261 moves1Part2264)
/-- Generated certificate helper. -/
noncomputable def moves1Part2266 : MoveTable := (.node moves1Part2258 moves1Part2265)
/-- Generated certificate helper. -/
noncomputable def moves1Part2267 : MoveTable := (.node moves1Part2251 moves1Part2266)
/-- Generated certificate helper. -/
noncomputable def moves1Part2268 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15, -10)), 0x1e,
    0x3a8c, 0x1702a591518247a1a313807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2269 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, -6, -10), (6,
    10,
    -15), (10, -15, -6)), 0x93, 0x11728, 0x1f04a0072b4917302b51862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2270 : MoveTable := (.node moves1Part2268 moves1Part2269)
/-- Generated certificate helper. -/
noncomputable def moves1Part2271 : MoveTable := (.leaf (⟨7, 19,
    (5, 0, 0), ((-15, 6, 10), (-10, -15, -6), (6, -10, 15)), 0x63, 0x3362,
    0x170899242858a40ded008ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2272 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (-10,
    6, -15)), 0xd2, 0xa8c5, 0x11030cee8bd441258b285a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2273 : MoveTable := (.node moves1Part2271 moves1Part2272)
/-- Generated certificate helper. -/
noncomputable def moves1Part2274 : MoveTable := (.node moves1Part2270 moves1Part2273)
/-- Generated certificate helper. -/
noncomputable def moves1Part2275 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2277 : MoveTable := (.node moves1Part2275 moves1Part2276)
/-- Generated certificate helper. -/
noncomputable def moves1Part2278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2280 : MoveTable := (.node moves1Part2278 moves1Part2279)
/-- Generated certificate helper. -/
noncomputable def moves1Part2281 : MoveTable := (.node moves1Part2277 moves1Part2280)
/-- Generated certificate helper. -/
noncomputable def moves1Part2282 : MoveTable := (.node moves1Part2274 moves1Part2281)
/-- Generated certificate helper. -/
noncomputable def moves1Part2283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2284 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2285 : MoveTable := (.node moves1Part2283 moves1Part2284)
/-- Generated certificate helper. -/
noncomputable def moves1Part2286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2287 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2288 : MoveTable := (.node moves1Part2286 moves1Part2287)
/-- Generated certificate helper. -/
noncomputable def moves1Part2289 : MoveTable := (.node moves1Part2285 moves1Part2288)
/-- Generated certificate helper. -/
noncomputable def moves1Part2290 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2292 : MoveTable := (.node moves1Part2290 moves1Part2291)
/-- Generated certificate helper. -/
noncomputable def moves1Part2293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2295 : MoveTable := (.node moves1Part2293 moves1Part2294)
/-- Generated certificate helper. -/
noncomputable def moves1Part2296 : MoveTable := (.node moves1Part2292 moves1Part2295)
/-- Generated certificate helper. -/
noncomputable def moves1Part2297 : MoveTable := (.node moves1Part2289 moves1Part2296)
/-- Generated certificate helper. -/
noncomputable def moves1Part2298 : MoveTable := (.node moves1Part2282 moves1Part2297)
/-- Generated certificate helper. -/
noncomputable def moves1Part2299 : MoveTable := (.node moves1Part2267 moves1Part2298)
/-- Generated certificate helper. -/
noncomputable def moves1Part2300 : MoveTable := (.node moves1Part2236 moves1Part2299)
/-- Generated certificate helper. -/
noncomputable def moves1Part2301 : MoveTable := (.node moves1Part2173 moves1Part2300)
/-- Generated certificate helper. -/
noncomputable def moves1Part2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1,
    -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x795030442b53a0994d84688c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2303 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)),
    0, 0x13305, 0x1cb782216353019c8241945, 0x534011113092d0f638b31c4c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2304 : MoveTable := (.node moves1Part2302 moves1Part2303)
/-- Generated certificate helper. -/
noncomputable def moves1Part2305 : MoveTable := (.leaf (⟨7, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1,
    2)), 0, 0x13948, 0x1cb6452f801a120c473150a, 0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2307 : MoveTable := (.node moves1Part2305 moves1Part2306)
/-- Generated certificate helper. -/
noncomputable def moves1Part2308 : MoveTable := (.node moves1Part2304 moves1Part2307)
/-- Generated certificate helper. -/
noncomputable def moves1Part2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2310 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2311 : MoveTable := (.node moves1Part2309 moves1Part2310)
/-- Generated certificate helper. -/
noncomputable def moves1Part2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2314 : MoveTable := (.node moves1Part2312 moves1Part2313)
/-- Generated certificate helper. -/
noncomputable def moves1Part2315 : MoveTable := (.node moves1Part2311 moves1Part2314)
/-- Generated certificate helper. -/
noncomputable def moves1Part2316 : MoveTable := (.node moves1Part2308 moves1Part2315)
/-- Generated certificate helper. -/
noncomputable def moves1Part2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2319 : MoveTable := (.node moves1Part2317 moves1Part2318)
/-- Generated certificate helper. -/
noncomputable def moves1Part2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2322 : MoveTable := (.node moves1Part2320 moves1Part2321)
/-- Generated certificate helper. -/
noncomputable def moves1Part2323 : MoveTable := (.node moves1Part2319 moves1Part2322)
/-- Generated certificate helper. -/
noncomputable def moves1Part2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2325 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2326 : MoveTable := (.node moves1Part2324 moves1Part2325)
/-- Generated certificate helper. -/
noncomputable def moves1Part2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2329 : MoveTable := (.node moves1Part2327 moves1Part2328)
/-- Generated certificate helper. -/
noncomputable def moves1Part2330 : MoveTable := (.node moves1Part2326 moves1Part2329)
/-- Generated certificate helper. -/
noncomputable def moves1Part2331 : MoveTable := (.node moves1Part2323 moves1Part2330)
/-- Generated certificate helper. -/
noncomputable def moves1Part2332 : MoveTable := (.node moves1Part2316 moves1Part2331)
/-- Generated certificate helper. -/
noncomputable def moves1Part2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2335 : MoveTable := (.node moves1Part2333 moves1Part2334)
/-- Generated certificate helper. -/
noncomputable def moves1Part2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2337 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2338 : MoveTable := (.node moves1Part2336 moves1Part2337)
/-- Generated certificate helper. -/
noncomputable def moves1Part2339 : MoveTable := (.node moves1Part2335 moves1Part2338)
/-- Generated certificate helper. -/
noncomputable def moves1Part2340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2341 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2342 : MoveTable := (.node moves1Part2340 moves1Part2341)
/-- Generated certificate helper. -/
noncomputable def moves1Part2343 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2345 : MoveTable := (.node moves1Part2343 moves1Part2344)
/-- Generated certificate helper. -/
noncomputable def moves1Part2346 : MoveTable := (.node moves1Part2342 moves1Part2345)
/-- Generated certificate helper. -/
noncomputable def moves1Part2347 : MoveTable := (.node moves1Part2339 moves1Part2346)
/-- Generated certificate helper. -/
noncomputable def moves1Part2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2350 : MoveTable := (.node moves1Part2348 moves1Part2349)
/-- Generated certificate helper. -/
noncomputable def moves1Part2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2353 : MoveTable := (.node moves1Part2351 moves1Part2352)
/-- Generated certificate helper. -/
noncomputable def moves1Part2354 : MoveTable := (.node moves1Part2350 moves1Part2353)
/-- Generated certificate helper. -/
noncomputable def moves1Part2355 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2356 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2357 : MoveTable := (.node moves1Part2355 moves1Part2356)
/-- Generated certificate helper. -/
noncomputable def moves1Part2358 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2360 : MoveTable := (.node moves1Part2358 moves1Part2359)
/-- Generated certificate helper. -/
noncomputable def moves1Part2361 : MoveTable := (.node moves1Part2357 moves1Part2360)
/-- Generated certificate helper. -/
noncomputable def moves1Part2362 : MoveTable := (.node moves1Part2354 moves1Part2361)
/-- Generated certificate helper. -/
noncomputable def moves1Part2363 : MoveTable := (.node moves1Part2347 moves1Part2362)
/-- Generated certificate helper. -/
noncomputable def moves1Part2364 : MoveTable := (.node moves1Part2332 moves1Part2363)
/-- Generated certificate helper. -/
noncomputable def moves1Part2365 : MoveTable := (.leaf (⟨3, 2, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x40c24114ea6c8c08b9697cd90⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)),
    0xc6, 0, 0x8661c0f1a545741115844d, 0x20d66124a089dc1541b393d0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2367 : MoveTable := (.node moves1Part2365 moves1Part2366)
/-- Generated certificate helper. -/
noncomputable def moves1Part2368 : MoveTable := (.leaf (⟨6, 3, (2,
    0, 0), ((3, 0, -4), (-4, 0, -3), (0, 5, 0)), 0x9c, 0, 0xe62bd615088e8362c40069,
    0x22026281271c04f92e2c6cdca⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4, -3,
    0)), 0x87, 0, 0xc44bca7530608c10e13561, 0x280495988309dd17cd9042a4d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2370 : MoveTable := (.node moves1Part2368 moves1Part2369)
/-- Generated certificate helper. -/
noncomputable def moves1Part2371 : MoveTable := (.node moves1Part2367 moves1Part2370)
/-- Generated certificate helper. -/
noncomputable def moves1Part2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x180e452d0973d8d894d098452⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)),
    0x27, 0, 0x2112840438c465a1ec525cd, 0x5a548118259c6501b9803bda4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2374 : MoveTable := (.node moves1Part2372 moves1Part2373)
/-- Generated certificate helper. -/
noncomputable def moves1Part2375 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2377 : MoveTable := (.node moves1Part2375 moves1Part2376)
/-- Generated certificate helper. -/
noncomputable def moves1Part2378 : MoveTable := (.node moves1Part2374 moves1Part2377)
/-- Generated certificate helper. -/
noncomputable def moves1Part2379 : MoveTable := (.node moves1Part2371 moves1Part2378)
/-- Generated certificate helper. -/
noncomputable def moves1Part2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2382 : MoveTable := (.node moves1Part2380 moves1Part2381)
/-- Generated certificate helper. -/
noncomputable def moves1Part2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2384 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2385 : MoveTable := (.node moves1Part2383 moves1Part2384)
/-- Generated certificate helper. -/
noncomputable def moves1Part2386 : MoveTable := (.node moves1Part2382 moves1Part2385)
/-- Generated certificate helper. -/
noncomputable def moves1Part2387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2388 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2389 : MoveTable := (.node moves1Part2387 moves1Part2388)
/-- Generated certificate helper. -/
noncomputable def moves1Part2390 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2392 : MoveTable := (.node moves1Part2390 moves1Part2391)
/-- Generated certificate helper. -/
noncomputable def moves1Part2393 : MoveTable := (.node moves1Part2389 moves1Part2392)
/-- Generated certificate helper. -/
noncomputable def moves1Part2394 : MoveTable := (.node moves1Part2386 moves1Part2393)
/-- Generated certificate helper. -/
noncomputable def moves1Part2395 : MoveTable := (.node moves1Part2379 moves1Part2394)
/-- Generated certificate helper. -/
noncomputable def moves1Part2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2398 : MoveTable := (.node moves1Part2396 moves1Part2397)
/-- Generated certificate helper. -/
noncomputable def moves1Part2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2401 : MoveTable := (.node moves1Part2399 moves1Part2400)
/-- Generated certificate helper. -/
noncomputable def moves1Part2402 : MoveTable := (.node moves1Part2398 moves1Part2401)
/-- Generated certificate helper. -/
noncomputable def moves1Part2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2405 : MoveTable := (.node moves1Part2403 moves1Part2404)
/-- Generated certificate helper. -/
noncomputable def moves1Part2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2408 : MoveTable := (.node moves1Part2406 moves1Part2407)
/-- Generated certificate helper. -/
noncomputable def moves1Part2409 : MoveTable := (.node moves1Part2405 moves1Part2408)
/-- Generated certificate helper. -/
noncomputable def moves1Part2410 : MoveTable := (.node moves1Part2402 moves1Part2409)
/-- Generated certificate helper. -/
noncomputable def moves1Part2411 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2413 : MoveTable := (.node moves1Part2411 moves1Part2412)
/-- Generated certificate helper. -/
noncomputable def moves1Part2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2416 : MoveTable := (.node moves1Part2414 moves1Part2415)
/-- Generated certificate helper. -/
noncomputable def moves1Part2417 : MoveTable := (.node moves1Part2413 moves1Part2416)
/-- Generated certificate helper. -/
noncomputable def moves1Part2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2420 : MoveTable := (.node moves1Part2418 moves1Part2419)
/-- Generated certificate helper. -/
noncomputable def moves1Part2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2423 : MoveTable := (.node moves1Part2421 moves1Part2422)
/-- Generated certificate helper. -/
noncomputable def moves1Part2424 : MoveTable := (.node moves1Part2420 moves1Part2423)
/-- Generated certificate helper. -/
noncomputable def moves1Part2425 : MoveTable := (.node moves1Part2417 moves1Part2424)
/-- Generated certificate helper. -/
noncomputable def moves1Part2426 : MoveTable := (.node moves1Part2410 moves1Part2425)
/-- Generated certificate helper. -/
noncomputable def moves1Part2427 : MoveTable := (.node moves1Part2395 moves1Part2426)
/-- Generated certificate helper. -/
noncomputable def moves1Part2428 : MoveTable := (.node moves1Part2364 moves1Part2427)
/-- Generated certificate helper. -/
noncomputable def moves1Part2429 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4, 0xa12b, 0,
    0x6ad8312a7193820214c783d28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2430 : MoveTable := (.leaf (⟨4, 2, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (8, 0,
    -15)), 0x93, 0x3a8c, 0, 0x51ded44c3260e05238c902c51⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2431 : MoveTable := (.node moves1Part2429 moves1Part2430)
/-- Generated certificate helper. -/
noncomputable def moves1Part2432 : MoveTable := (.leaf (⟨0, 1, (8, 0, 0), ((15,
    0, -8), (0, 17, 0), (8, 0, 15)), 0x93, 0x3a8c, 0, 0x8c0cb7018923c5368d4141e45⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2433 : MoveTable := (.leaf (⟨10,
    2, (8, 0, 0), ((15, -8, 0), (0, 0, 17), (-8, -15, 0)), 0xd2, 0x1832a, 0,
    0xc9137b54728e0c5a62e11006⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2434 : MoveTable := (.node moves1Part2432 moves1Part2433)
/-- Generated certificate helper. -/
noncomputable def moves1Part2435 : MoveTable := (.node moves1Part2431 moves1Part2434)
/-- Generated certificate helper. -/
noncomputable def moves1Part2436 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 12, 12), (12, -9,
    8), (-12, -8, 9)), 0x72, 0x19942, 0, 0x996470344c490ca43d6e88603⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2437 : MoveTable := (.leaf (⟨10, 7, (16, 0,
    0), ((-1, -12, 12), (12, -9, -8), (12, 8, 9)), 0x72, 0x8ae2, 0,
    0x8488608daf12d009aa293b8ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2438 : MoveTable := (.node moves1Part2436 moves1Part2437)
/-- Generated certificate helper. -/
noncomputable def moves1Part2439 : MoveTable := (.leaf (⟨2, 7, (16, 0, 0), ((-1, 12, -12), (12,
    -8,
    -9), (12, 9, 8)), 0x4e, 0x1754, 0, 0x185ed940c41216089e655312e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2440 : MoveTable := (.leaf (⟨5, 6, (1, 0, 0),
    ((1, -12, -12), (-12, 8, -9), (12, 9, -8)), 0x4e, 0x10665, 0,
    0x2bcee8820248c2a3348c9ae48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2441 : MoveTable := (.node moves1Part2439 moves1Part2440)
/-- Generated certificate helper. -/
noncomputable def moves1Part2442 : MoveTable := (.node moves1Part2438 moves1Part2441)
/-- Generated certificate helper. -/
noncomputable def moves1Part2443 : MoveTable := (.node moves1Part2435 moves1Part2442)
/-- Generated certificate helper. -/
noncomputable def moves1Part2444 : MoveTable := (.leaf (⟨11, 11, (2, 0, 0), ((9, -12,
    -8), (-8, -12, 9), (12, 1, 12)), 0x9c, 0x18ab, 0, 0x8b0925c0aa699c399d01101e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2445 : MoveTable := (.leaf (⟨7,
    12, (2, 0, 0), ((9, -12, 8), (8, 12, 9), (-12, -1, 12)), 0x9c, 0x13948, 0,
    0x4cc488bc720b88d040cb3954c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2446 : MoveTable := (.node moves1Part2444 moves1Part2445)
/-- Generated certificate helper. -/
noncomputable def moves1Part2447 : MoveTable := (.leaf (⟨7, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1),
    (-8, 9, -12)), 0x87, 0x1a14c, 0, 0x7214093d869c08159db112465⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2448 : MoveTable := (.leaf (⟨10, 10, (2, 0, 0),
    ((9, -8, 12), (-8, 9, 12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x2b5d32296f944471a60c41820⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2449 : MoveTable := (.node moves1Part2447 moves1Part2448)
/-- Generated certificate helper. -/
noncomputable def moves1Part2450 : MoveTable := (.node moves1Part2446 moves1Part2449)
/-- Generated certificate helper. -/
noncomputable def moves1Part2451 : MoveTable := (.leaf (⟨9, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2,
    0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2452 : MoveTable := (.leaf (⟨9, 13, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (12, -12, -1)), 0xb4, 0xb82a, 0, 0x1a12c135d02823231d619bc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2453 : MoveTable := (.node moves1Part2451 moves1Part2452)
/-- Generated certificate helper. -/
noncomputable def moves1Part2454 : MoveTable := (.leaf (⟨4, 14,
    (15, 0, 0), ((-9, -12, 8), (-12, 1, -12), (8, -12, -9)), 0xc6, 0x14e5, 0,
    0x59da96062f99a0392802411c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2455 : MoveTable := (.leaf (⟨9, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12,
    -1, -12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2456 : MoveTable := (.node moves1Part2454 moves1Part2455)
/-- Generated certificate helper. -/
noncomputable def moves1Part2457 : MoveTable := (.node moves1Part2453 moves1Part2456)
/-- Generated certificate helper. -/
noncomputable def moves1Part2458 : MoveTable := (.node moves1Part2450 moves1Part2457)
/-- Generated certificate helper. -/
noncomputable def moves1Part2459 : MoveTable := (.node moves1Part2443 moves1Part2458)
/-- Generated certificate helper. -/
noncomputable def moves1Part2460 : MoveTable := (.leaf (⟨8, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2461 : MoveTable := (.leaf (⟨9, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15,
    8)), 0x4e, 0x25650, 0, 0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2462 : MoveTable := (.node moves1Part2460 moves1Part2461)
/-- Generated certificate helper. -/
noncomputable def moves1Part2463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2464 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2465 : MoveTable := (.node moves1Part2463 moves1Part2464)
/-- Generated certificate helper. -/
noncomputable def moves1Part2466 : MoveTable := (.node moves1Part2462 moves1Part2465)
/-- Generated certificate helper. -/
noncomputable def moves1Part2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2469 : MoveTable := (.node moves1Part2467 moves1Part2468)
/-- Generated certificate helper. -/
noncomputable def moves1Part2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2472 : MoveTable := (.node moves1Part2470 moves1Part2471)
/-- Generated certificate helper. -/
noncomputable def moves1Part2473 : MoveTable := (.node moves1Part2469 moves1Part2472)
/-- Generated certificate helper. -/
noncomputable def moves1Part2474 : MoveTable := (.node moves1Part2466 moves1Part2473)
/-- Generated certificate helper. -/
noncomputable def moves1Part2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2476 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2477 : MoveTable := (.node moves1Part2475 moves1Part2476)
/-- Generated certificate helper. -/
noncomputable def moves1Part2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2480 : MoveTable := (.node moves1Part2478 moves1Part2479)
/-- Generated certificate helper. -/
noncomputable def moves1Part2481 : MoveTable := (.node moves1Part2477 moves1Part2480)
/-- Generated certificate helper. -/
noncomputable def moves1Part2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2484 : MoveTable := (.node moves1Part2482 moves1Part2483)
/-- Generated certificate helper. -/
noncomputable def moves1Part2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2487 : MoveTable := (.node moves1Part2485 moves1Part2486)
/-- Generated certificate helper. -/
noncomputable def moves1Part2488 : MoveTable := (.node moves1Part2484 moves1Part2487)
/-- Generated certificate helper. -/
noncomputable def moves1Part2489 : MoveTable := (.node moves1Part2481 moves1Part2488)
/-- Generated certificate helper. -/
noncomputable def moves1Part2490 : MoveTable := (.node moves1Part2474 moves1Part2489)
/-- Generated certificate helper. -/
noncomputable def moves1Part2491 : MoveTable := (.node moves1Part2459 moves1Part2490)
/-- Generated certificate helper. -/
noncomputable def moves1Part2492 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4,
    0x23a42, 0xce884035a889809056bcec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2493 : MoveTable := (.leaf (⟨7, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17), (-18, 1, 6)), 0x27, 0xca83, 0x144044224bda51c0eb71988, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2494 : MoveTable := (.node moves1Part2492 moves1Part2493)
/-- Generated certificate helper. -/
noncomputable def moves1Part2495 : MoveTable := (.leaf (⟨4, 2, (18,
    0, 0), ((-1, 6, 18), (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0x1a70a2261a84e830045a5e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2496 : MoveTable := (.leaf (⟨9, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2497 : MoveTable := (.node moves1Part2495 moves1Part2496)
/-- Generated certificate helper. -/
noncomputable def moves1Part2498 : MoveTable := (.node moves1Part2494 moves1Part2497)
/-- Generated certificate helper. -/
noncomputable def moves1Part2499 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, 6, -18), (-18,
    6, 1), (-6, -17, -6)), 0xd8, 0x2b10a, 0xef1ac488140a09229331ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2500 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0),
    ((1, 6, 18), (18, -6, 1), (6, 17, -6)), 0x8d, 0x56a1, 0x104601e1341a3389d12a969, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2501 : MoveTable := (.node moves1Part2499 moves1Part2500)
/-- Generated certificate helper. -/
noncomputable def moves1Part2502 : MoveTable := (.leaf (⟨9, 6, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (-6, 6, 17)), 0xb1, 0x429d,
    0x1253b98d1822279a015a08a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2503 : MoveTable := (.leaf (⟨9, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18,
    -1, 6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2504 : MoveTable := (.node moves1Part2502 moves1Part2503)
/-- Generated certificate helper. -/
noncomputable def moves1Part2505 : MoveTable := (.node moves1Part2501 moves1Part2504)
/-- Generated certificate helper. -/
noncomputable def moves1Part2506 : MoveTable := (.node moves1Part2498 moves1Part2505)
/-- Generated certificate helper. -/
noncomputable def moves1Part2507 : MoveTable := (.leaf (⟨5, 9,
    (10, 0, 0), ((-17, 6, 6), (6, 18, -1), (-6, 1, -18)), 0x72, 0x19942, 0xe4701831242b2c2266a14f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2508 : MoveTable := (.leaf (⟨2, 8, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (-6, 1, 18)), 0x8d, 0x13a21,
    0xa603c6d40542890f062d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2509 : MoveTable := (.node moves1Part2507 moves1Part2508)
/-- Generated certificate helper. -/
noncomputable def moves1Part2510 : MoveTable := (.leaf (⟨10, 8, (9, 0, 0), ((17, 6, -6), (-6, -1,
    -18),
    (-6, 18, 1)), 0xb1, 0x1a14c, 0xc51a00a789a189c905b1c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2511 : MoveTable := (.leaf (⟨6, 10, (10, 0, 0), ((-17,
    -6, -6), (-6, -1, 18), (6, -18, 1)), 0x4e, 0x10665, 0xe4701831242b2c2266a14f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2512 : MoveTable := (.node moves1Part2510 moves1Part2511)
/-- Generated certificate helper. -/
noncomputable def moves1Part2513 : MoveTable := (.node moves1Part2509 moves1Part2512)
/-- Generated certificate helper. -/
noncomputable def moves1Part2514 : MoveTable := (.leaf (⟨5, 16, (14, 0, 0), ((15, 10, 6), (-10, 6,
    15), (6, -15, 10)), 0x1e, 0x3855,
    0x20c11da55c4ce5010f22461, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2515 : MoveTable := (.leaf (⟨7, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0x20f424e0696246396150cc2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2516 : MoveTable := (.node moves1Part2514 moves1Part2515)
/-- Generated certificate helper. -/
noncomputable def moves1Part2517 : MoveTable := (.leaf (⟨3, 14, (14, 0,
    0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0x22e2c08c01909129ed09c6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2518 : MoveTable := (.leaf (⟨4, 17, (14, 0, 0), ((15, -10, -6), (6,
    15, -10), (10, 6, 15)), 0x2d, 0x11ac4,
    0x2085122f3b8c362c49005a5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2519 : MoveTable := (.node moves1Part2517 moves1Part2518)
/-- Generated certificate helper. -/
noncomputable def moves1Part2520 : MoveTable := (.node moves1Part2516 moves1Part2519)
/-- Generated certificate helper. -/
noncomputable def moves1Part2521 : MoveTable := (.node moves1Part2513 moves1Part2520)
/-- Generated certificate helper. -/
noncomputable def moves1Part2522 : MoveTable := (.node moves1Part2506 moves1Part2521)
/-- Generated certificate helper. -/
noncomputable def moves1Part2523 : MoveTable := (.leaf (⟨10, 19, (14, 0, 0),
    ((15, -10, 6), (10, 6, -15), (-6, -15, -10)), 0x1e, 0x3a8c, 0x1702a591518247a1a313807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2524 : MoveTable := (.leaf (⟨7, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6), (-6, -10, 15)), 0x36, 0x1832a,
    0x1906ac463b8b15200f49023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2525 : MoveTable := (.node moves1Part2523 moves1Part2524)
/-- Generated certificate helper. -/
noncomputable def moves1Part2526 : MoveTable := (.leaf (⟨8, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b, 0x1d18158430128509af08ceb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2527 : MoveTable := (.leaf (⟨2, 17, (5, 0, 0),
    ((-15, -10, 6), (-6, 15, 10), (-10, 6, -15)), 0xd2, 0xa8c5, 0x11030cee8bd441258b285a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2528 : MoveTable := (.node moves1Part2526 moves1Part2527)
/-- Generated certificate helper. -/
noncomputable def moves1Part2529 : MoveTable := (.node moves1Part2525 moves1Part2528)
/-- Generated certificate helper. -/
noncomputable def moves1Part2530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2532 : MoveTable := (.node moves1Part2530 moves1Part2531)
/-- Generated certificate helper. -/
noncomputable def moves1Part2533 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2535 : MoveTable := (.node moves1Part2533 moves1Part2534)
/-- Generated certificate helper. -/
noncomputable def moves1Part2536 : MoveTable := (.node moves1Part2532 moves1Part2535)
/-- Generated certificate helper. -/
noncomputable def moves1Part2537 : MoveTable := (.node moves1Part2529 moves1Part2536)
/-- Generated certificate helper. -/
noncomputable def moves1Part2538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2539 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2540 : MoveTable := (.node moves1Part2538 moves1Part2539)
/-- Generated certificate helper. -/
noncomputable def moves1Part2541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2543 : MoveTable := (.node moves1Part2541 moves1Part2542)
/-- Generated certificate helper. -/
noncomputable def moves1Part2544 : MoveTable := (.node moves1Part2540 moves1Part2543)
/-- Generated certificate helper. -/
noncomputable def moves1Part2545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2547 : MoveTable := (.node moves1Part2545 moves1Part2546)
/-- Generated certificate helper. -/
noncomputable def moves1Part2548 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2550 : MoveTable := (.node moves1Part2548 moves1Part2549)
/-- Generated certificate helper. -/
noncomputable def moves1Part2551 : MoveTable := (.node moves1Part2547 moves1Part2550)
/-- Generated certificate helper. -/
noncomputable def moves1Part2552 : MoveTable := (.node moves1Part2544 moves1Part2551)
/-- Generated certificate helper. -/
noncomputable def moves1Part2553 : MoveTable := (.node moves1Part2537 moves1Part2552)
/-- Generated certificate helper. -/
noncomputable def moves1Part2554 : MoveTable := (.node moves1Part2522 moves1Part2553)
/-- Generated certificate helper. -/
noncomputable def moves1Part2555 : MoveTable := (.node moves1Part2491 moves1Part2554)
/-- Generated certificate helper. -/
noncomputable def moves1Part2556 : MoveTable := (.node moves1Part2428 moves1Part2555)
/-- Generated certificate helper. -/
noncomputable def moves1Part2557 : MoveTable := (.node moves1Part2301 moves1Part2556)
/-- Generated certificate helper. -/
noncomputable def moves1Part2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0,
    0x10665, 0x10d0ac714be0a28806638e4, 0x91d061308b4cdaa7ba2180065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2559 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0x43c65081718292e6b0d23cc44⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2560 : MoveTable := (.node moves1Part2558 moves1Part2559)
/-- Generated certificate helper. -/
noncomputable def moves1Part2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2),
    (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9, 0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2562 : MoveTable := (.leaf (⟨2,
    3, (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2563 : MoveTable := (.node moves1Part2561 moves1Part2562)
/-- Generated certificate helper. -/
noncomputable def moves1Part2564 : MoveTable := (.node moves1Part2560 moves1Part2563)
/-- Generated certificate helper. -/
noncomputable def moves1Part2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2567 : MoveTable := (.node moves1Part2565 moves1Part2566)
/-- Generated certificate helper. -/
noncomputable def moves1Part2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2570 : MoveTable := (.node moves1Part2568 moves1Part2569)
/-- Generated certificate helper. -/
noncomputable def moves1Part2571 : MoveTable := (.node moves1Part2567 moves1Part2570)
/-- Generated certificate helper. -/
noncomputable def moves1Part2572 : MoveTable := (.node moves1Part2564 moves1Part2571)
/-- Generated certificate helper. -/
noncomputable def moves1Part2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2574 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2575 : MoveTable := (.node moves1Part2573 moves1Part2574)
/-- Generated certificate helper. -/
noncomputable def moves1Part2576 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2578 : MoveTable := (.node moves1Part2576 moves1Part2577)
/-- Generated certificate helper. -/
noncomputable def moves1Part2579 : MoveTable := (.node moves1Part2575 moves1Part2578)
/-- Generated certificate helper. -/
noncomputable def moves1Part2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2582 : MoveTable := (.node moves1Part2580 moves1Part2581)
/-- Generated certificate helper. -/
noncomputable def moves1Part2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2585 : MoveTable := (.node moves1Part2583 moves1Part2584)
/-- Generated certificate helper. -/
noncomputable def moves1Part2586 : MoveTable := (.node moves1Part2582 moves1Part2585)
/-- Generated certificate helper. -/
noncomputable def moves1Part2587 : MoveTable := (.node moves1Part2579 moves1Part2586)
/-- Generated certificate helper. -/
noncomputable def moves1Part2588 : MoveTable := (.node moves1Part2572 moves1Part2587)
/-- Generated certificate helper. -/
noncomputable def moves1Part2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2591 : MoveTable := (.node moves1Part2589 moves1Part2590)
/-- Generated certificate helper. -/
noncomputable def moves1Part2592 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2594 : MoveTable := (.node moves1Part2592 moves1Part2593)
/-- Generated certificate helper. -/
noncomputable def moves1Part2595 : MoveTable := (.node moves1Part2591 moves1Part2594)
/-- Generated certificate helper. -/
noncomputable def moves1Part2596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2598 : MoveTable := (.node moves1Part2596 moves1Part2597)
/-- Generated certificate helper. -/
noncomputable def moves1Part2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2601 : MoveTable := (.node moves1Part2599 moves1Part2600)
/-- Generated certificate helper. -/
noncomputable def moves1Part2602 : MoveTable := (.node moves1Part2598 moves1Part2601)
/-- Generated certificate helper. -/
noncomputable def moves1Part2603 : MoveTable := (.node moves1Part2595 moves1Part2602)
/-- Generated certificate helper. -/
noncomputable def moves1Part2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2606 : MoveTable := (.node moves1Part2604 moves1Part2605)
/-- Generated certificate helper. -/
noncomputable def moves1Part2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2609 : MoveTable := (.node moves1Part2607 moves1Part2608)
/-- Generated certificate helper. -/
noncomputable def moves1Part2610 : MoveTable := (.node moves1Part2606 moves1Part2609)
/-- Generated certificate helper. -/
noncomputable def moves1Part2611 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2613 : MoveTable := (.node moves1Part2611 moves1Part2612)
/-- Generated certificate helper. -/
noncomputable def moves1Part2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2616 : MoveTable := (.node moves1Part2614 moves1Part2615)
/-- Generated certificate helper. -/
noncomputable def moves1Part2617 : MoveTable := (.node moves1Part2613 moves1Part2616)
/-- Generated certificate helper. -/
noncomputable def moves1Part2618 : MoveTable := (.node moves1Part2610 moves1Part2617)
/-- Generated certificate helper. -/
noncomputable def moves1Part2619 : MoveTable := (.node moves1Part2603 moves1Part2618)
/-- Generated certificate helper. -/
noncomputable def moves1Part2620 : MoveTable := (.node moves1Part2588 moves1Part2619)
/-- Generated certificate helper. -/
noncomputable def moves1Part2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0), ((-3, -4, 0), (0, 0,
    5), (4, -3, 0)), 0x2d, 0, 0xa71816d2190e4be1113141, 0x514e220c28934067452b9be0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2622 : MoveTable := (.leaf (⟨9,
    3, (3, 0, 0), ((-3, 0, -4), (4, 0, -3), (0, 5, 0)), 0x36, 0, 0xe67104a0ade5645b048c08,
    0x305043a40578a0353a6d64572⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2623 : MoveTable := (.node moves1Part2621 moves1Part2622)
/-- Generated certificate helper. -/
noncomputable def moves1Part2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4,
    0, -3)), 0x93, 0, 0x862a923780ec8a20e6882b, 0x32c64015220b8f1621f29b60a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2625 : MoveTable := (.leaf (⟨7, 3, (3,
    0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2626 : MoveTable := (.node moves1Part2624 moves1Part2625)
/-- Generated certificate helper. -/
noncomputable def moves1Part2627 : MoveTable := (.node moves1Part2623 moves1Part2626)
/-- Generated certificate helper. -/
noncomputable def moves1Part2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0, 0), (0, 4,
    -3), (0, 3, 4)), 0x1b, 0, 0x23001ca2098835bd0c4a9ae, 0x308a14ad0a9ca3061c6d7100f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x21120c26288074316f729a9,
    0x4a16a314418c27203dc41b587⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2630 : MoveTable := (.node moves1Part2628 moves1Part2629)
/-- Generated certificate helper. -/
noncomputable def moves1Part2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2633 : MoveTable := (.node moves1Part2631 moves1Part2632)
/-- Generated certificate helper. -/
noncomputable def moves1Part2634 : MoveTable := (.node moves1Part2630 moves1Part2633)
/-- Generated certificate helper. -/
noncomputable def moves1Part2635 : MoveTable := (.node moves1Part2627 moves1Part2634)
/-- Generated certificate helper. -/
noncomputable def moves1Part2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2638 : MoveTable := (.node moves1Part2636 moves1Part2637)
/-- Generated certificate helper. -/
noncomputable def moves1Part2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2640 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2641 : MoveTable := (.node moves1Part2639 moves1Part2640)
/-- Generated certificate helper. -/
noncomputable def moves1Part2642 : MoveTable := (.node moves1Part2638 moves1Part2641)
/-- Generated certificate helper. -/
noncomputable def moves1Part2643 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2645 : MoveTable := (.node moves1Part2643 moves1Part2644)
/-- Generated certificate helper. -/
noncomputable def moves1Part2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2648 : MoveTable := (.node moves1Part2646 moves1Part2647)
/-- Generated certificate helper. -/
noncomputable def moves1Part2649 : MoveTable := (.node moves1Part2645 moves1Part2648)
/-- Generated certificate helper. -/
noncomputable def moves1Part2650 : MoveTable := (.node moves1Part2642 moves1Part2649)
/-- Generated certificate helper. -/
noncomputable def moves1Part2651 : MoveTable := (.node moves1Part2635 moves1Part2650)
/-- Generated certificate helper. -/
noncomputable def moves1Part2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2654 : MoveTable := (.node moves1Part2652 moves1Part2653)
/-- Generated certificate helper. -/
noncomputable def moves1Part2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2656 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2657 : MoveTable := (.node moves1Part2655 moves1Part2656)
/-- Generated certificate helper. -/
noncomputable def moves1Part2658 : MoveTable := (.node moves1Part2654 moves1Part2657)
/-- Generated certificate helper. -/
noncomputable def moves1Part2659 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2661 : MoveTable := (.node moves1Part2659 moves1Part2660)
/-- Generated certificate helper. -/
noncomputable def moves1Part2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2664 : MoveTable := (.node moves1Part2662 moves1Part2663)
/-- Generated certificate helper. -/
noncomputable def moves1Part2665 : MoveTable := (.node moves1Part2661 moves1Part2664)
/-- Generated certificate helper. -/
noncomputable def moves1Part2666 : MoveTable := (.node moves1Part2658 moves1Part2665)
/-- Generated certificate helper. -/
noncomputable def moves1Part2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2669 : MoveTable := (.node moves1Part2667 moves1Part2668)
/-- Generated certificate helper. -/
noncomputable def moves1Part2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2671 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2672 : MoveTable := (.node moves1Part2670 moves1Part2671)
/-- Generated certificate helper. -/
noncomputable def moves1Part2673 : MoveTable := (.node moves1Part2669 moves1Part2672)
/-- Generated certificate helper. -/
noncomputable def moves1Part2674 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2676 : MoveTable := (.node moves1Part2674 moves1Part2675)
/-- Generated certificate helper. -/
noncomputable def moves1Part2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2679 : MoveTable := (.node moves1Part2677 moves1Part2678)
/-- Generated certificate helper. -/
noncomputable def moves1Part2680 : MoveTable := (.node moves1Part2676 moves1Part2679)
/-- Generated certificate helper. -/
noncomputable def moves1Part2681 : MoveTable := (.node moves1Part2673 moves1Part2680)
/-- Generated certificate helper. -/
noncomputable def moves1Part2682 : MoveTable := (.node moves1Part2666 moves1Part2681)
/-- Generated certificate helper. -/
noncomputable def moves1Part2683 : MoveTable := (.node moves1Part2651 moves1Part2682)
/-- Generated certificate helper. -/
noncomputable def moves1Part2684 : MoveTable := (.node moves1Part2620 moves1Part2683)
/-- Generated certificate helper. -/
noncomputable def moves1Part2685 : MoveTable := (.leaf (⟨10, 0, (9, 0, 0), ((-15,
    -8, 0), (-8, 15, 0), (0, 0, 17)), 0xe1, 0x11163, 0, 0x8aa621ad8d74801290e67c109⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2686 : MoveTable := (.leaf (⟨3,
    1, (9, 0, 0), ((-15, 0, -8), (0, 17, 0), (-8, 0, 15)), 0xc6, 0x3855, 0,
    0x59a114b00e989e42c8e80a86d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2687 : MoveTable := (.node moves1Part2685 moves1Part2686)
/-- Generated certificate helper. -/
noncomputable def moves1Part2688 : MoveTable := (.leaf (⟨9, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15),
    (0, 17, 0)), 0xc9, 0xaa1c, 0, 0x848a9791c83b4d16016250e61⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2689 : MoveTable := (.leaf (⟨7, 0, (9, 0, 0), ((-15,
    8, 0), (-8, -15, 0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x1b16d8cd42005d2425f0398a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2690 : MoveTable := (.node moves1Part2688 moves1Part2689)
/-- Generated certificate helper. -/
noncomputable def moves1Part2691 : MoveTable := (.node moves1Part2687 moves1Part2690)
/-- Generated certificate helper. -/
noncomputable def moves1Part2692 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x78da1348905880854d3171d85⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2693 : MoveTable := (.leaf (⟨8, 6, (1, 0, 0), ((1, 12, -12), (-12, -8,
    -9), (12,
    -9, -8)), 0xe4, 0x2a63, 0, 0x8c00229dee0a9239226b230cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2694 : MoveTable := (.node moves1Part2692 moves1Part2693)
/-- Generated certificate helper. -/
noncomputable def moves1Part2695 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0),
    ((1, -12, 12), (-12, 8, 9), (12, 9, 8)), 0x1b, 0x270d, 0, 0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2696 : MoveTable := (.leaf (⟨9, 5, (16, 0, 0), ((-1, 12, 12), (-12,
    -9, 8), (12, -8, 9)), 0x8d, 0x1942c, 0,
    0x3c8b3609a0518891c03172de8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2697 : MoveTable := (.node moves1Part2695 moves1Part2696)
/-- Generated certificate helper. -/
noncomputable def moves1Part2698 : MoveTable := (.node moves1Part2694 moves1Part2697)
/-- Generated certificate helper. -/
noncomputable def moves1Part2699 : MoveTable := (.node moves1Part2691 moves1Part2698)
/-- Generated certificate helper. -/
noncomputable def moves1Part2700 : MoveTable := (.leaf (⟨10, 8, (15, 0, 0), ((-9, 12,
    8), (12, 1, 12), (8, 12, -9)), 0xc6, 0xb82a, 0, 0x838f34c82b615e088d42311a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2701 : MoveTable := (.leaf (⟨3, 11,
    (2, 0, 0), ((9, -12, 8), (-8, -12, -9), (12, 1, -12)), 0x63, 0x8953, 0,
    0x540ab930913346e3cc280092f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2702 : MoveTable := (.node moves1Part2700 moves1Part2701)
/-- Generated certificate helper. -/
noncomputable def moves1Part2703 : MoveTable := (.leaf (⟨9, 11, (2, 0, 0), ((9, -8, -12), (-8, 9,
    -12),
    (12, 12, 1)), 0xb4, 0x851d, 0, 0x82d45646446b8c340a6f3a420⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2704 : MoveTable := (.leaf (⟨4, 13, (2, 0, 0), ((9,
    -8, 12), (8, -9, -12), (12, 12, -1)), 0x4b, 0x1942c, 0, 0x139b01a50c8c8a022a6f584c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2705 : MoveTable := (.node moves1Part2703 moves1Part2704)
/-- Generated certificate helper. -/
noncomputable def moves1Part2706 : MoveTable := (.node moves1Part2702 moves1Part2705)
/-- Generated certificate helper. -/
noncomputable def moves1Part2707 : MoveTable := (.leaf (⟨5, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2,
    0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2708 : MoveTable := (.leaf (⟨1, 15, (15, 0, 0), ((-9, -8, -12), (-12,
    12, 1), (-8, -9, 12)), 0x78, 0x2a63, 0, 0x321510426d3898f1956474829⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2709 : MoveTable := (.node moves1Part2707 moves1Part2708)
/-- Generated certificate helper. -/
noncomputable def moves1Part2710 : MoveTable := (.leaf (⟨7, 11,
    (2, 0, 0), ((9, 12, -8), (-8, 12, 9), (12, -1, 12)), 0xc9, 0x86ac, 0,
    0x5960a8919270da67a44040667⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2711 : MoveTable := (.leaf (⟨4, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12, 9), (-12,
    1, 12)), 0x36, 0x1754, 0, 0x911915160b1b8cd4bc020a0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2712 : MoveTable := (.node moves1Part2710 moves1Part2711)
/-- Generated certificate helper. -/
noncomputable def moves1Part2713 : MoveTable := (.node moves1Part2709 moves1Part2712)
/-- Generated certificate helper. -/
noncomputable def moves1Part2714 : MoveTable := (.node moves1Part2706 moves1Part2713)
/-- Generated certificate helper. -/
noncomputable def moves1Part2715 : MoveTable := (.node moves1Part2699 moves1Part2714)
/-- Generated certificate helper. -/
noncomputable def moves1Part2716 : MoveTable := (.leaf (⟨11, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2717 : MoveTable := (.leaf (⟨10, 17, (0, 8, 0), ((17, 0, 0), (0, 15,
    -8), (0, -8,
    -15)), 0x27, 0x254c1, 0, 0x88a673d8d010674422a4ca6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2718 : MoveTable := (.node moves1Part2716 moves1Part2717)
/-- Generated certificate helper. -/
noncomputable def moves1Part2719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2720 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2721 : MoveTable := (.node moves1Part2719 moves1Part2720)
/-- Generated certificate helper. -/
noncomputable def moves1Part2722 : MoveTable := (.node moves1Part2718 moves1Part2721)
/-- Generated certificate helper. -/
noncomputable def moves1Part2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2725 : MoveTable := (.node moves1Part2723 moves1Part2724)
/-- Generated certificate helper. -/
noncomputable def moves1Part2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2728 : MoveTable := (.node moves1Part2726 moves1Part2727)
/-- Generated certificate helper. -/
noncomputable def moves1Part2729 : MoveTable := (.node moves1Part2725 moves1Part2728)
/-- Generated certificate helper. -/
noncomputable def moves1Part2730 : MoveTable := (.node moves1Part2722 moves1Part2729)
/-- Generated certificate helper. -/
noncomputable def moves1Part2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2732 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2733 : MoveTable := (.node moves1Part2731 moves1Part2732)
/-- Generated certificate helper. -/
noncomputable def moves1Part2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2736 : MoveTable := (.node moves1Part2734 moves1Part2735)
/-- Generated certificate helper. -/
noncomputable def moves1Part2737 : MoveTable := (.node moves1Part2733 moves1Part2736)
/-- Generated certificate helper. -/
noncomputable def moves1Part2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2740 : MoveTable := (.node moves1Part2738 moves1Part2739)
/-- Generated certificate helper. -/
noncomputable def moves1Part2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2743 : MoveTable := (.node moves1Part2741 moves1Part2742)
/-- Generated certificate helper. -/
noncomputable def moves1Part2744 : MoveTable := (.node moves1Part2740 moves1Part2743)
/-- Generated certificate helper. -/
noncomputable def moves1Part2745 : MoveTable := (.node moves1Part2737 moves1Part2744)
/-- Generated certificate helper. -/
noncomputable def moves1Part2746 : MoveTable := (.node moves1Part2730 moves1Part2745)
/-- Generated certificate helper. -/
noncomputable def moves1Part2747 : MoveTable := (.node moves1Part2715 moves1Part2746)
/-- Generated certificate helper. -/
noncomputable def moves1Part2748 : MoveTable := (.leaf (⟨4, 6, (1, 0, 0), ((1, -18, -6), (18, -1,
    6), (-6, -6, 17)), 0x1b,
    0x20a99, 0xa988860634ee805e65208b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2749 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -18, 6), (-18, 1,
    6),
    (-6, -6, -17)), 0xe4, 0x1d811, 0x1e7140605a9050c489619cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2750 : MoveTable := (.node moves1Part2748 moves1Part2749)
/-- Generated certificate helper. -/
noncomputable def moves1Part2751 : MoveTable := (.leaf (⟨7, 0, (1, 0,
    0), ((1, -6, -18), (-18, -6, 1), (-6, 17, -6)), 0x8d, 0x1d508, 0x1e702a051206b8a424731a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2752 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6, -17, -6)), 0x27, 0x2b460,
    0xef500b0409634c48173586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2753 : MoveTable := (.node moves1Part2751 moves1Part2752)
/-- Generated certificate helper. -/
noncomputable def moves1Part2754 : MoveTable := (.node moves1Part2750 moves1Part2753)
/-- Generated certificate helper. -/
noncomputable def moves1Part2755 : MoveTable := (.leaf (⟨10, 4, (18, 0, 0), ((-1, -6, 18), (-6,
    -17, -6), (18, -6, -1)), 0x4e, 0x2a318, 0xab1200c8102e19a2a3bd2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2756 : MoveTable := (.leaf (⟨3, 0, (1, 0,
    0), ((1, 6, 18), (-18, 6, -1), (-6, -17, 6)), 0x72, 0x1d062, 0x1e758d022c140205313358e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2757 : MoveTable := (.node moves1Part2755 moves1Part2756)
/-- Generated certificate helper. -/
noncomputable def moves1Part2758 : MoveTable := (.leaf (⟨1, 3, (18, 0, 0), ((-1, -18, 6), (6, -6,
    -17), (-18, -1, -6)), 0x72, 0xd0d4,
    0x1863ad2f106036962072888, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2759 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18, 1,
    -6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2760 : MoveTable := (.node moves1Part2758 moves1Part2759)
/-- Generated certificate helper. -/
noncomputable def moves1Part2761 : MoveTable := (.node moves1Part2757 moves1Part2760)
/-- Generated certificate helper. -/
noncomputable def moves1Part2762 : MoveTable := (.node moves1Part2754 moves1Part2761)
/-- Generated certificate helper. -/
noncomputable def moves1Part2763 : MoveTable := (.leaf (⟨9, 10,
    (9, 0, 0), ((17, -6, -6), (6, -1, 18), (-6, -18, 1)), 0xb1, 0x10b0b, 0xe4585221b00e346057a90d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2764 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (-6, 1, 18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2765 : MoveTable := (.node moves1Part2763 moves1Part2764)
/-- Generated certificate helper. -/
noncomputable def moves1Part2766 : MoveTable := (.leaf (⟨8, 9, (10, 0, 0), ((-17, -6, 6), (6, -18,
    -1),
    (-6, -1, -18)), 0x27, 0xb544, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2767 : MoveTable := (.leaf (⟨4, 8, (10, 0, 0), ((-17,
    -6, -6), (6, 1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0xa640d4013c2d3c6045b989, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2768 : MoveTable := (.node moves1Part2766 moves1Part2767)
/-- Generated certificate helper. -/
noncomputable def moves1Part2769 : MoveTable := (.node moves1Part2765 moves1Part2768)
/-- Generated certificate helper. -/
noncomputable def moves1Part2770 : MoveTable := (.leaf (⟨10, 13, (5, 0, 0), ((-15, -10, -6), (-6,
    15, -10), (10, -6, -15)), 0x2d,
    0xaa1c, 0x22919de6740ab4054d23040, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2771 : MoveTable := (.leaf (⟨10, 12, (5, 0, 0), ((-15, -6, 10), (-10,
    15,
    -6), (-6, -10, -15)), 0x63, 0x1832a, 0x22a6ac824160773123784c0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2772 : MoveTable := (.node moves1Part2770 moves1Part2771)
/-- Generated certificate helper. -/
noncomputable def moves1Part2773 : MoveTable := (.leaf (⟨3, 12,
    (5, 0, 0), ((-15, 6, -10), (-10, -15, 6), (-6, 10, 15)), 0xc9, 0x18561,
    0x22a3c0a81116d1a58e0182f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2774 : MoveTable := (.leaf (⟨3, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6, 15,
    -10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2775 : MoveTable := (.node moves1Part2773 moves1Part2774)
/-- Generated certificate helper. -/
noncomputable def moves1Part2776 : MoveTable := (.node moves1Part2772 moves1Part2775)
/-- Generated certificate helper. -/
noncomputable def moves1Part2777 : MoveTable := (.node moves1Part2769 moves1Part2776)
/-- Generated certificate helper. -/
noncomputable def moves1Part2778 : MoveTable := (.node moves1Part2762 moves1Part2777)
/-- Generated certificate helper. -/
noncomputable def moves1Part2779 : MoveTable := (.leaf (⟨2, 13, (14, 0, 0), ((15, -10, 6), (6, 15,
    10), (-10, -6, 15)), 0xd2, 0x1181d,
    0x1312add0798675350103044, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2780 : MoveTable := (.leaf (⟨4, 13, (14, 0, 0), ((15, 6, 10), (6, 10,
    -15), (-10,
    15, 6)), 0x39, 0x11163, 0x1317b8653acd04282d61002, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2781 : MoveTable := (.node moves1Part2779 moves1Part2780)
/-- Generated certificate helper. -/
noncomputable def moves1Part2782 : MoveTable := (.leaf (⟨6, 16, (14, 0, 0),
    ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0x190895c73096d7810a18489, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2783 : MoveTable := (.leaf (⟨9, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15), (6, -15, -10)), 0x4b, 0x1888d,
    0x190388ad8adc6029e820d21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2784 : MoveTable := (.node moves1Part2782 moves1Part2783)
/-- Generated certificate helper. -/
noncomputable def moves1Part2785 : MoveTable := (.node moves1Part2781 moves1Part2784)
/-- Generated certificate helper. -/
noncomputable def moves1Part2786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2788 : MoveTable := (.node moves1Part2786 moves1Part2787)
/-- Generated certificate helper. -/
noncomputable def moves1Part2789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2791 : MoveTable := (.node moves1Part2789 moves1Part2790)
/-- Generated certificate helper. -/
noncomputable def moves1Part2792 : MoveTable := (.node moves1Part2788 moves1Part2791)
/-- Generated certificate helper. -/
noncomputable def moves1Part2793 : MoveTable := (.node moves1Part2785 moves1Part2792)
/-- Generated certificate helper. -/
noncomputable def moves1Part2794 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2795 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2796 : MoveTable := (.node moves1Part2794 moves1Part2795)
/-- Generated certificate helper. -/
noncomputable def moves1Part2797 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2799 : MoveTable := (.node moves1Part2797 moves1Part2798)
/-- Generated certificate helper. -/
noncomputable def moves1Part2800 : MoveTable := (.node moves1Part2796 moves1Part2799)
/-- Generated certificate helper. -/
noncomputable def moves1Part2801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2803 : MoveTable := (.node moves1Part2801 moves1Part2802)
/-- Generated certificate helper. -/
noncomputable def moves1Part2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2806 : MoveTable := (.node moves1Part2804 moves1Part2805)
/-- Generated certificate helper. -/
noncomputable def moves1Part2807 : MoveTable := (.node moves1Part2803 moves1Part2806)
/-- Generated certificate helper. -/
noncomputable def moves1Part2808 : MoveTable := (.node moves1Part2800 moves1Part2807)
/-- Generated certificate helper. -/
noncomputable def moves1Part2809 : MoveTable := (.node moves1Part2793 moves1Part2808)
/-- Generated certificate helper. -/
noncomputable def moves1Part2810 : MoveTable := (.node moves1Part2778 moves1Part2809)
/-- Generated certificate helper. -/
noncomputable def moves1Part2811 : MoveTable := (.node moves1Part2747 moves1Part2810)
/-- Generated certificate helper. -/
noncomputable def moves1Part2812 : MoveTable := (.node moves1Part2684 moves1Part2811)
/-- Generated certificate helper. -/
noncomputable def moves1Part2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2, 1, -2)), 0, 0x86ac, 0x12c1287043a2b204076bcc5, 0x719271ccaa4322b849a078444⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2814 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115,
    0x14f60a20439b0098a359127, 0x43c65081718292e6b0d23cc44⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2815 : MoveTable := (.node moves1Part2813 moves1Part2814)
/-- Generated certificate helper. -/
noncomputable def moves1Part2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0),
    ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1, 2, 2), (-2, 2, -1),
    (-2, -1, 2)),
    0, 0x8953, 0x12c5c5c880d4238024299ed, 0x3a4ce516635c5882082f03650⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2818 : MoveTable := (.node moves1Part2816 moves1Part2817)
/-- Generated certificate helper. -/
noncomputable def moves1Part2819 : MoveTable := (.node moves1Part2815 moves1Part2818)
/-- Generated certificate helper. -/
noncomputable def moves1Part2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2822 : MoveTable := (.node moves1Part2820 moves1Part2821)
/-- Generated certificate helper. -/
noncomputable def moves1Part2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2825 : MoveTable := (.node moves1Part2823 moves1Part2824)
/-- Generated certificate helper. -/
noncomputable def moves1Part2826 : MoveTable := (.node moves1Part2822 moves1Part2825)
/-- Generated certificate helper. -/
noncomputable def moves1Part2827 : MoveTable := (.node moves1Part2819 moves1Part2826)
/-- Generated certificate helper. -/
noncomputable def moves1Part2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2830 : MoveTable := (.node moves1Part2828 moves1Part2829)
/-- Generated certificate helper. -/
noncomputable def moves1Part2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2833 : MoveTable := (.node moves1Part2831 moves1Part2832)
/-- Generated certificate helper. -/
noncomputable def moves1Part2834 : MoveTable := (.node moves1Part2830 moves1Part2833)
/-- Generated certificate helper. -/
noncomputable def moves1Part2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2836 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2837 : MoveTable := (.node moves1Part2835 moves1Part2836)
/-- Generated certificate helper. -/
noncomputable def moves1Part2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2840 : MoveTable := (.node moves1Part2838 moves1Part2839)
/-- Generated certificate helper. -/
noncomputable def moves1Part2841 : MoveTable := (.node moves1Part2837 moves1Part2840)
/-- Generated certificate helper. -/
noncomputable def moves1Part2842 : MoveTable := (.node moves1Part2834 moves1Part2841)
/-- Generated certificate helper. -/
noncomputable def moves1Part2843 : MoveTable := (.node moves1Part2827 moves1Part2842)
/-- Generated certificate helper. -/
noncomputable def moves1Part2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2846 : MoveTable := (.node moves1Part2844 moves1Part2845)
/-- Generated certificate helper. -/
noncomputable def moves1Part2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2848 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2849 : MoveTable := (.node moves1Part2847 moves1Part2848)
/-- Generated certificate helper. -/
noncomputable def moves1Part2850 : MoveTable := (.node moves1Part2846 moves1Part2849)
/-- Generated certificate helper. -/
noncomputable def moves1Part2851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2852 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2853 : MoveTable := (.node moves1Part2851 moves1Part2852)
/-- Generated certificate helper. -/
noncomputable def moves1Part2854 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2856 : MoveTable := (.node moves1Part2854 moves1Part2855)
/-- Generated certificate helper. -/
noncomputable def moves1Part2857 : MoveTable := (.node moves1Part2853 moves1Part2856)
/-- Generated certificate helper. -/
noncomputable def moves1Part2858 : MoveTable := (.node moves1Part2850 moves1Part2857)
/-- Generated certificate helper. -/
noncomputable def moves1Part2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2861 : MoveTable := (.node moves1Part2859 moves1Part2860)
/-- Generated certificate helper. -/
noncomputable def moves1Part2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2864 : MoveTable := (.node moves1Part2862 moves1Part2863)
/-- Generated certificate helper. -/
noncomputable def moves1Part2865 : MoveTable := (.node moves1Part2861 moves1Part2864)
/-- Generated certificate helper. -/
noncomputable def moves1Part2866 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2867 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2868 : MoveTable := (.node moves1Part2866 moves1Part2867)
/-- Generated certificate helper. -/
noncomputable def moves1Part2869 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2871 : MoveTable := (.node moves1Part2869 moves1Part2870)
/-- Generated certificate helper. -/
noncomputable def moves1Part2872 : MoveTable := (.node moves1Part2868 moves1Part2871)
/-- Generated certificate helper. -/
noncomputable def moves1Part2873 : MoveTable := (.node moves1Part2865 moves1Part2872)
/-- Generated certificate helper. -/
noncomputable def moves1Part2874 : MoveTable := (.node moves1Part2858 moves1Part2873)
/-- Generated certificate helper. -/
noncomputable def moves1Part2875 : MoveTable := (.node moves1Part2843 moves1Part2874)
/-- Generated certificate helper. -/
noncomputable def moves1Part2876 : MoveTable := (.leaf (⟨2, 0, (2, 0,
    0), ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)),
    0xc9, 0, 0x8549c2d131065c5507006f, 0x9963028e2616644b60e7c911⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2878 : MoveTable := (.node moves1Part2876 moves1Part2877)
/-- Generated certificate helper. -/
noncomputable def moves1Part2879 : MoveTable := (.leaf (⟨11, 3, (2,
    0, 0), ((3, 0, -4), (-4, 0, -3), (0, 5, 0)), 0x9c, 0, 0xe62bd615088e8362c40069,
    0x22026281271c04f92e2c6cdca⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3,
    0)), 0x78, 0, 0xa7720c46ac038c1e90a982, 0x11caa40464301b2641f35a62e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2881 : MoveTable := (.node moves1Part2879 moves1Part2880)
/-- Generated certificate helper. -/
noncomputable def moves1Part2882 : MoveTable := (.node moves1Part2878 moves1Part2881)
/-- Generated certificate helper. -/
noncomputable def moves1Part2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x180e452d0973d8d894d098452⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)),
    0x1b, 0, 0x2303002438865729a94316f, 0x5a92800c87731ed34e222ca01⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2885 : MoveTable := (.node moves1Part2883 moves1Part2884)
/-- Generated certificate helper. -/
noncomputable def moves1Part2886 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2888 : MoveTable := (.node moves1Part2886 moves1Part2887)
/-- Generated certificate helper. -/
noncomputable def moves1Part2889 : MoveTable := (.node moves1Part2885 moves1Part2888)
/-- Generated certificate helper. -/
noncomputable def moves1Part2890 : MoveTable := (.node moves1Part2882 moves1Part2889)
/-- Generated certificate helper. -/
noncomputable def moves1Part2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2893 : MoveTable := (.node moves1Part2891 moves1Part2892)
/-- Generated certificate helper. -/
noncomputable def moves1Part2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2895 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2896 : MoveTable := (.node moves1Part2894 moves1Part2895)
/-- Generated certificate helper. -/
noncomputable def moves1Part2897 : MoveTable := (.node moves1Part2893 moves1Part2896)
/-- Generated certificate helper. -/
noncomputable def moves1Part2898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2899 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2900 : MoveTable := (.node moves1Part2898 moves1Part2899)
/-- Generated certificate helper. -/
noncomputable def moves1Part2901 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2903 : MoveTable := (.node moves1Part2901 moves1Part2902)
/-- Generated certificate helper. -/
noncomputable def moves1Part2904 : MoveTable := (.node moves1Part2900 moves1Part2903)
/-- Generated certificate helper. -/
noncomputable def moves1Part2905 : MoveTable := (.node moves1Part2897 moves1Part2904)
/-- Generated certificate helper. -/
noncomputable def moves1Part2906 : MoveTable := (.node moves1Part2890 moves1Part2905)
/-- Generated certificate helper. -/
noncomputable def moves1Part2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2909 : MoveTable := (.node moves1Part2907 moves1Part2908)
/-- Generated certificate helper. -/
noncomputable def moves1Part2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2912 : MoveTable := (.node moves1Part2910 moves1Part2911)
/-- Generated certificate helper. -/
noncomputable def moves1Part2913 : MoveTable := (.node moves1Part2909 moves1Part2912)
/-- Generated certificate helper. -/
noncomputable def moves1Part2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2916 : MoveTable := (.node moves1Part2914 moves1Part2915)
/-- Generated certificate helper. -/
noncomputable def moves1Part2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2919 : MoveTable := (.node moves1Part2917 moves1Part2918)
/-- Generated certificate helper. -/
noncomputable def moves1Part2920 : MoveTable := (.node moves1Part2916 moves1Part2919)
/-- Generated certificate helper. -/
noncomputable def moves1Part2921 : MoveTable := (.node moves1Part2913 moves1Part2920)
/-- Generated certificate helper. -/
noncomputable def moves1Part2922 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2924 : MoveTable := (.node moves1Part2922 moves1Part2923)
/-- Generated certificate helper. -/
noncomputable def moves1Part2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2927 : MoveTable := (.node moves1Part2925 moves1Part2926)
/-- Generated certificate helper. -/
noncomputable def moves1Part2928 : MoveTable := (.node moves1Part2924 moves1Part2927)
/-- Generated certificate helper. -/
noncomputable def moves1Part2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2931 : MoveTable := (.node moves1Part2929 moves1Part2930)
/-- Generated certificate helper. -/
noncomputable def moves1Part2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2934 : MoveTable := (.node moves1Part2932 moves1Part2933)
/-- Generated certificate helper. -/
noncomputable def moves1Part2935 : MoveTable := (.node moves1Part2931 moves1Part2934)
/-- Generated certificate helper. -/
noncomputable def moves1Part2936 : MoveTable := (.node moves1Part2928 moves1Part2935)
/-- Generated certificate helper. -/
noncomputable def moves1Part2937 : MoveTable := (.node moves1Part2921 moves1Part2936)
/-- Generated certificate helper. -/
noncomputable def moves1Part2938 : MoveTable := (.node moves1Part2906 moves1Part2937)
/-- Generated certificate helper. -/
noncomputable def moves1Part2939 : MoveTable := (.node moves1Part2875 moves1Part2938)
/-- Generated certificate helper. -/
noncomputable def moves1Part2940 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4, 0xa12b, 0,
    0x6ad8312a7193820214c783d28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2941 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 0, 8), (8, 0,
    -15), (0, 17,
    0)), 0x9c, 0x1181d, 0, 0x50a335b46c905c0340892a0ef⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2942 : MoveTable := (.node moves1Part2940 moves1Part2941)
/-- Generated certificate helper. -/
noncomputable def moves1Part2943 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15,
    0, -8), (0, 17, 0), (8, 0, 15)), 0x93, 0x3a8c, 0, 0x8c0cb7018923c5368d4141e45⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2944 : MoveTable := (.leaf (⟨7,
    1, (8, 0, 0), ((15, -8, 0), (0, 0, 17), (8, 15, 0)), 0x87, 0x18561, 0,
    0x392c84566209f3521b219427⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2945 : MoveTable := (.node moves1Part2943 moves1Part2944)
/-- Generated certificate helper. -/
noncomputable def moves1Part2946 : MoveTable := (.node moves1Part2942 moves1Part2945)
/-- Generated certificate helper. -/
noncomputable def moves1Part2947 : MoveTable := (.leaf (⟨1, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0, 0x88663230ce41cab5352f80a40⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2948 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0),
    ((-1, -12, 12), (12, 8, 9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x8c00229dee0a9239226b230cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2949 : MoveTable := (.node moves1Part2947 moves1Part2948)
/-- Generated certificate helper. -/
noncomputable def moves1Part2950 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, 12, -12), (12, 9,
    8), (-12, 8, 9)), 0xd8, 0x1035c, 0,
    0x395cf844400a543992464356c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2951 : MoveTable := (.leaf (⟨5, 7, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (12, 9,
    -8)), 0x1b, 0x86ac, 0, 0x240d2685e34080b3c4b3629c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2952 : MoveTable := (.node moves1Part2950 moves1Part2951)
/-- Generated certificate helper. -/
noncomputable def moves1Part2953 : MoveTable := (.node moves1Part2949 moves1Part2952)
/-- Generated certificate helper. -/
noncomputable def moves1Part2954 : MoveTable := (.node moves1Part2946 moves1Part2953)
/-- Generated certificate helper. -/
noncomputable def moves1Part2955 : MoveTable := (.leaf (⟨6, 14,
    (2, 0, 0), ((9, -12, -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2956 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12), (-8,
    -12, -9)), 0xc6, 0x2959, 0, 0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2957 : MoveTable := (.node moves1Part2955 moves1Part2956)
/-- Generated certificate helper. -/
noncomputable def moves1Part2958 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0),
    ((9, -8, -12), (12, 12, 1), (-8, 9, -12)), 0x78, 0x1754, 0, 0x6ad278b1e184c66401d22a882⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2959 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (-8, 9, 12)), 0x78, 0xb0a5, 0,
    0x3c26e0a5727b005329b140c82⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2960 : MoveTable := (.node moves1Part2958 moves1Part2959)
/-- Generated certificate helper. -/
noncomputable def moves1Part2961 : MoveTable := (.node moves1Part2957 moves1Part2960)
/-- Generated certificate helper. -/
noncomputable def moves1Part2962 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, -8, 12),
    (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2963 : MoveTable := (.leaf (⟨3, 8,
    (2, 0, 0), ((9, 8, 12), (-12, 12, 1), (-8, -9, 12)), 0x87, 0x19aa0, 0,
    0xad323ce0e015ec209036c4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2964 : MoveTable := (.node moves1Part2962 moves1Part2963)
/-- Generated certificate helper. -/
noncomputable def moves1Part2965 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12),
    (-8, 12, 9)), 0x6c, 0x1942c, 0, 0x4864b81dd3781856a0c450a23⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2966 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9,
    12, 8), (-12, 1, 12), (-8, 12, -9)), 0x93, 0xb544, 0, 0x99dd05864903cac4348612871⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2967 : MoveTable := (.node moves1Part2965 moves1Part2966)
/-- Generated certificate helper. -/
noncomputable def moves1Part2968 : MoveTable := (.node moves1Part2964 moves1Part2967)
/-- Generated certificate helper. -/
noncomputable def moves1Part2969 : MoveTable := (.node moves1Part2961 moves1Part2968)
/-- Generated certificate helper. -/
noncomputable def moves1Part2970 : MoveTable := (.node moves1Part2954 moves1Part2969)
/-- Generated certificate helper. -/
noncomputable def moves1Part2971 : MoveTable := (.leaf (⟨10, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15,
    -8)), 0xb1, 0x2508b, 0, 0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2972 : MoveTable := (.leaf (⟨10, 16, (0, 9, 0), ((17, 0,
    0), (0, -15, 8), (0, -8, -15)), 0x8d, 0x2c419, 0, 0x390608ce12308a1531c85b5e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2973 : MoveTable := (.node moves1Part2971 moves1Part2972)
/-- Generated certificate helper. -/
noncomputable def moves1Part2974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2975 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2976 : MoveTable := (.node moves1Part2974 moves1Part2975)
/-- Generated certificate helper. -/
noncomputable def moves1Part2977 : MoveTable := (.node moves1Part2973 moves1Part2976)
/-- Generated certificate helper. -/
noncomputable def moves1Part2978 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2980 : MoveTable := (.node moves1Part2978 moves1Part2979)
/-- Generated certificate helper. -/
noncomputable def moves1Part2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2983 : MoveTable := (.node moves1Part2981 moves1Part2982)
/-- Generated certificate helper. -/
noncomputable def moves1Part2984 : MoveTable := (.node moves1Part2980 moves1Part2983)
/-- Generated certificate helper. -/
noncomputable def moves1Part2985 : MoveTable := (.node moves1Part2977 moves1Part2984)
/-- Generated certificate helper. -/
noncomputable def moves1Part2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2988 : MoveTable := (.node moves1Part2986 moves1Part2987)
/-- Generated certificate helper. -/
noncomputable def moves1Part2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2990 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2991 : MoveTable := (.node moves1Part2989 moves1Part2990)
/-- Generated certificate helper. -/
noncomputable def moves1Part2992 : MoveTable := (.node moves1Part2988 moves1Part2991)
/-- Generated certificate helper. -/
noncomputable def moves1Part2993 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2995 : MoveTable := (.node moves1Part2993 moves1Part2994)
/-- Generated certificate helper. -/
noncomputable def moves1Part2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part2998 : MoveTable := (.node moves1Part2996 moves1Part2997)
/-- Generated certificate helper. -/
noncomputable def moves1Part2999 : MoveTable := (.node moves1Part2995 moves1Part2998)
/-- Generated certificate helper. -/
noncomputable def moves1Part3000 : MoveTable := (.node moves1Part2992 moves1Part2999)
/-- Generated certificate helper. -/
noncomputable def moves1Part3001 : MoveTable := (.node moves1Part2985 moves1Part3000)
/-- Generated certificate helper. -/
noncomputable def moves1Part3002 : MoveTable := (.node moves1Part2970 moves1Part3001)
/-- Generated certificate helper. -/
noncomputable def moves1Part3003 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (-18, 1, -6)), 0xd8, 0x2a80b, 0xab800227208c88d467b4e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3004 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0),
    ((1, -18, 6), (-6, -6, -17), (-18, 1, 6)), 0xd8, 0x14a58, 0x1a71c441721460408c4956f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3005 : MoveTable := (.node moves1Part3003 moves1Part3004)
/-- Generated certificate helper. -/
noncomputable def moves1Part3006 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119,
    0x1650ba04030488a8666bd27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3007 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (-18,
    -6, -1)), 0xb1, 0x2a0e1, 0xab7049060102544c36a5e7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3008 : MoveTable := (.node moves1Part3006 moves1Part3007)
/-- Generated certificate helper. -/
noncomputable def moves1Part3009 : MoveTable := (.node moves1Part3005 moves1Part3008)
/-- Generated certificate helper. -/
noncomputable def moves1Part3010 : MoveTable := (.leaf (⟨6, 2, (1, 0,
    0), ((1, 6, -18), (-6, -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3011 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6), (-18, 6, -1)), 0xe4, 0xd423,
    0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3012 : MoveTable := (.node moves1Part3010 moves1Part3011)
/-- Generated certificate helper. -/
noncomputable def moves1Part3013 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, 18, -6), (6, -6,
    -17),
    (-18, -1, -6)), 0x8d, 0x1560c, 0x165231c808a0051a234b4ef, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3014 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0),
    ((-1, -18, -6), (6, -6, 17), (-18, -1, 6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3015 : MoveTable := (.node moves1Part3013 moves1Part3014)
/-- Generated certificate helper. -/
noncomputable def moves1Part3016 : MoveTable := (.node moves1Part3012 moves1Part3015)
/-- Generated certificate helper. -/
noncomputable def moves1Part3017 : MoveTable := (.node moves1Part3009 moves1Part3016)
/-- Generated certificate helper. -/
noncomputable def moves1Part3018 : MoveTable := (.leaf (⟨5, 8, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (-6, 1, -18)),
    0x27, 0x1ab01, 0xc5781a30a04a246076256e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3019 : MoveTable := (.leaf (⟨3, 9, (9, 0, 0), ((17, -6, 6), (-6, 1,
    18), (6, 18, 1)), 0x1b, 0x19aa0, 0xe41302e58123894d043daa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3020 : MoveTable := (.node moves1Part3018 moves1Part3019)
/-- Generated certificate helper. -/
noncomputable def moves1Part3021 : MoveTable := (.leaf (⟨3, 9, (9, 0,
    0), ((17, 6, -6), (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3022 : MoveTable := (.leaf (⟨1, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (-6, -1, 18)), 0x27, 0x14e5,
    0xa6685e202868242274b1cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3023 : MoveTable := (.node moves1Part3021 moves1Part3022)
/-- Generated certificate helper. -/
noncomputable def moves1Part3024 : MoveTable := (.node moves1Part3020 moves1Part3023)
/-- Generated certificate helper. -/
noncomputable def moves1Part3025 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 10, 6), (-10,
    6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0x22d09984540ef5812e2a062, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3026 : MoveTable := (.leaf (⟨3, 18, (14, 0,
    0), ((15, 6, -10), (-6, -10, -15), (-10, 15, -6)), 0x6c, 0xa760, 0x20f424e0696246396150cc2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3027 : MoveTable := (.node moves1Part3025 moves1Part3026)
/-- Generated certificate helper. -/
noncomputable def moves1Part3028 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, -6, 10), (-10,
    -15, 6), (6, -10, -15)), 0x63,
    0x3529, 0x20c2c4ee119ab03d4819029, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3029 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3030 : MoveTable := (.node moves1Part3028 moves1Part3029)
/-- Generated certificate helper. -/
noncomputable def moves1Part3031 : MoveTable := (.node moves1Part3027 moves1Part3030)
/-- Generated certificate helper. -/
noncomputable def moves1Part3032 : MoveTable := (.node moves1Part3024 moves1Part3031)
/-- Generated certificate helper. -/
noncomputable def moves1Part3033 : MoveTable := (.node moves1Part3017 moves1Part3032)
/-- Generated certificate helper. -/
noncomputable def moves1Part3034 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6, 15)), 0x78,
    0x11ac4, 0x1f03b5114900562dc11a846, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3035 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 6, 10), (-10,
    15,
    6), (-6, -10, 15)), 0x63, 0x18561, 0x1b16282733c905a40e41443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3036 : MoveTable := (.node moves1Part3034 moves1Part3035)
/-- Generated certificate helper. -/
noncomputable def moves1Part3037 : MoveTable := (.leaf (⟨4, 15,
    (14, 0, 0), ((15, -6, -10), (-10, -15, -6), (-6, 10, -15)), 0xc9, 0x1832a,
    0x1b1811e63854c7012b188a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3038 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15), (6,
    -15, -10)), 0x4b, 0x1888d, 0x190388ad8adc6029e820d21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3039 : MoveTable := (.node moves1Part3037 moves1Part3038)
/-- Generated certificate helper. -/
noncomputable def moves1Part3040 : MoveTable := (.node moves1Part3036 moves1Part3039)
/-- Generated certificate helper. -/
noncomputable def moves1Part3041 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3043 : MoveTable := (.node moves1Part3041 moves1Part3042)
/-- Generated certificate helper. -/
noncomputable def moves1Part3044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3046 : MoveTable := (.node moves1Part3044 moves1Part3045)
/-- Generated certificate helper. -/
noncomputable def moves1Part3047 : MoveTable := (.node moves1Part3043 moves1Part3046)
/-- Generated certificate helper. -/
noncomputable def moves1Part3048 : MoveTable := (.node moves1Part3040 moves1Part3047)
/-- Generated certificate helper. -/
noncomputable def moves1Part3049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3051 : MoveTable := (.node moves1Part3049 moves1Part3050)
/-- Generated certificate helper. -/
noncomputable def moves1Part3052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3053 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3054 : MoveTable := (.node moves1Part3052 moves1Part3053)
/-- Generated certificate helper. -/
noncomputable def moves1Part3055 : MoveTable := (.node moves1Part3051 moves1Part3054)
/-- Generated certificate helper. -/
noncomputable def moves1Part3056 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3058 : MoveTable := (.node moves1Part3056 moves1Part3057)
/-- Generated certificate helper. -/
noncomputable def moves1Part3059 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3061 : MoveTable := (.node moves1Part3059 moves1Part3060)
/-- Generated certificate helper. -/
noncomputable def moves1Part3062 : MoveTable := (.node moves1Part3058 moves1Part3061)
/-- Generated certificate helper. -/
noncomputable def moves1Part3063 : MoveTable := (.node moves1Part3055 moves1Part3062)
/-- Generated certificate helper. -/
noncomputable def moves1Part3064 : MoveTable := (.node moves1Part3048 moves1Part3063)
/-- Generated certificate helper. -/
noncomputable def moves1Part3065 : MoveTable := (.node moves1Part3033 moves1Part3064)
/-- Generated certificate helper. -/
noncomputable def moves1Part3066 : MoveTable := (.node moves1Part3002 moves1Part3065)
/-- Generated certificate helper. -/
noncomputable def moves1Part3067 : MoveTable := (.node moves1Part2939 moves1Part3066)
/-- Generated certificate helper. -/
noncomputable def moves1Part3068 : MoveTable := (.node moves1Part2812 moves1Part3067)
/-- Generated certificate helper. -/
noncomputable def moves1Part3069 : MoveTable := (.node moves1Part2557 moves1Part3068)
/-- Generated certificate helper. -/
noncomputable def moves1Part3070 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3072 : MoveTable := (.node moves1Part3070 moves1Part3071)
/-- Generated certificate helper. -/
noncomputable def moves1Part3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3075 : MoveTable := (.node moves1Part3073 moves1Part3074)
/-- Generated certificate helper. -/
noncomputable def moves1Part3076 : MoveTable := (.node moves1Part3072 moves1Part3075)
/-- Generated certificate helper. -/
noncomputable def moves1Part3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3079 : MoveTable := (.node moves1Part3077 moves1Part3078)
/-- Generated certificate helper. -/
noncomputable def moves1Part3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3081 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3082 : MoveTable := (.node moves1Part3080 moves1Part3081)
/-- Generated certificate helper. -/
noncomputable def moves1Part3083 : MoveTable := (.node moves1Part3079 moves1Part3082)
/-- Generated certificate helper. -/
noncomputable def moves1Part3084 : MoveTable := (.node moves1Part3076 moves1Part3083)
/-- Generated certificate helper. -/
noncomputable def moves1Part3085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3087 : MoveTable := (.node moves1Part3085 moves1Part3086)
/-- Generated certificate helper. -/
noncomputable def moves1Part3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3090 : MoveTable := (.node moves1Part3088 moves1Part3089)
/-- Generated certificate helper. -/
noncomputable def moves1Part3091 : MoveTable := (.node moves1Part3087 moves1Part3090)
/-- Generated certificate helper. -/
noncomputable def moves1Part3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3094 : MoveTable := (.node moves1Part3092 moves1Part3093)
/-- Generated certificate helper. -/
noncomputable def moves1Part3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3096 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3097 : MoveTable := (.node moves1Part3095 moves1Part3096)
/-- Generated certificate helper. -/
noncomputable def moves1Part3098 : MoveTable := (.node moves1Part3094 moves1Part3097)
/-- Generated certificate helper. -/
noncomputable def moves1Part3099 : MoveTable := (.node moves1Part3091 moves1Part3098)
/-- Generated certificate helper. -/
noncomputable def moves1Part3100 : MoveTable := (.node moves1Part3084 moves1Part3099)
/-- Generated certificate helper. -/
noncomputable def moves1Part3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3103 : MoveTable := (.node moves1Part3101 moves1Part3102)
/-- Generated certificate helper. -/
noncomputable def moves1Part3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3106 : MoveTable := (.node moves1Part3104 moves1Part3105)
/-- Generated certificate helper. -/
noncomputable def moves1Part3107 : MoveTable := (.node moves1Part3103 moves1Part3106)
/-- Generated certificate helper. -/
noncomputable def moves1Part3108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3110 : MoveTable := (.node moves1Part3108 moves1Part3109)
/-- Generated certificate helper. -/
noncomputable def moves1Part3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3112 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3113 : MoveTable := (.node moves1Part3111 moves1Part3112)
/-- Generated certificate helper. -/
noncomputable def moves1Part3114 : MoveTable := (.node moves1Part3110 moves1Part3113)
/-- Generated certificate helper. -/
noncomputable def moves1Part3115 : MoveTable := (.node moves1Part3107 moves1Part3114)
/-- Generated certificate helper. -/
noncomputable def moves1Part3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3118 : MoveTable := (.node moves1Part3116 moves1Part3117)
/-- Generated certificate helper. -/
noncomputable def moves1Part3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3121 : MoveTable := (.node moves1Part3119 moves1Part3120)
/-- Generated certificate helper. -/
noncomputable def moves1Part3122 : MoveTable := (.node moves1Part3118 moves1Part3121)
/-- Generated certificate helper. -/
noncomputable def moves1Part3123 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3125 : MoveTable := (.node moves1Part3123 moves1Part3124)
/-- Generated certificate helper. -/
noncomputable def moves1Part3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3127 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3128 : MoveTable := (.node moves1Part3126 moves1Part3127)
/-- Generated certificate helper. -/
noncomputable def moves1Part3129 : MoveTable := (.node moves1Part3125 moves1Part3128)
/-- Generated certificate helper. -/
noncomputable def moves1Part3130 : MoveTable := (.node moves1Part3122 moves1Part3129)
/-- Generated certificate helper. -/
noncomputable def moves1Part3131 : MoveTable := (.node moves1Part3115 moves1Part3130)
/-- Generated certificate helper. -/
noncomputable def moves1Part3132 : MoveTable := (.node moves1Part3100 moves1Part3131)
/-- Generated certificate helper. -/
noncomputable def moves1Part3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3135 : MoveTable := (.node moves1Part3133 moves1Part3134)
/-- Generated certificate helper. -/
noncomputable def moves1Part3136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3138 : MoveTable := (.node moves1Part3136 moves1Part3137)
/-- Generated certificate helper. -/
noncomputable def moves1Part3139 : MoveTable := (.node moves1Part3135 moves1Part3138)
/-- Generated certificate helper. -/
noncomputable def moves1Part3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3142 : MoveTable := (.node moves1Part3140 moves1Part3141)
/-- Generated certificate helper. -/
noncomputable def moves1Part3143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3145 : MoveTable := (.node moves1Part3143 moves1Part3144)
/-- Generated certificate helper. -/
noncomputable def moves1Part3146 : MoveTable := (.node moves1Part3142 moves1Part3145)
/-- Generated certificate helper. -/
noncomputable def moves1Part3147 : MoveTable := (.node moves1Part3139 moves1Part3146)
/-- Generated certificate helper. -/
noncomputable def moves1Part3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3150 : MoveTable := (.node moves1Part3148 moves1Part3149)
/-- Generated certificate helper. -/
noncomputable def moves1Part3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3153 : MoveTable := (.node moves1Part3151 moves1Part3152)
/-- Generated certificate helper. -/
noncomputable def moves1Part3154 : MoveTable := (.node moves1Part3150 moves1Part3153)
/-- Generated certificate helper. -/
noncomputable def moves1Part3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3157 : MoveTable := (.node moves1Part3155 moves1Part3156)
/-- Generated certificate helper. -/
noncomputable def moves1Part3158 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3160 : MoveTable := (.node moves1Part3158 moves1Part3159)
/-- Generated certificate helper. -/
noncomputable def moves1Part3161 : MoveTable := (.node moves1Part3157 moves1Part3160)
/-- Generated certificate helper. -/
noncomputable def moves1Part3162 : MoveTable := (.node moves1Part3154 moves1Part3161)
/-- Generated certificate helper. -/
noncomputable def moves1Part3163 : MoveTable := (.node moves1Part3147 moves1Part3162)
/-- Generated certificate helper. -/
noncomputable def moves1Part3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3166 : MoveTable := (.node moves1Part3164 moves1Part3165)
/-- Generated certificate helper. -/
noncomputable def moves1Part3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3168 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3169 : MoveTable := (.node moves1Part3167 moves1Part3168)
/-- Generated certificate helper. -/
noncomputable def moves1Part3170 : MoveTable := (.node moves1Part3166 moves1Part3169)
/-- Generated certificate helper. -/
noncomputable def moves1Part3171 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3173 : MoveTable := (.node moves1Part3171 moves1Part3172)
/-- Generated certificate helper. -/
noncomputable def moves1Part3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3176 : MoveTable := (.node moves1Part3174 moves1Part3175)
/-- Generated certificate helper. -/
noncomputable def moves1Part3177 : MoveTable := (.node moves1Part3173 moves1Part3176)
/-- Generated certificate helper. -/
noncomputable def moves1Part3178 : MoveTable := (.node moves1Part3170 moves1Part3177)
/-- Generated certificate helper. -/
noncomputable def moves1Part3179 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3181 : MoveTable := (.node moves1Part3179 moves1Part3180)
/-- Generated certificate helper. -/
noncomputable def moves1Part3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3183 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3184 : MoveTable := (.node moves1Part3182 moves1Part3183)
/-- Generated certificate helper. -/
noncomputable def moves1Part3185 : MoveTable := (.node moves1Part3181 moves1Part3184)
/-- Generated certificate helper. -/
noncomputable def moves1Part3186 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3188 : MoveTable := (.node moves1Part3186 moves1Part3187)
/-- Generated certificate helper. -/
noncomputable def moves1Part3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3191 : MoveTable := (.node moves1Part3189 moves1Part3190)
/-- Generated certificate helper. -/
noncomputable def moves1Part3192 : MoveTable := (.node moves1Part3188 moves1Part3191)
/-- Generated certificate helper. -/
noncomputable def moves1Part3193 : MoveTable := (.node moves1Part3185 moves1Part3192)
/-- Generated certificate helper. -/
noncomputable def moves1Part3194 : MoveTable := (.node moves1Part3178 moves1Part3193)
/-- Generated certificate helper. -/
noncomputable def moves1Part3195 : MoveTable := (.node moves1Part3163 moves1Part3194)
/-- Generated certificate helper. -/
noncomputable def moves1Part3196 : MoveTable := (.node moves1Part3132 moves1Part3195)
/-- Generated certificate helper. -/
noncomputable def moves1Part3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3198 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3199 : MoveTable := (.node moves1Part3197 moves1Part3198)
/-- Generated certificate helper. -/
noncomputable def moves1Part3200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3202 : MoveTable := (.node moves1Part3200 moves1Part3201)
/-- Generated certificate helper. -/
noncomputable def moves1Part3203 : MoveTable := (.node moves1Part3199 moves1Part3202)
/-- Generated certificate helper. -/
noncomputable def moves1Part3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3205 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3206 : MoveTable := (.node moves1Part3204 moves1Part3205)
/-- Generated certificate helper. -/
noncomputable def moves1Part3207 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3209 : MoveTable := (.node moves1Part3207 moves1Part3208)
/-- Generated certificate helper. -/
noncomputable def moves1Part3210 : MoveTable := (.node moves1Part3206 moves1Part3209)
/-- Generated certificate helper. -/
noncomputable def moves1Part3211 : MoveTable := (.node moves1Part3203 moves1Part3210)
/-- Generated certificate helper. -/
noncomputable def moves1Part3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3214 : MoveTable := (.node moves1Part3212 moves1Part3213)
/-- Generated certificate helper. -/
noncomputable def moves1Part3215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3217 : MoveTable := (.node moves1Part3215 moves1Part3216)
/-- Generated certificate helper. -/
noncomputable def moves1Part3218 : MoveTable := (.node moves1Part3214 moves1Part3217)
/-- Generated certificate helper. -/
noncomputable def moves1Part3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3220 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3221 : MoveTable := (.node moves1Part3219 moves1Part3220)
/-- Generated certificate helper. -/
noncomputable def moves1Part3222 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3224 : MoveTable := (.node moves1Part3222 moves1Part3223)
/-- Generated certificate helper. -/
noncomputable def moves1Part3225 : MoveTable := (.node moves1Part3221 moves1Part3224)
/-- Generated certificate helper. -/
noncomputable def moves1Part3226 : MoveTable := (.node moves1Part3218 moves1Part3225)
/-- Generated certificate helper. -/
noncomputable def moves1Part3227 : MoveTable := (.node moves1Part3211 moves1Part3226)
/-- Generated certificate helper. -/
noncomputable def moves1Part3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3230 : MoveTable := (.node moves1Part3228 moves1Part3229)
/-- Generated certificate helper. -/
noncomputable def moves1Part3231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3233 : MoveTable := (.node moves1Part3231 moves1Part3232)
/-- Generated certificate helper. -/
noncomputable def moves1Part3234 : MoveTable := (.node moves1Part3230 moves1Part3233)
/-- Generated certificate helper. -/
noncomputable def moves1Part3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3237 : MoveTable := (.node moves1Part3235 moves1Part3236)
/-- Generated certificate helper. -/
noncomputable def moves1Part3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3240 : MoveTable := (.node moves1Part3238 moves1Part3239)
/-- Generated certificate helper. -/
noncomputable def moves1Part3241 : MoveTable := (.node moves1Part3237 moves1Part3240)
/-- Generated certificate helper. -/
noncomputable def moves1Part3242 : MoveTable := (.node moves1Part3234 moves1Part3241)
/-- Generated certificate helper. -/
noncomputable def moves1Part3243 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3245 : MoveTable := (.node moves1Part3243 moves1Part3244)
/-- Generated certificate helper. -/
noncomputable def moves1Part3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3248 : MoveTable := (.node moves1Part3246 moves1Part3247)
/-- Generated certificate helper. -/
noncomputable def moves1Part3249 : MoveTable := (.node moves1Part3245 moves1Part3248)
/-- Generated certificate helper. -/
noncomputable def moves1Part3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3252 : MoveTable := (.node moves1Part3250 moves1Part3251)
/-- Generated certificate helper. -/
noncomputable def moves1Part3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3255 : MoveTable := (.node moves1Part3253 moves1Part3254)
/-- Generated certificate helper. -/
noncomputable def moves1Part3256 : MoveTable := (.node moves1Part3252 moves1Part3255)
/-- Generated certificate helper. -/
noncomputable def moves1Part3257 : MoveTable := (.node moves1Part3249 moves1Part3256)
/-- Generated certificate helper. -/
noncomputable def moves1Part3258 : MoveTable := (.node moves1Part3242 moves1Part3257)
/-- Generated certificate helper. -/
noncomputable def moves1Part3259 : MoveTable := (.node moves1Part3227 moves1Part3258)
/-- Generated certificate helper. -/
noncomputable def moves1Part3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3261 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3262 : MoveTable := (.node moves1Part3260 moves1Part3261)
/-- Generated certificate helper. -/
noncomputable def moves1Part3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3265 : MoveTable := (.node moves1Part3263 moves1Part3264)
/-- Generated certificate helper. -/
noncomputable def moves1Part3266 : MoveTable := (.node moves1Part3262 moves1Part3265)
/-- Generated certificate helper. -/
noncomputable def moves1Part3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3268 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3269 : MoveTable := (.node moves1Part3267 moves1Part3268)
/-- Generated certificate helper. -/
noncomputable def moves1Part3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3272 : MoveTable := (.node moves1Part3270 moves1Part3271)
/-- Generated certificate helper. -/
noncomputable def moves1Part3273 : MoveTable := (.node moves1Part3269 moves1Part3272)
/-- Generated certificate helper. -/
noncomputable def moves1Part3274 : MoveTable := (.node moves1Part3266 moves1Part3273)
/-- Generated certificate helper. -/
noncomputable def moves1Part3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3276 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3277 : MoveTable := (.node moves1Part3275 moves1Part3276)
/-- Generated certificate helper. -/
noncomputable def moves1Part3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3280 : MoveTable := (.node moves1Part3278 moves1Part3279)
/-- Generated certificate helper. -/
noncomputable def moves1Part3281 : MoveTable := (.node moves1Part3277 moves1Part3280)
/-- Generated certificate helper. -/
noncomputable def moves1Part3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3284 : MoveTable := (.node moves1Part3282 moves1Part3283)
/-- Generated certificate helper. -/
noncomputable def moves1Part3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3287 : MoveTable := (.node moves1Part3285 moves1Part3286)
/-- Generated certificate helper. -/
noncomputable def moves1Part3288 : MoveTable := (.node moves1Part3284 moves1Part3287)
/-- Generated certificate helper. -/
noncomputable def moves1Part3289 : MoveTable := (.node moves1Part3281 moves1Part3288)
/-- Generated certificate helper. -/
noncomputable def moves1Part3290 : MoveTable := (.node moves1Part3274 moves1Part3289)
/-- Generated certificate helper. -/
noncomputable def moves1Part3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3292 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3293 : MoveTable := (.node moves1Part3291 moves1Part3292)
/-- Generated certificate helper. -/
noncomputable def moves1Part3294 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3296 : MoveTable := (.node moves1Part3294 moves1Part3295)
/-- Generated certificate helper. -/
noncomputable def moves1Part3297 : MoveTable := (.node moves1Part3293 moves1Part3296)
/-- Generated certificate helper. -/
noncomputable def moves1Part3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3299 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3300 : MoveTable := (.node moves1Part3298 moves1Part3299)
/-- Generated certificate helper. -/
noncomputable def moves1Part3301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3303 : MoveTable := (.node moves1Part3301 moves1Part3302)
/-- Generated certificate helper. -/
noncomputable def moves1Part3304 : MoveTable := (.node moves1Part3300 moves1Part3303)
/-- Generated certificate helper. -/
noncomputable def moves1Part3305 : MoveTable := (.node moves1Part3297 moves1Part3304)
/-- Generated certificate helper. -/
noncomputable def moves1Part3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3307 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3308 : MoveTable := (.node moves1Part3306 moves1Part3307)
/-- Generated certificate helper. -/
noncomputable def moves1Part3309 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3311 : MoveTable := (.node moves1Part3309 moves1Part3310)
/-- Generated certificate helper. -/
noncomputable def moves1Part3312 : MoveTable := (.node moves1Part3308 moves1Part3311)
/-- Generated certificate helper. -/
noncomputable def moves1Part3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3314 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3315 : MoveTable := (.node moves1Part3313 moves1Part3314)
/-- Generated certificate helper. -/
noncomputable def moves1Part3316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3318 : MoveTable := (.node moves1Part3316 moves1Part3317)
/-- Generated certificate helper. -/
noncomputable def moves1Part3319 : MoveTable := (.node moves1Part3315 moves1Part3318)
/-- Generated certificate helper. -/
noncomputable def moves1Part3320 : MoveTable := (.node moves1Part3312 moves1Part3319)
/-- Generated certificate helper. -/
noncomputable def moves1Part3321 : MoveTable := (.node moves1Part3305 moves1Part3320)
/-- Generated certificate helper. -/
noncomputable def moves1Part3322 : MoveTable := (.node moves1Part3290 moves1Part3321)
/-- Generated certificate helper. -/
noncomputable def moves1Part3323 : MoveTable := (.node moves1Part3259 moves1Part3322)
/-- Generated certificate helper. -/
noncomputable def moves1Part3324 : MoveTable := (.node moves1Part3196 moves1Part3323)
/-- Generated certificate helper. -/
noncomputable def moves1Part3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3326 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3327 : MoveTable := (.node moves1Part3325 moves1Part3326)
/-- Generated certificate helper. -/
noncomputable def moves1Part3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3330 : MoveTable := (.node moves1Part3328 moves1Part3329)
/-- Generated certificate helper. -/
noncomputable def moves1Part3331 : MoveTable := (.node moves1Part3327 moves1Part3330)
/-- Generated certificate helper. -/
noncomputable def moves1Part3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3334 : MoveTable := (.node moves1Part3332 moves1Part3333)
/-- Generated certificate helper. -/
noncomputable def moves1Part3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3337 : MoveTable := (.node moves1Part3335 moves1Part3336)
/-- Generated certificate helper. -/
noncomputable def moves1Part3338 : MoveTable := (.node moves1Part3334 moves1Part3337)
/-- Generated certificate helper. -/
noncomputable def moves1Part3339 : MoveTable := (.node moves1Part3331 moves1Part3338)
/-- Generated certificate helper. -/
noncomputable def moves1Part3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3342 : MoveTable := (.node moves1Part3340 moves1Part3341)
/-- Generated certificate helper. -/
noncomputable def moves1Part3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3345 : MoveTable := (.node moves1Part3343 moves1Part3344)
/-- Generated certificate helper. -/
noncomputable def moves1Part3346 : MoveTable := (.node moves1Part3342 moves1Part3345)
/-- Generated certificate helper. -/
noncomputable def moves1Part3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3348 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3349 : MoveTable := (.node moves1Part3347 moves1Part3348)
/-- Generated certificate helper. -/
noncomputable def moves1Part3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3352 : MoveTable := (.node moves1Part3350 moves1Part3351)
/-- Generated certificate helper. -/
noncomputable def moves1Part3353 : MoveTable := (.node moves1Part3349 moves1Part3352)
/-- Generated certificate helper. -/
noncomputable def moves1Part3354 : MoveTable := (.node moves1Part3346 moves1Part3353)
/-- Generated certificate helper. -/
noncomputable def moves1Part3355 : MoveTable := (.node moves1Part3339 moves1Part3354)
/-- Generated certificate helper. -/
noncomputable def moves1Part3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3358 : MoveTable := (.node moves1Part3356 moves1Part3357)
/-- Generated certificate helper. -/
noncomputable def moves1Part3359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3361 : MoveTable := (.node moves1Part3359 moves1Part3360)
/-- Generated certificate helper. -/
noncomputable def moves1Part3362 : MoveTable := (.node moves1Part3358 moves1Part3361)
/-- Generated certificate helper. -/
noncomputable def moves1Part3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3364 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3365 : MoveTable := (.node moves1Part3363 moves1Part3364)
/-- Generated certificate helper. -/
noncomputable def moves1Part3366 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3368 : MoveTable := (.node moves1Part3366 moves1Part3367)
/-- Generated certificate helper. -/
noncomputable def moves1Part3369 : MoveTable := (.node moves1Part3365 moves1Part3368)
/-- Generated certificate helper. -/
noncomputable def moves1Part3370 : MoveTable := (.node moves1Part3362 moves1Part3369)
/-- Generated certificate helper. -/
noncomputable def moves1Part3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3373 : MoveTable := (.node moves1Part3371 moves1Part3372)
/-- Generated certificate helper. -/
noncomputable def moves1Part3374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3376 : MoveTable := (.node moves1Part3374 moves1Part3375)
/-- Generated certificate helper. -/
noncomputable def moves1Part3377 : MoveTable := (.node moves1Part3373 moves1Part3376)
/-- Generated certificate helper. -/
noncomputable def moves1Part3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3379 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3380 : MoveTable := (.node moves1Part3378 moves1Part3379)
/-- Generated certificate helper. -/
noncomputable def moves1Part3381 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3383 : MoveTable := (.node moves1Part3381 moves1Part3382)
/-- Generated certificate helper. -/
noncomputable def moves1Part3384 : MoveTable := (.node moves1Part3380 moves1Part3383)
/-- Generated certificate helper. -/
noncomputable def moves1Part3385 : MoveTable := (.node moves1Part3377 moves1Part3384)
/-- Generated certificate helper. -/
noncomputable def moves1Part3386 : MoveTable := (.node moves1Part3370 moves1Part3385)
/-- Generated certificate helper. -/
noncomputable def moves1Part3387 : MoveTable := (.node moves1Part3355 moves1Part3386)
/-- Generated certificate helper. -/
noncomputable def moves1Part3388 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3390 : MoveTable := (.node moves1Part3388 moves1Part3389)
/-- Generated certificate helper. -/
noncomputable def moves1Part3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3393 : MoveTable := (.node moves1Part3391 moves1Part3392)
/-- Generated certificate helper. -/
noncomputable def moves1Part3394 : MoveTable := (.node moves1Part3390 moves1Part3393)
/-- Generated certificate helper. -/
noncomputable def moves1Part3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3397 : MoveTable := (.node moves1Part3395 moves1Part3396)
/-- Generated certificate helper. -/
noncomputable def moves1Part3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3400 : MoveTable := (.node moves1Part3398 moves1Part3399)
/-- Generated certificate helper. -/
noncomputable def moves1Part3401 : MoveTable := (.node moves1Part3397 moves1Part3400)
/-- Generated certificate helper. -/
noncomputable def moves1Part3402 : MoveTable := (.node moves1Part3394 moves1Part3401)
/-- Generated certificate helper. -/
noncomputable def moves1Part3403 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3405 : MoveTable := (.node moves1Part3403 moves1Part3404)
/-- Generated certificate helper. -/
noncomputable def moves1Part3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3408 : MoveTable := (.node moves1Part3406 moves1Part3407)
/-- Generated certificate helper. -/
noncomputable def moves1Part3409 : MoveTable := (.node moves1Part3405 moves1Part3408)
/-- Generated certificate helper. -/
noncomputable def moves1Part3410 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3412 : MoveTable := (.node moves1Part3410 moves1Part3411)
/-- Generated certificate helper. -/
noncomputable def moves1Part3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3415 : MoveTable := (.node moves1Part3413 moves1Part3414)
/-- Generated certificate helper. -/
noncomputable def moves1Part3416 : MoveTable := (.node moves1Part3412 moves1Part3415)
/-- Generated certificate helper. -/
noncomputable def moves1Part3417 : MoveTable := (.node moves1Part3409 moves1Part3416)
/-- Generated certificate helper. -/
noncomputable def moves1Part3418 : MoveTable := (.node moves1Part3402 moves1Part3417)
/-- Generated certificate helper. -/
noncomputable def moves1Part3419 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3421 : MoveTable := (.node moves1Part3419 moves1Part3420)
/-- Generated certificate helper. -/
noncomputable def moves1Part3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3424 : MoveTable := (.node moves1Part3422 moves1Part3423)
/-- Generated certificate helper. -/
noncomputable def moves1Part3425 : MoveTable := (.node moves1Part3421 moves1Part3424)
/-- Generated certificate helper. -/
noncomputable def moves1Part3426 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3428 : MoveTable := (.node moves1Part3426 moves1Part3427)
/-- Generated certificate helper. -/
noncomputable def moves1Part3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3430 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3431 : MoveTable := (.node moves1Part3429 moves1Part3430)
/-- Generated certificate helper. -/
noncomputable def moves1Part3432 : MoveTable := (.node moves1Part3428 moves1Part3431)
/-- Generated certificate helper. -/
noncomputable def moves1Part3433 : MoveTable := (.node moves1Part3425 moves1Part3432)
/-- Generated certificate helper. -/
noncomputable def moves1Part3434 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3436 : MoveTable := (.node moves1Part3434 moves1Part3435)
/-- Generated certificate helper. -/
noncomputable def moves1Part3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3439 : MoveTable := (.node moves1Part3437 moves1Part3438)
/-- Generated certificate helper. -/
noncomputable def moves1Part3440 : MoveTable := (.node moves1Part3436 moves1Part3439)
/-- Generated certificate helper. -/
noncomputable def moves1Part3441 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3443 : MoveTable := (.node moves1Part3441 moves1Part3442)
/-- Generated certificate helper. -/
noncomputable def moves1Part3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3445 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3446 : MoveTable := (.node moves1Part3444 moves1Part3445)
/-- Generated certificate helper. -/
noncomputable def moves1Part3447 : MoveTable := (.node moves1Part3443 moves1Part3446)
/-- Generated certificate helper. -/
noncomputable def moves1Part3448 : MoveTable := (.node moves1Part3440 moves1Part3447)
/-- Generated certificate helper. -/
noncomputable def moves1Part3449 : MoveTable := (.node moves1Part3433 moves1Part3448)
/-- Generated certificate helper. -/
noncomputable def moves1Part3450 : MoveTable := (.node moves1Part3418 moves1Part3449)
/-- Generated certificate helper. -/
noncomputable def moves1Part3451 : MoveTable := (.node moves1Part3387 moves1Part3450)
/-- Generated certificate helper. -/
noncomputable def moves1Part3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3454 : MoveTable := (.node moves1Part3452 moves1Part3453)
/-- Generated certificate helper. -/
noncomputable def moves1Part3455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3457 : MoveTable := (.node moves1Part3455 moves1Part3456)
/-- Generated certificate helper. -/
noncomputable def moves1Part3458 : MoveTable := (.node moves1Part3454 moves1Part3457)
/-- Generated certificate helper. -/
noncomputable def moves1Part3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3460 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3461 : MoveTable := (.node moves1Part3459 moves1Part3460)
/-- Generated certificate helper. -/
noncomputable def moves1Part3462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3464 : MoveTable := (.node moves1Part3462 moves1Part3463)
/-- Generated certificate helper. -/
noncomputable def moves1Part3465 : MoveTable := (.node moves1Part3461 moves1Part3464)
/-- Generated certificate helper. -/
noncomputable def moves1Part3466 : MoveTable := (.node moves1Part3458 moves1Part3465)
/-- Generated certificate helper. -/
noncomputable def moves1Part3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3469 : MoveTable := (.node moves1Part3467 moves1Part3468)
/-- Generated certificate helper. -/
noncomputable def moves1Part3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3472 : MoveTable := (.node moves1Part3470 moves1Part3471)
/-- Generated certificate helper. -/
noncomputable def moves1Part3473 : MoveTable := (.node moves1Part3469 moves1Part3472)
/-- Generated certificate helper. -/
noncomputable def moves1Part3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3476 : MoveTable := (.node moves1Part3474 moves1Part3475)
/-- Generated certificate helper. -/
noncomputable def moves1Part3477 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3479 : MoveTable := (.node moves1Part3477 moves1Part3478)
/-- Generated certificate helper. -/
noncomputable def moves1Part3480 : MoveTable := (.node moves1Part3476 moves1Part3479)
/-- Generated certificate helper. -/
noncomputable def moves1Part3481 : MoveTable := (.node moves1Part3473 moves1Part3480)
/-- Generated certificate helper. -/
noncomputable def moves1Part3482 : MoveTable := (.node moves1Part3466 moves1Part3481)
/-- Generated certificate helper. -/
noncomputable def moves1Part3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3485 : MoveTable := (.node moves1Part3483 moves1Part3484)
/-- Generated certificate helper. -/
noncomputable def moves1Part3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3487 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3488 : MoveTable := (.node moves1Part3486 moves1Part3487)
/-- Generated certificate helper. -/
noncomputable def moves1Part3489 : MoveTable := (.node moves1Part3485 moves1Part3488)
/-- Generated certificate helper. -/
noncomputable def moves1Part3490 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3492 : MoveTable := (.node moves1Part3490 moves1Part3491)
/-- Generated certificate helper. -/
noncomputable def moves1Part3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3495 : MoveTable := (.node moves1Part3493 moves1Part3494)
/-- Generated certificate helper. -/
noncomputable def moves1Part3496 : MoveTable := (.node moves1Part3492 moves1Part3495)
/-- Generated certificate helper. -/
noncomputable def moves1Part3497 : MoveTable := (.node moves1Part3489 moves1Part3496)
/-- Generated certificate helper. -/
noncomputable def moves1Part3498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3500 : MoveTable := (.node moves1Part3498 moves1Part3499)
/-- Generated certificate helper. -/
noncomputable def moves1Part3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3502 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3503 : MoveTable := (.node moves1Part3501 moves1Part3502)
/-- Generated certificate helper. -/
noncomputable def moves1Part3504 : MoveTable := (.node moves1Part3500 moves1Part3503)
/-- Generated certificate helper. -/
noncomputable def moves1Part3505 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3507 : MoveTable := (.node moves1Part3505 moves1Part3506)
/-- Generated certificate helper. -/
noncomputable def moves1Part3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3510 : MoveTable := (.node moves1Part3508 moves1Part3509)
/-- Generated certificate helper. -/
noncomputable def moves1Part3511 : MoveTable := (.node moves1Part3507 moves1Part3510)
/-- Generated certificate helper. -/
noncomputable def moves1Part3512 : MoveTable := (.node moves1Part3504 moves1Part3511)
/-- Generated certificate helper. -/
noncomputable def moves1Part3513 : MoveTable := (.node moves1Part3497 moves1Part3512)
/-- Generated certificate helper. -/
noncomputable def moves1Part3514 : MoveTable := (.node moves1Part3482 moves1Part3513)
/-- Generated certificate helper. -/
noncomputable def moves1Part3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3516 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3517 : MoveTable := (.node moves1Part3515 moves1Part3516)
/-- Generated certificate helper. -/
noncomputable def moves1Part3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3520 : MoveTable := (.node moves1Part3518 moves1Part3519)
/-- Generated certificate helper. -/
noncomputable def moves1Part3521 : MoveTable := (.node moves1Part3517 moves1Part3520)
/-- Generated certificate helper. -/
noncomputable def moves1Part3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3523 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3524 : MoveTable := (.node moves1Part3522 moves1Part3523)
/-- Generated certificate helper. -/
noncomputable def moves1Part3525 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3527 : MoveTable := (.node moves1Part3525 moves1Part3526)
/-- Generated certificate helper. -/
noncomputable def moves1Part3528 : MoveTable := (.node moves1Part3524 moves1Part3527)
/-- Generated certificate helper. -/
noncomputable def moves1Part3529 : MoveTable := (.node moves1Part3521 moves1Part3528)
/-- Generated certificate helper. -/
noncomputable def moves1Part3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3532 : MoveTable := (.node moves1Part3530 moves1Part3531)
/-- Generated certificate helper. -/
noncomputable def moves1Part3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3535 : MoveTable := (.node moves1Part3533 moves1Part3534)
/-- Generated certificate helper. -/
noncomputable def moves1Part3536 : MoveTable := (.node moves1Part3532 moves1Part3535)
/-- Generated certificate helper. -/
noncomputable def moves1Part3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3538 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3539 : MoveTable := (.node moves1Part3537 moves1Part3538)
/-- Generated certificate helper. -/
noncomputable def moves1Part3540 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3542 : MoveTable := (.node moves1Part3540 moves1Part3541)
/-- Generated certificate helper. -/
noncomputable def moves1Part3543 : MoveTable := (.node moves1Part3539 moves1Part3542)
/-- Generated certificate helper. -/
noncomputable def moves1Part3544 : MoveTable := (.node moves1Part3536 moves1Part3543)
/-- Generated certificate helper. -/
noncomputable def moves1Part3545 : MoveTable := (.node moves1Part3529 moves1Part3544)
/-- Generated certificate helper. -/
noncomputable def moves1Part3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3547 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3548 : MoveTable := (.node moves1Part3546 moves1Part3547)
/-- Generated certificate helper. -/
noncomputable def moves1Part3549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3551 : MoveTable := (.node moves1Part3549 moves1Part3550)
/-- Generated certificate helper. -/
noncomputable def moves1Part3552 : MoveTable := (.node moves1Part3548 moves1Part3551)
/-- Generated certificate helper. -/
noncomputable def moves1Part3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3555 : MoveTable := (.node moves1Part3553 moves1Part3554)
/-- Generated certificate helper. -/
noncomputable def moves1Part3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3558 : MoveTable := (.node moves1Part3556 moves1Part3557)
/-- Generated certificate helper. -/
noncomputable def moves1Part3559 : MoveTable := (.node moves1Part3555 moves1Part3558)
/-- Generated certificate helper. -/
noncomputable def moves1Part3560 : MoveTable := (.node moves1Part3552 moves1Part3559)
/-- Generated certificate helper. -/
noncomputable def moves1Part3561 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3562 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3563 : MoveTable := (.node moves1Part3561 moves1Part3562)
/-- Generated certificate helper. -/
noncomputable def moves1Part3564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3566 : MoveTable := (.node moves1Part3564 moves1Part3565)
/-- Generated certificate helper. -/
noncomputable def moves1Part3567 : MoveTable := (.node moves1Part3563 moves1Part3566)
/-- Generated certificate helper. -/
noncomputable def moves1Part3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3570 : MoveTable := (.node moves1Part3568 moves1Part3569)
/-- Generated certificate helper. -/
noncomputable def moves1Part3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3573 : MoveTable := (.node moves1Part3571 moves1Part3572)
/-- Generated certificate helper. -/
noncomputable def moves1Part3574 : MoveTable := (.node moves1Part3570 moves1Part3573)
/-- Generated certificate helper. -/
noncomputable def moves1Part3575 : MoveTable := (.node moves1Part3567 moves1Part3574)
/-- Generated certificate helper. -/
noncomputable def moves1Part3576 : MoveTable := (.node moves1Part3560 moves1Part3575)
/-- Generated certificate helper. -/
noncomputable def moves1Part3577 : MoveTable := (.node moves1Part3545 moves1Part3576)
/-- Generated certificate helper. -/
noncomputable def moves1Part3578 : MoveTable := (.node moves1Part3514 moves1Part3577)
/-- Generated certificate helper. -/
noncomputable def moves1Part3579 : MoveTable := (.node moves1Part3451 moves1Part3578)
/-- Generated certificate helper. -/
noncomputable def moves1Part3580 : MoveTable := (.node moves1Part3324 moves1Part3579)
/-- Generated certificate helper. -/
noncomputable def moves1Part3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3583 : MoveTable := (.node moves1Part3581 moves1Part3582)
/-- Generated certificate helper. -/
noncomputable def moves1Part3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3586 : MoveTable := (.node moves1Part3584 moves1Part3585)
/-- Generated certificate helper. -/
noncomputable def moves1Part3587 : MoveTable := (.node moves1Part3583 moves1Part3586)
/-- Generated certificate helper. -/
noncomputable def moves1Part3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3590 : MoveTable := (.node moves1Part3588 moves1Part3589)
/-- Generated certificate helper. -/
noncomputable def moves1Part3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3593 : MoveTable := (.node moves1Part3591 moves1Part3592)
/-- Generated certificate helper. -/
noncomputable def moves1Part3594 : MoveTable := (.node moves1Part3590 moves1Part3593)
/-- Generated certificate helper. -/
noncomputable def moves1Part3595 : MoveTable := (.node moves1Part3587 moves1Part3594)
/-- Generated certificate helper. -/
noncomputable def moves1Part3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3598 : MoveTable := (.node moves1Part3596 moves1Part3597)
/-- Generated certificate helper. -/
noncomputable def moves1Part3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3600 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3601 : MoveTable := (.node moves1Part3599 moves1Part3600)
/-- Generated certificate helper. -/
noncomputable def moves1Part3602 : MoveTable := (.node moves1Part3598 moves1Part3601)
/-- Generated certificate helper. -/
noncomputable def moves1Part3603 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3605 : MoveTable := (.node moves1Part3603 moves1Part3604)
/-- Generated certificate helper. -/
noncomputable def moves1Part3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3608 : MoveTable := (.node moves1Part3606 moves1Part3607)
/-- Generated certificate helper. -/
noncomputable def moves1Part3609 : MoveTable := (.node moves1Part3605 moves1Part3608)
/-- Generated certificate helper. -/
noncomputable def moves1Part3610 : MoveTable := (.node moves1Part3602 moves1Part3609)
/-- Generated certificate helper. -/
noncomputable def moves1Part3611 : MoveTable := (.node moves1Part3595 moves1Part3610)
/-- Generated certificate helper. -/
noncomputable def moves1Part3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3614 : MoveTable := (.node moves1Part3612 moves1Part3613)
/-- Generated certificate helper. -/
noncomputable def moves1Part3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3617 : MoveTable := (.node moves1Part3615 moves1Part3616)
/-- Generated certificate helper. -/
noncomputable def moves1Part3618 : MoveTable := (.node moves1Part3614 moves1Part3617)
/-- Generated certificate helper. -/
noncomputable def moves1Part3619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3621 : MoveTable := (.node moves1Part3619 moves1Part3620)
/-- Generated certificate helper. -/
noncomputable def moves1Part3622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3624 : MoveTable := (.node moves1Part3622 moves1Part3623)
/-- Generated certificate helper. -/
noncomputable def moves1Part3625 : MoveTable := (.node moves1Part3621 moves1Part3624)
/-- Generated certificate helper. -/
noncomputable def moves1Part3626 : MoveTable := (.node moves1Part3618 moves1Part3625)
/-- Generated certificate helper. -/
noncomputable def moves1Part3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3629 : MoveTable := (.node moves1Part3627 moves1Part3628)
/-- Generated certificate helper. -/
noncomputable def moves1Part3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3631 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3632 : MoveTable := (.node moves1Part3630 moves1Part3631)
/-- Generated certificate helper. -/
noncomputable def moves1Part3633 : MoveTable := (.node moves1Part3629 moves1Part3632)
/-- Generated certificate helper. -/
noncomputable def moves1Part3634 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3636 : MoveTable := (.node moves1Part3634 moves1Part3635)
/-- Generated certificate helper. -/
noncomputable def moves1Part3637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3639 : MoveTable := (.node moves1Part3637 moves1Part3638)
/-- Generated certificate helper. -/
noncomputable def moves1Part3640 : MoveTable := (.node moves1Part3636 moves1Part3639)
/-- Generated certificate helper. -/
noncomputable def moves1Part3641 : MoveTable := (.node moves1Part3633 moves1Part3640)
/-- Generated certificate helper. -/
noncomputable def moves1Part3642 : MoveTable := (.node moves1Part3626 moves1Part3641)
/-- Generated certificate helper. -/
noncomputable def moves1Part3643 : MoveTable := (.node moves1Part3611 moves1Part3642)
/-- Generated certificate helper. -/
noncomputable def moves1Part3644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3646 : MoveTable := (.node moves1Part3644 moves1Part3645)
/-- Generated certificate helper. -/
noncomputable def moves1Part3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3649 : MoveTable := (.node moves1Part3647 moves1Part3648)
/-- Generated certificate helper. -/
noncomputable def moves1Part3650 : MoveTable := (.node moves1Part3646 moves1Part3649)
/-- Generated certificate helper. -/
noncomputable def moves1Part3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3652 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3653 : MoveTable := (.node moves1Part3651 moves1Part3652)
/-- Generated certificate helper. -/
noncomputable def moves1Part3654 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3656 : MoveTable := (.node moves1Part3654 moves1Part3655)
/-- Generated certificate helper. -/
noncomputable def moves1Part3657 : MoveTable := (.node moves1Part3653 moves1Part3656)
/-- Generated certificate helper. -/
noncomputable def moves1Part3658 : MoveTable := (.node moves1Part3650 moves1Part3657)
/-- Generated certificate helper. -/
noncomputable def moves1Part3659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3661 : MoveTable := (.node moves1Part3659 moves1Part3660)
/-- Generated certificate helper. -/
noncomputable def moves1Part3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3664 : MoveTable := (.node moves1Part3662 moves1Part3663)
/-- Generated certificate helper. -/
noncomputable def moves1Part3665 : MoveTable := (.node moves1Part3661 moves1Part3664)
/-- Generated certificate helper. -/
noncomputable def moves1Part3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3667 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3668 : MoveTable := (.node moves1Part3666 moves1Part3667)
/-- Generated certificate helper. -/
noncomputable def moves1Part3669 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3671 : MoveTable := (.node moves1Part3669 moves1Part3670)
/-- Generated certificate helper. -/
noncomputable def moves1Part3672 : MoveTable := (.node moves1Part3668 moves1Part3671)
/-- Generated certificate helper. -/
noncomputable def moves1Part3673 : MoveTable := (.node moves1Part3665 moves1Part3672)
/-- Generated certificate helper. -/
noncomputable def moves1Part3674 : MoveTable := (.node moves1Part3658 moves1Part3673)
/-- Generated certificate helper. -/
noncomputable def moves1Part3675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3677 : MoveTable := (.node moves1Part3675 moves1Part3676)
/-- Generated certificate helper. -/
noncomputable def moves1Part3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3680 : MoveTable := (.node moves1Part3678 moves1Part3679)
/-- Generated certificate helper. -/
noncomputable def moves1Part3681 : MoveTable := (.node moves1Part3677 moves1Part3680)
/-- Generated certificate helper. -/
noncomputable def moves1Part3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3684 : MoveTable := (.node moves1Part3682 moves1Part3683)
/-- Generated certificate helper. -/
noncomputable def moves1Part3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3686 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3687 : MoveTable := (.node moves1Part3685 moves1Part3686)
/-- Generated certificate helper. -/
noncomputable def moves1Part3688 : MoveTable := (.node moves1Part3684 moves1Part3687)
/-- Generated certificate helper. -/
noncomputable def moves1Part3689 : MoveTable := (.node moves1Part3681 moves1Part3688)
/-- Generated certificate helper. -/
noncomputable def moves1Part3690 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3692 : MoveTable := (.node moves1Part3690 moves1Part3691)
/-- Generated certificate helper. -/
noncomputable def moves1Part3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3695 : MoveTable := (.node moves1Part3693 moves1Part3694)
/-- Generated certificate helper. -/
noncomputable def moves1Part3696 : MoveTable := (.node moves1Part3692 moves1Part3695)
/-- Generated certificate helper. -/
noncomputable def moves1Part3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3699 : MoveTable := (.node moves1Part3697 moves1Part3698)
/-- Generated certificate helper. -/
noncomputable def moves1Part3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3701 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3702 : MoveTable := (.node moves1Part3700 moves1Part3701)
/-- Generated certificate helper. -/
noncomputable def moves1Part3703 : MoveTable := (.node moves1Part3699 moves1Part3702)
/-- Generated certificate helper. -/
noncomputable def moves1Part3704 : MoveTable := (.node moves1Part3696 moves1Part3703)
/-- Generated certificate helper. -/
noncomputable def moves1Part3705 : MoveTable := (.node moves1Part3689 moves1Part3704)
/-- Generated certificate helper. -/
noncomputable def moves1Part3706 : MoveTable := (.node moves1Part3674 moves1Part3705)
/-- Generated certificate helper. -/
noncomputable def moves1Part3707 : MoveTable := (.node moves1Part3643 moves1Part3706)
/-- Generated certificate helper. -/
noncomputable def moves1Part3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3709 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3710 : MoveTable := (.node moves1Part3708 moves1Part3709)
/-- Generated certificate helper. -/
noncomputable def moves1Part3711 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3713 : MoveTable := (.node moves1Part3711 moves1Part3712)
/-- Generated certificate helper. -/
noncomputable def moves1Part3714 : MoveTable := (.node moves1Part3710 moves1Part3713)
/-- Generated certificate helper. -/
noncomputable def moves1Part3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3717 : MoveTable := (.node moves1Part3715 moves1Part3716)
/-- Generated certificate helper. -/
noncomputable def moves1Part3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3720 : MoveTable := (.node moves1Part3718 moves1Part3719)
/-- Generated certificate helper. -/
noncomputable def moves1Part3721 : MoveTable := (.node moves1Part3717 moves1Part3720)
/-- Generated certificate helper. -/
noncomputable def moves1Part3722 : MoveTable := (.node moves1Part3714 moves1Part3721)
/-- Generated certificate helper. -/
noncomputable def moves1Part3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3724 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3725 : MoveTable := (.node moves1Part3723 moves1Part3724)
/-- Generated certificate helper. -/
noncomputable def moves1Part3726 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3728 : MoveTable := (.node moves1Part3726 moves1Part3727)
/-- Generated certificate helper. -/
noncomputable def moves1Part3729 : MoveTable := (.node moves1Part3725 moves1Part3728)
/-- Generated certificate helper. -/
noncomputable def moves1Part3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3732 : MoveTable := (.node moves1Part3730 moves1Part3731)
/-- Generated certificate helper. -/
noncomputable def moves1Part3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3735 : MoveTable := (.node moves1Part3733 moves1Part3734)
/-- Generated certificate helper. -/
noncomputable def moves1Part3736 : MoveTable := (.node moves1Part3732 moves1Part3735)
/-- Generated certificate helper. -/
noncomputable def moves1Part3737 : MoveTable := (.node moves1Part3729 moves1Part3736)
/-- Generated certificate helper. -/
noncomputable def moves1Part3738 : MoveTable := (.node moves1Part3722 moves1Part3737)
/-- Generated certificate helper. -/
noncomputable def moves1Part3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3741 : MoveTable := (.node moves1Part3739 moves1Part3740)
/-- Generated certificate helper. -/
noncomputable def moves1Part3742 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3744 : MoveTable := (.node moves1Part3742 moves1Part3743)
/-- Generated certificate helper. -/
noncomputable def moves1Part3745 : MoveTable := (.node moves1Part3741 moves1Part3744)
/-- Generated certificate helper. -/
noncomputable def moves1Part3746 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3748 : MoveTable := (.node moves1Part3746 moves1Part3747)
/-- Generated certificate helper. -/
noncomputable def moves1Part3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3751 : MoveTable := (.node moves1Part3749 moves1Part3750)
/-- Generated certificate helper. -/
noncomputable def moves1Part3752 : MoveTable := (.node moves1Part3748 moves1Part3751)
/-- Generated certificate helper. -/
noncomputable def moves1Part3753 : MoveTable := (.node moves1Part3745 moves1Part3752)
/-- Generated certificate helper. -/
noncomputable def moves1Part3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3756 : MoveTable := (.node moves1Part3754 moves1Part3755)
/-- Generated certificate helper. -/
noncomputable def moves1Part3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3759 : MoveTable := (.node moves1Part3757 moves1Part3758)
/-- Generated certificate helper. -/
noncomputable def moves1Part3760 : MoveTable := (.node moves1Part3756 moves1Part3759)
/-- Generated certificate helper. -/
noncomputable def moves1Part3761 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3763 : MoveTable := (.node moves1Part3761 moves1Part3762)
/-- Generated certificate helper. -/
noncomputable def moves1Part3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3766 : MoveTable := (.node moves1Part3764 moves1Part3765)
/-- Generated certificate helper. -/
noncomputable def moves1Part3767 : MoveTable := (.node moves1Part3763 moves1Part3766)
/-- Generated certificate helper. -/
noncomputable def moves1Part3768 : MoveTable := (.node moves1Part3760 moves1Part3767)
/-- Generated certificate helper. -/
noncomputable def moves1Part3769 : MoveTable := (.node moves1Part3753 moves1Part3768)
/-- Generated certificate helper. -/
noncomputable def moves1Part3770 : MoveTable := (.node moves1Part3738 moves1Part3769)
/-- Generated certificate helper. -/
noncomputable def moves1Part3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3773 : MoveTable := (.node moves1Part3771 moves1Part3772)
/-- Generated certificate helper. -/
noncomputable def moves1Part3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3776 : MoveTable := (.node moves1Part3774 moves1Part3775)
/-- Generated certificate helper. -/
noncomputable def moves1Part3777 : MoveTable := (.node moves1Part3773 moves1Part3776)
/-- Generated certificate helper. -/
noncomputable def moves1Part3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3779 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3780 : MoveTable := (.node moves1Part3778 moves1Part3779)
/-- Generated certificate helper. -/
noncomputable def moves1Part3781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3783 : MoveTable := (.node moves1Part3781 moves1Part3782)
/-- Generated certificate helper. -/
noncomputable def moves1Part3784 : MoveTable := (.node moves1Part3780 moves1Part3783)
/-- Generated certificate helper. -/
noncomputable def moves1Part3785 : MoveTable := (.node moves1Part3777 moves1Part3784)
/-- Generated certificate helper. -/
noncomputable def moves1Part3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3788 : MoveTable := (.node moves1Part3786 moves1Part3787)
/-- Generated certificate helper. -/
noncomputable def moves1Part3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3791 : MoveTable := (.node moves1Part3789 moves1Part3790)
/-- Generated certificate helper. -/
noncomputable def moves1Part3792 : MoveTable := (.node moves1Part3788 moves1Part3791)
/-- Generated certificate helper. -/
noncomputable def moves1Part3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3794 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3795 : MoveTable := (.node moves1Part3793 moves1Part3794)
/-- Generated certificate helper. -/
noncomputable def moves1Part3796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3798 : MoveTable := (.node moves1Part3796 moves1Part3797)
/-- Generated certificate helper. -/
noncomputable def moves1Part3799 : MoveTable := (.node moves1Part3795 moves1Part3798)
/-- Generated certificate helper. -/
noncomputable def moves1Part3800 : MoveTable := (.node moves1Part3792 moves1Part3799)
/-- Generated certificate helper. -/
noncomputable def moves1Part3801 : MoveTable := (.node moves1Part3785 moves1Part3800)
/-- Generated certificate helper. -/
noncomputable def moves1Part3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3804 : MoveTable := (.node moves1Part3802 moves1Part3803)
/-- Generated certificate helper. -/
noncomputable def moves1Part3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3807 : MoveTable := (.node moves1Part3805 moves1Part3806)
/-- Generated certificate helper. -/
noncomputable def moves1Part3808 : MoveTable := (.node moves1Part3804 moves1Part3807)
/-- Generated certificate helper. -/
noncomputable def moves1Part3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3810 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3811 : MoveTable := (.node moves1Part3809 moves1Part3810)
/-- Generated certificate helper. -/
noncomputable def moves1Part3812 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3814 : MoveTable := (.node moves1Part3812 moves1Part3813)
/-- Generated certificate helper. -/
noncomputable def moves1Part3815 : MoveTable := (.node moves1Part3811 moves1Part3814)
/-- Generated certificate helper. -/
noncomputable def moves1Part3816 : MoveTable := (.node moves1Part3808 moves1Part3815)
/-- Generated certificate helper. -/
noncomputable def moves1Part3817 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3819 : MoveTable := (.node moves1Part3817 moves1Part3818)
/-- Generated certificate helper. -/
noncomputable def moves1Part3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3822 : MoveTable := (.node moves1Part3820 moves1Part3821)
/-- Generated certificate helper. -/
noncomputable def moves1Part3823 : MoveTable := (.node moves1Part3819 moves1Part3822)
/-- Generated certificate helper. -/
noncomputable def moves1Part3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3825 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3826 : MoveTable := (.node moves1Part3824 moves1Part3825)
/-- Generated certificate helper. -/
noncomputable def moves1Part3827 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3829 : MoveTable := (.node moves1Part3827 moves1Part3828)
/-- Generated certificate helper. -/
noncomputable def moves1Part3830 : MoveTable := (.node moves1Part3826 moves1Part3829)
/-- Generated certificate helper. -/
noncomputable def moves1Part3831 : MoveTable := (.node moves1Part3823 moves1Part3830)
/-- Generated certificate helper. -/
noncomputable def moves1Part3832 : MoveTable := (.node moves1Part3816 moves1Part3831)
/-- Generated certificate helper. -/
noncomputable def moves1Part3833 : MoveTable := (.node moves1Part3801 moves1Part3832)
/-- Generated certificate helper. -/
noncomputable def moves1Part3834 : MoveTable := (.node moves1Part3770 moves1Part3833)
/-- Generated certificate helper. -/
noncomputable def moves1Part3835 : MoveTable := (.node moves1Part3707 moves1Part3834)
/-- Generated certificate helper. -/
noncomputable def moves1Part3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3837 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3838 : MoveTable := (.node moves1Part3836 moves1Part3837)
/-- Generated certificate helper. -/
noncomputable def moves1Part3839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3841 : MoveTable := (.node moves1Part3839 moves1Part3840)
/-- Generated certificate helper. -/
noncomputable def moves1Part3842 : MoveTable := (.node moves1Part3838 moves1Part3841)
/-- Generated certificate helper. -/
noncomputable def moves1Part3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3845 : MoveTable := (.node moves1Part3843 moves1Part3844)
/-- Generated certificate helper. -/
noncomputable def moves1Part3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3848 : MoveTable := (.node moves1Part3846 moves1Part3847)
/-- Generated certificate helper. -/
noncomputable def moves1Part3849 : MoveTable := (.node moves1Part3845 moves1Part3848)
/-- Generated certificate helper. -/
noncomputable def moves1Part3850 : MoveTable := (.node moves1Part3842 moves1Part3849)
/-- Generated certificate helper. -/
noncomputable def moves1Part3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3852 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3853 : MoveTable := (.node moves1Part3851 moves1Part3852)
/-- Generated certificate helper. -/
noncomputable def moves1Part3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3856 : MoveTable := (.node moves1Part3854 moves1Part3855)
/-- Generated certificate helper. -/
noncomputable def moves1Part3857 : MoveTable := (.node moves1Part3853 moves1Part3856)
/-- Generated certificate helper. -/
noncomputable def moves1Part3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3860 : MoveTable := (.node moves1Part3858 moves1Part3859)
/-- Generated certificate helper. -/
noncomputable def moves1Part3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3863 : MoveTable := (.node moves1Part3861 moves1Part3862)
/-- Generated certificate helper. -/
noncomputable def moves1Part3864 : MoveTable := (.node moves1Part3860 moves1Part3863)
/-- Generated certificate helper. -/
noncomputable def moves1Part3865 : MoveTable := (.node moves1Part3857 moves1Part3864)
/-- Generated certificate helper. -/
noncomputable def moves1Part3866 : MoveTable := (.node moves1Part3850 moves1Part3865)
/-- Generated certificate helper. -/
noncomputable def moves1Part3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3868 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3869 : MoveTable := (.node moves1Part3867 moves1Part3868)
/-- Generated certificate helper. -/
noncomputable def moves1Part3870 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3872 : MoveTable := (.node moves1Part3870 moves1Part3871)
/-- Generated certificate helper. -/
noncomputable def moves1Part3873 : MoveTable := (.node moves1Part3869 moves1Part3872)
/-- Generated certificate helper. -/
noncomputable def moves1Part3874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3876 : MoveTable := (.node moves1Part3874 moves1Part3875)
/-- Generated certificate helper. -/
noncomputable def moves1Part3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3879 : MoveTable := (.node moves1Part3877 moves1Part3878)
/-- Generated certificate helper. -/
noncomputable def moves1Part3880 : MoveTable := (.node moves1Part3876 moves1Part3879)
/-- Generated certificate helper. -/
noncomputable def moves1Part3881 : MoveTable := (.node moves1Part3873 moves1Part3880)
/-- Generated certificate helper. -/
noncomputable def moves1Part3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3883 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3884 : MoveTable := (.node moves1Part3882 moves1Part3883)
/-- Generated certificate helper. -/
noncomputable def moves1Part3885 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3887 : MoveTable := (.node moves1Part3885 moves1Part3886)
/-- Generated certificate helper. -/
noncomputable def moves1Part3888 : MoveTable := (.node moves1Part3884 moves1Part3887)
/-- Generated certificate helper. -/
noncomputable def moves1Part3889 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3891 : MoveTable := (.node moves1Part3889 moves1Part3890)
/-- Generated certificate helper. -/
noncomputable def moves1Part3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3894 : MoveTable := (.node moves1Part3892 moves1Part3893)
/-- Generated certificate helper. -/
noncomputable def moves1Part3895 : MoveTable := (.node moves1Part3891 moves1Part3894)
/-- Generated certificate helper. -/
noncomputable def moves1Part3896 : MoveTable := (.node moves1Part3888 moves1Part3895)
/-- Generated certificate helper. -/
noncomputable def moves1Part3897 : MoveTable := (.node moves1Part3881 moves1Part3896)
/-- Generated certificate helper. -/
noncomputable def moves1Part3898 : MoveTable := (.node moves1Part3866 moves1Part3897)
/-- Generated certificate helper. -/
noncomputable def moves1Part3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3901 : MoveTable := (.node moves1Part3899 moves1Part3900)
/-- Generated certificate helper. -/
noncomputable def moves1Part3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3904 : MoveTable := (.node moves1Part3902 moves1Part3903)
/-- Generated certificate helper. -/
noncomputable def moves1Part3905 : MoveTable := (.node moves1Part3901 moves1Part3904)
/-- Generated certificate helper. -/
noncomputable def moves1Part3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3908 : MoveTable := (.node moves1Part3906 moves1Part3907)
/-- Generated certificate helper. -/
noncomputable def moves1Part3909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3911 : MoveTable := (.node moves1Part3909 moves1Part3910)
/-- Generated certificate helper. -/
noncomputable def moves1Part3912 : MoveTable := (.node moves1Part3908 moves1Part3911)
/-- Generated certificate helper. -/
noncomputable def moves1Part3913 : MoveTable := (.node moves1Part3905 moves1Part3912)
/-- Generated certificate helper. -/
noncomputable def moves1Part3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3916 : MoveTable := (.node moves1Part3914 moves1Part3915)
/-- Generated certificate helper. -/
noncomputable def moves1Part3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3919 : MoveTable := (.node moves1Part3917 moves1Part3918)
/-- Generated certificate helper. -/
noncomputable def moves1Part3920 : MoveTable := (.node moves1Part3916 moves1Part3919)
/-- Generated certificate helper. -/
noncomputable def moves1Part3921 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3923 : MoveTable := (.node moves1Part3921 moves1Part3922)
/-- Generated certificate helper. -/
noncomputable def moves1Part3924 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3926 : MoveTable := (.node moves1Part3924 moves1Part3925)
/-- Generated certificate helper. -/
noncomputable def moves1Part3927 : MoveTable := (.node moves1Part3923 moves1Part3926)
/-- Generated certificate helper. -/
noncomputable def moves1Part3928 : MoveTable := (.node moves1Part3920 moves1Part3927)
/-- Generated certificate helper. -/
noncomputable def moves1Part3929 : MoveTable := (.node moves1Part3913 moves1Part3928)
/-- Generated certificate helper. -/
noncomputable def moves1Part3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3932 : MoveTable := (.node moves1Part3930 moves1Part3931)
/-- Generated certificate helper. -/
noncomputable def moves1Part3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3934 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3935 : MoveTable := (.node moves1Part3933 moves1Part3934)
/-- Generated certificate helper. -/
noncomputable def moves1Part3936 : MoveTable := (.node moves1Part3932 moves1Part3935)
/-- Generated certificate helper. -/
noncomputable def moves1Part3937 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3939 : MoveTable := (.node moves1Part3937 moves1Part3938)
/-- Generated certificate helper. -/
noncomputable def moves1Part3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3942 : MoveTable := (.node moves1Part3940 moves1Part3941)
/-- Generated certificate helper. -/
noncomputable def moves1Part3943 : MoveTable := (.node moves1Part3939 moves1Part3942)
/-- Generated certificate helper. -/
noncomputable def moves1Part3944 : MoveTable := (.node moves1Part3936 moves1Part3943)
/-- Generated certificate helper. -/
noncomputable def moves1Part3945 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3947 : MoveTable := (.node moves1Part3945 moves1Part3946)
/-- Generated certificate helper. -/
noncomputable def moves1Part3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3949 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3950 : MoveTable := (.node moves1Part3948 moves1Part3949)
/-- Generated certificate helper. -/
noncomputable def moves1Part3951 : MoveTable := (.node moves1Part3947 moves1Part3950)
/-- Generated certificate helper. -/
noncomputable def moves1Part3952 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3954 : MoveTable := (.node moves1Part3952 moves1Part3953)
/-- Generated certificate helper. -/
noncomputable def moves1Part3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3957 : MoveTable := (.node moves1Part3955 moves1Part3956)
/-- Generated certificate helper. -/
noncomputable def moves1Part3958 : MoveTable := (.node moves1Part3954 moves1Part3957)
/-- Generated certificate helper. -/
noncomputable def moves1Part3959 : MoveTable := (.node moves1Part3951 moves1Part3958)
/-- Generated certificate helper. -/
noncomputable def moves1Part3960 : MoveTable := (.node moves1Part3944 moves1Part3959)
/-- Generated certificate helper. -/
noncomputable def moves1Part3961 : MoveTable := (.node moves1Part3929 moves1Part3960)
/-- Generated certificate helper. -/
noncomputable def moves1Part3962 : MoveTable := (.node moves1Part3898 moves1Part3961)
/-- Generated certificate helper. -/
noncomputable def moves1Part3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3964 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3965 : MoveTable := (.node moves1Part3963 moves1Part3964)
/-- Generated certificate helper. -/
noncomputable def moves1Part3966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3968 : MoveTable := (.node moves1Part3966 moves1Part3967)
/-- Generated certificate helper. -/
noncomputable def moves1Part3969 : MoveTable := (.node moves1Part3965 moves1Part3968)
/-- Generated certificate helper. -/
noncomputable def moves1Part3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3971 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3972 : MoveTable := (.node moves1Part3970 moves1Part3971)
/-- Generated certificate helper. -/
noncomputable def moves1Part3973 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3975 : MoveTable := (.node moves1Part3973 moves1Part3974)
/-- Generated certificate helper. -/
noncomputable def moves1Part3976 : MoveTable := (.node moves1Part3972 moves1Part3975)
/-- Generated certificate helper. -/
noncomputable def moves1Part3977 : MoveTable := (.node moves1Part3969 moves1Part3976)
/-- Generated certificate helper. -/
noncomputable def moves1Part3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3980 : MoveTable := (.node moves1Part3978 moves1Part3979)
/-- Generated certificate helper. -/
noncomputable def moves1Part3981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3983 : MoveTable := (.node moves1Part3981 moves1Part3982)
/-- Generated certificate helper. -/
noncomputable def moves1Part3984 : MoveTable := (.node moves1Part3980 moves1Part3983)
/-- Generated certificate helper. -/
noncomputable def moves1Part3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3986 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3987 : MoveTable := (.node moves1Part3985 moves1Part3986)
/-- Generated certificate helper. -/
noncomputable def moves1Part3988 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3990 : MoveTable := (.node moves1Part3988 moves1Part3989)
/-- Generated certificate helper. -/
noncomputable def moves1Part3991 : MoveTable := (.node moves1Part3987 moves1Part3990)
/-- Generated certificate helper. -/
noncomputable def moves1Part3992 : MoveTable := (.node moves1Part3984 moves1Part3991)
/-- Generated certificate helper. -/
noncomputable def moves1Part3993 : MoveTable := (.node moves1Part3977 moves1Part3992)
/-- Generated certificate helper. -/
noncomputable def moves1Part3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3996 : MoveTable := (.node moves1Part3994 moves1Part3995)
/-- Generated certificate helper. -/
noncomputable def moves1Part3997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part3999 : MoveTable := (.node moves1Part3997 moves1Part3998)
/-- Generated certificate helper. -/
noncomputable def moves1Part4000 : MoveTable := (.node moves1Part3996 moves1Part3999)
/-- Generated certificate helper. -/
noncomputable def moves1Part4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4003 : MoveTable := (.node moves1Part4001 moves1Part4002)
/-- Generated certificate helper. -/
noncomputable def moves1Part4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4006 : MoveTable := (.node moves1Part4004 moves1Part4005)
/-- Generated certificate helper. -/
noncomputable def moves1Part4007 : MoveTable := (.node moves1Part4003 moves1Part4006)
/-- Generated certificate helper. -/
noncomputable def moves1Part4008 : MoveTable := (.node moves1Part4000 moves1Part4007)
/-- Generated certificate helper. -/
noncomputable def moves1Part4009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4011 : MoveTable := (.node moves1Part4009 moves1Part4010)
/-- Generated certificate helper. -/
noncomputable def moves1Part4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4014 : MoveTable := (.node moves1Part4012 moves1Part4013)
/-- Generated certificate helper. -/
noncomputable def moves1Part4015 : MoveTable := (.node moves1Part4011 moves1Part4014)
/-- Generated certificate helper. -/
noncomputable def moves1Part4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4018 : MoveTable := (.node moves1Part4016 moves1Part4017)
/-- Generated certificate helper. -/
noncomputable def moves1Part4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4021 : MoveTable := (.node moves1Part4019 moves1Part4020)
/-- Generated certificate helper. -/
noncomputable def moves1Part4022 : MoveTable := (.node moves1Part4018 moves1Part4021)
/-- Generated certificate helper. -/
noncomputable def moves1Part4023 : MoveTable := (.node moves1Part4015 moves1Part4022)
/-- Generated certificate helper. -/
noncomputable def moves1Part4024 : MoveTable := (.node moves1Part4008 moves1Part4023)
/-- Generated certificate helper. -/
noncomputable def moves1Part4025 : MoveTable := (.node moves1Part3993 moves1Part4024)
/-- Generated certificate helper. -/
noncomputable def moves1Part4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4027 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4028 : MoveTable := (.node moves1Part4026 moves1Part4027)
/-- Generated certificate helper. -/
noncomputable def moves1Part4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4031 : MoveTable := (.node moves1Part4029 moves1Part4030)
/-- Generated certificate helper. -/
noncomputable def moves1Part4032 : MoveTable := (.node moves1Part4028 moves1Part4031)
/-- Generated certificate helper. -/
noncomputable def moves1Part4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4035 : MoveTable := (.node moves1Part4033 moves1Part4034)
/-- Generated certificate helper. -/
noncomputable def moves1Part4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4038 : MoveTable := (.node moves1Part4036 moves1Part4037)
/-- Generated certificate helper. -/
noncomputable def moves1Part4039 : MoveTable := (.node moves1Part4035 moves1Part4038)
/-- Generated certificate helper. -/
noncomputable def moves1Part4040 : MoveTable := (.node moves1Part4032 moves1Part4039)
/-- Generated certificate helper. -/
noncomputable def moves1Part4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4042 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4043 : MoveTable := (.node moves1Part4041 moves1Part4042)
/-- Generated certificate helper. -/
noncomputable def moves1Part4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4046 : MoveTable := (.node moves1Part4044 moves1Part4045)
/-- Generated certificate helper. -/
noncomputable def moves1Part4047 : MoveTable := (.node moves1Part4043 moves1Part4046)
/-- Generated certificate helper. -/
noncomputable def moves1Part4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4050 : MoveTable := (.node moves1Part4048 moves1Part4049)
/-- Generated certificate helper. -/
noncomputable def moves1Part4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4053 : MoveTable := (.node moves1Part4051 moves1Part4052)
/-- Generated certificate helper. -/
noncomputable def moves1Part4054 : MoveTable := (.node moves1Part4050 moves1Part4053)
/-- Generated certificate helper. -/
noncomputable def moves1Part4055 : MoveTable := (.node moves1Part4047 moves1Part4054)
/-- Generated certificate helper. -/
noncomputable def moves1Part4056 : MoveTable := (.node moves1Part4040 moves1Part4055)
/-- Generated certificate helper. -/
noncomputable def moves1Part4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4059 : MoveTable := (.node moves1Part4057 moves1Part4058)
/-- Generated certificate helper. -/
noncomputable def moves1Part4060 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4062 : MoveTable := (.node moves1Part4060 moves1Part4061)
/-- Generated certificate helper. -/
noncomputable def moves1Part4063 : MoveTable := (.node moves1Part4059 moves1Part4062)
/-- Generated certificate helper. -/
noncomputable def moves1Part4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4066 : MoveTable := (.node moves1Part4064 moves1Part4065)
/-- Generated certificate helper. -/
noncomputable def moves1Part4067 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4069 : MoveTable := (.node moves1Part4067 moves1Part4068)
/-- Generated certificate helper. -/
noncomputable def moves1Part4070 : MoveTable := (.node moves1Part4066 moves1Part4069)
/-- Generated certificate helper. -/
noncomputable def moves1Part4071 : MoveTable := (.node moves1Part4063 moves1Part4070)
/-- Generated certificate helper. -/
noncomputable def moves1Part4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4074 : MoveTable := (.node moves1Part4072 moves1Part4073)
/-- Generated certificate helper. -/
noncomputable def moves1Part4075 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4077 : MoveTable := (.node moves1Part4075 moves1Part4076)
/-- Generated certificate helper. -/
noncomputable def moves1Part4078 : MoveTable := (.node moves1Part4074 moves1Part4077)
/-- Generated certificate helper. -/
noncomputable def moves1Part4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4081 : MoveTable := (.node moves1Part4079 moves1Part4080)
/-- Generated certificate helper. -/
noncomputable def moves1Part4082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1Part4084 : MoveTable := (.node moves1Part4082 moves1Part4083)
/-- Generated certificate helper. -/
noncomputable def moves1Part4085 : MoveTable := (.node moves1Part4081 moves1Part4084)
/-- Generated certificate helper. -/
noncomputable def moves1Part4086 : MoveTable := (.node moves1Part4078 moves1Part4085)
/-- Generated certificate helper. -/
noncomputable def moves1Part4087 : MoveTable := (.node moves1Part4071 moves1Part4086)
/-- Generated certificate helper. -/
noncomputable def moves1Part4088 : MoveTable := (.node moves1Part4056 moves1Part4087)
/-- Generated certificate helper. -/
noncomputable def moves1Part4089 : MoveTable := (.node moves1Part4025 moves1Part4088)
/-- Generated certificate helper. -/
noncomputable def moves1Part4090 : MoveTable := (.node moves1Part3962 moves1Part4089)
/-- Generated certificate helper. -/
noncomputable def moves1Part4091 : MoveTable := (.node moves1Part3835 moves1Part4090)
/-- Generated certificate helper. -/
noncomputable def moves1Part4092 : MoveTable := (.node moves1Part3580 moves1Part4091)
/-- Generated certificate helper. -/
noncomputable def moves1Part4093 : MoveTable := (.node moves1Part3069 moves1Part4092)
/-- Generated certificate helper. -/
noncomputable def moves1Part4094 : MoveTable := (.node moves1Part2046 moves1Part4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves1Part4094
private theorem moves_x0 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 0 k l (moves.get 11 (0 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x1 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 1 k l (moves.get 11 (1 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x2 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 2 k l (moves.get 11 (2 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x3 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 3 k l (moves.get 11 (3 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x4 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 4 k l (moves.get 11 (4 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x5 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 5 k l (moves.get 11 (5 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x6 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 6 k l (moves.get 11 (6 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x7 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 7 k l (moves.get 11 (7 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x8 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 8 k l (moves.get 11 (8 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x9 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 9 k l (moves.get 11 (9 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x10 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 10 k l (moves.get 11 (10 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x11 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs19
  k).length).all (fun l => validMove 17 19 dirs17 dirs19 11 k l (moves.get 11 (11 * 128 + k * 32 +
  l)))) = true := by decide +kernel

theorem moves_ok : validMoveTable 17 19 dirs17 dirs19 moves = true := by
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

end Sun273568.Quad.Prune1
