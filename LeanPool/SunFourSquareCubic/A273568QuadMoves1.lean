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
noncomputable def moves1_part_0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1,
    -2)), 0, 0x270d, 0x1a8586237a550114c061dc4, 0x5b08231d129a54d73c31040a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0002 : MoveTable := (.node moves1_part_0000 moves1_part_0001)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x1118b920e66a93319600885ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2,
    -2), (2, 1, -2), (2, -2, 1)), 0, 0x1b1a, 0x1897416a8890338404315af,
    0x2a87349dc65b22808092141ed⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0005 : MoveTable := (.node moves1_part_0003 moves1_part_0004)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0006 : MoveTable := (.node moves1_part_0002 moves1_part_0005)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0009 : MoveTable := (.node moves1_part_0007 moves1_part_0008)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0012 : MoveTable := (.node moves1_part_0010 moves1_part_0011)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0013 : MoveTable := (.node moves1_part_0009 moves1_part_0012)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0014 : MoveTable := (.node moves1_part_0006 moves1_part_0013)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0016 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0017 : MoveTable := (.node moves1_part_0015 moves1_part_0016)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0018 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0020 : MoveTable := (.node moves1_part_0018 moves1_part_0019)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0021 : MoveTable := (.node moves1_part_0017 moves1_part_0020)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0024 : MoveTable := (.node moves1_part_0022 moves1_part_0023)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0027 : MoveTable := (.node moves1_part_0025 moves1_part_0026)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0028 : MoveTable := (.node moves1_part_0024 moves1_part_0027)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0029 : MoveTable := (.node moves1_part_0021 moves1_part_0028)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0030 : MoveTable := (.node moves1_part_0014 moves1_part_0029)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0033 : MoveTable := (.node moves1_part_0031 moves1_part_0032)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0034 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0036 : MoveTable := (.node moves1_part_0034 moves1_part_0035)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0037 : MoveTable := (.node moves1_part_0033 moves1_part_0036)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0040 : MoveTable := (.node moves1_part_0038 moves1_part_0039)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0043 : MoveTable := (.node moves1_part_0041 moves1_part_0042)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0044 : MoveTable := (.node moves1_part_0040 moves1_part_0043)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0045 : MoveTable := (.node moves1_part_0037 moves1_part_0044)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0048 : MoveTable := (.node moves1_part_0046 moves1_part_0047)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0051 : MoveTable := (.node moves1_part_0049 moves1_part_0050)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0052 : MoveTable := (.node moves1_part_0048 moves1_part_0051)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0053 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0055 : MoveTable := (.node moves1_part_0053 moves1_part_0054)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0058 : MoveTable := (.node moves1_part_0056 moves1_part_0057)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0059 : MoveTable := (.node moves1_part_0055 moves1_part_0058)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0060 : MoveTable := (.node moves1_part_0052 moves1_part_0059)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0061 : MoveTable := (.node moves1_part_0045 moves1_part_0060)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0062 : MoveTable := (.node moves1_part_0030 moves1_part_0061)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981, 0x40c24114ea6c8c08b9697cd90⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0064 : MoveTable := (.leaf (⟨4, 1,
    (3, 0, 0), ((-3, 0, -4), (0, 5, 0), (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b,
    0x1152022c66706274324f6cd50⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0065 : MoveTable := (.node moves1_part_0063 moves1_part_0064)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4,
    0, 3)), 0x39, 0, 0xc43b1e048caa83a285882d, 0x24a230d643c42e82a6d7c988⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0067 : MoveTable := (.leaf (⟨7, 2, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (4, 3, 0)), 0xd2, 0, 0xe5438865b4608452f0b142,
    0x2046851ca201a4d8326f4add1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0068 : MoveTable := (.node moves1_part_0066 moves1_part_0067)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0069 : MoveTable := (.node moves1_part_0065 moves1_part_0068)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0, 0), (0, -4,
    3), (0, 3, 4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x38c804292b639af9985191430⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0071 : MoveTable := (.leaf (⟨1,
    5, (0, 1, 0), ((-5, 0, 0), (0, -4, -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x52d09088a694e113b1a3239e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0072 : MoveTable := (.node moves1_part_0070 moves1_part_0071)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0075 : MoveTable := (.node moves1_part_0073 moves1_part_0074)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0076 : MoveTable := (.node moves1_part_0072 moves1_part_0075)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0077 : MoveTable := (.node moves1_part_0069 moves1_part_0076)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0080 : MoveTable := (.node moves1_part_0078 moves1_part_0079)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0082 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0083 : MoveTable := (.node moves1_part_0081 moves1_part_0082)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0084 : MoveTable := (.node moves1_part_0080 moves1_part_0083)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0085 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0087 : MoveTable := (.node moves1_part_0085 moves1_part_0086)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0090 : MoveTable := (.node moves1_part_0088 moves1_part_0089)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0091 : MoveTable := (.node moves1_part_0087 moves1_part_0090)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0092 : MoveTable := (.node moves1_part_0084 moves1_part_0091)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0093 : MoveTable := (.node moves1_part_0077 moves1_part_0092)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0096 : MoveTable := (.node moves1_part_0094 moves1_part_0095)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0098 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0099 : MoveTable := (.node moves1_part_0097 moves1_part_0098)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0100 : MoveTable := (.node moves1_part_0096 moves1_part_0099)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0101 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0103 : MoveTable := (.node moves1_part_0101 moves1_part_0102)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0106 : MoveTable := (.node moves1_part_0104 moves1_part_0105)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0107 : MoveTable := (.node moves1_part_0103 moves1_part_0106)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0108 : MoveTable := (.node moves1_part_0100 moves1_part_0107)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0111 : MoveTable := (.node moves1_part_0109 moves1_part_0110)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0113 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0114 : MoveTable := (.node moves1_part_0112 moves1_part_0113)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0115 : MoveTable := (.node moves1_part_0111 moves1_part_0114)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0116 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0118 : MoveTable := (.node moves1_part_0116 moves1_part_0117)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0121 : MoveTable := (.node moves1_part_0119 moves1_part_0120)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0122 : MoveTable := (.node moves1_part_0118 moves1_part_0121)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0123 : MoveTable := (.node moves1_part_0115 moves1_part_0122)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0124 : MoveTable := (.node moves1_part_0108 moves1_part_0123)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0125 : MoveTable := (.node moves1_part_0093 moves1_part_0124)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0126 : MoveTable := (.node moves1_part_0062 moves1_part_0125)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0127 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((15, 8,
    0), (0, 0, 17), (8, -15, 0)), 0x78, 0x3362, 0, 0x82e26025cc7cc8209c656c948⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0128 : MoveTable := (.leaf (⟨9, 2,
    (8, 0, 0), ((15, 0, 8), (0, 17, 0), (-8, 0, 15)), 0x39, 0x1888d, 0,
    0x4067253ced815831440b3248e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0129 : MoveTable := (.node moves1_part_0127 moves1_part_0128)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0130 : MoveTable := (.leaf (⟨9, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8,
    0, 15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0131 : MoveTable := (.leaf (⟨11, 1, (9, 0, 0), ((-15, 8,
    0), (0, 0, 17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x34570639201126f42a4d28ce1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0132 : MoveTable := (.node moves1_part_0130 moves1_part_0131)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0133 : MoveTable := (.node moves1_part_0129 moves1_part_0132)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0134 : MoveTable := (.leaf (⟨7, 4, (16, 0, 0), ((-1, -12, -12), (-12,
    9, -8), (-12, -8, 9)), 0x27, 0x1ab01, 0,
    0x611c60c473414eb4c152681e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0135 : MoveTable := (.leaf (⟨8, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (12,
    8, 9)), 0x72, 0x8ae2, 0, 0x8488608daf12d009aa293b8ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0136 : MoveTable := (.node moves1_part_0134 moves1_part_0135)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0137 : MoveTable := (.leaf (⟨8, 7, (1, 0, 0), ((1,
    -12, 12), (-12, -9, -8), (-12, 8, 9)), 0x8d, 0x851d, 0, 0x312507b46102162615c74c553⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0138 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0,
    0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0139 : MoveTable := (.node moves1_part_0137 moves1_part_0138)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0140 : MoveTable := (.node moves1_part_0136 moves1_part_0139)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0141 : MoveTable := (.node moves1_part_0133 moves1_part_0140)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0142 : MoveTable := (.leaf (⟨11, 12, (2, 0, 0), ((9, -12,
    -8), (8, 12, -9), (-12, -1, -12)), 0x63, 0x1a868, 0, 0x93c7144c49705a48016629d8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0143 : MoveTable := (.leaf (⟨4, 12, (2, 0, 0), ((9, -12, 8), (8, 12,
    9), (-12, -1, 12)), 0x9c, 0x13948, 0,
    0x4cc488bc720b88d040cb3954c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0144 : MoveTable := (.node moves1_part_0142 moves1_part_0143)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0145 : MoveTable := (.leaf (⟨0, 13, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12),
    (-12, -12, -1)), 0x1e, 0xb544, 0, 0x62503839a294405511f30ace6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0146 : MoveTable := (.leaf (⟨3, 10, (2, 0, 0),
    ((9, -8, 12), (-8, 9, 12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x2b5d32296f944471a60c41820⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0147 : MoveTable := (.node moves1_part_0145 moves1_part_0146)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0148 : MoveTable := (.node moves1_part_0144 moves1_part_0147)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0149 : MoveTable := (.leaf (⟨3, 10, (15, 0, 0), ((-9, -8, 12), (8, 9,
    12), (12, -12, 1)), 0x1e,
    0x2959, 0, 0x9b9a57ad4438a32004c864123⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0150 : MoveTable := (.leaf (⟨0, 10, (15, 0, 0), ((-9, -8, -12), (8, 9,
    -12), (12, -12, -1)), 0x4b, 0x108e9, 0, 0x22d4f2b9b311e510810683069⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0151 : MoveTable := (.node moves1_part_0149 moves1_part_0150)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0152 : MoveTable := (.leaf (⟨4, 12,
    (15, 0, 0), ((-9, -12, 8), (-8, 12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x40a6990df1691c1628a759a00⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0153 : MoveTable := (.leaf (⟨11, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12,
    -1, -12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0154 : MoveTable := (.node moves1_part_0152 moves1_part_0153)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0155 : MoveTable := (.node moves1_part_0151 moves1_part_0154)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0156 : MoveTable := (.node moves1_part_0148 moves1_part_0155)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0157 : MoveTable := (.node moves1_part_0141 moves1_part_0156)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0158 : MoveTable := (.leaf (⟨0, 16, (0, 8, 0), ((-17, 0, 0), (0, 15,
    8), (0, 8, -15)), 0x27, 0x254c1, 0,
    0x94e1101067118256290e6ad2f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0159 : MoveTable := (.leaf (⟨1, 16, (0, 2, 0), ((-17, 0, 0), (0, -8,
    -15), (0, 15,
    -8)), 0xe4, 0x2c053, 0, 0x19c0484653298225b9ea4b1a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0160 : MoveTable := (.node moves1_part_0158 moves1_part_0159)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0161 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0162 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0163 : MoveTable := (.node moves1_part_0161 moves1_part_0162)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0164 : MoveTable := (.node moves1_part_0160 moves1_part_0163)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0167 : MoveTable := (.node moves1_part_0165 moves1_part_0166)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0169 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0170 : MoveTable := (.node moves1_part_0168 moves1_part_0169)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0171 : MoveTable := (.node moves1_part_0167 moves1_part_0170)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0172 : MoveTable := (.node moves1_part_0164 moves1_part_0171)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0174 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0175 : MoveTable := (.node moves1_part_0173 moves1_part_0174)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0178 : MoveTable := (.node moves1_part_0176 moves1_part_0177)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0179 : MoveTable := (.node moves1_part_0175 moves1_part_0178)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0182 : MoveTable := (.node moves1_part_0180 moves1_part_0181)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0185 : MoveTable := (.node moves1_part_0183 moves1_part_0184)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0186 : MoveTable := (.node moves1_part_0182 moves1_part_0185)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0187 : MoveTable := (.node moves1_part_0179 moves1_part_0186)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0188 : MoveTable := (.node moves1_part_0172 moves1_part_0187)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0189 : MoveTable := (.node moves1_part_0157 moves1_part_0188)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0190 : MoveTable := (.leaf (⟨3, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4,
    0x23a42, 0xce884035a889809056bcec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0191 : MoveTable := (.leaf (⟨0, 6, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6),
    (6, 6, 17)), 0x4e, 0x4ad1, 0x125144036b1c70c0cf5110b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0192 : MoveTable := (.node moves1_part_0190 moves1_part_0191)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0193 : MoveTable := (.leaf (⟨4, 7, (18, 0, 0),
    ((-1, 6, 18), (-18, -6, 1), (-6, 17, -6)), 0x72, 0x5313, 0x1041b6060bc0c8b8474ad45, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0194 : MoveTable := (.leaf (⟨11, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0195 : MoveTable := (.node moves1_part_0193 moves1_part_0194)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0196 : MoveTable := (.node moves1_part_0192 moves1_part_0195)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0197 : MoveTable := (.leaf (⟨11, 7, (1, 0, 0), ((1, 6, -18), (18,
    -6, -1), (6, 17, 6)), 0x27, 0x28711, 0x880302f8186d11e2e2ad49, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0198 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0),
    ((1, 6, 18), (18, -6, 1), (6, 17, -6)), 0x8d, 0x56a1, 0x104601e1341a3389d12a969, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0199 : MoveTable := (.node moves1_part_0197 moves1_part_0198)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0200 : MoveTable := (.leaf (⟨0, 1, (18, 0, 0), ((-1, -18, 6), (18, 1,
    6), (-6, 6, 17)), 0x4e, 0x1c445,
    0x1c62256a00e214160263ced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0201 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((-1, -18, -6), (18, 1,
    -6), (-6,
    6, -17)), 0x1b, 0x2340d, 0xce4914b180312a05061ded, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0202 : MoveTable := (.node moves1_part_0200 moves1_part_0201)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0203 : MoveTable := (.node moves1_part_0199 moves1_part_0202)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0204 : MoveTable := (.node moves1_part_0196 moves1_part_0203)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0205 : MoveTable := (.leaf (⟨7,
    11, (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953,
    0xc5509011b40f3c22472d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0206 : MoveTable := (.leaf (⟨8, 8, (10, 0, 0), ((-17, 6, -6), (6, -1,
    -18), (6, 18,
    1)), 0x4e, 0x1a868, 0xc50b44f50103810f14b98b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0207 : MoveTable := (.node moves1_part_0205 moves1_part_0206)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0208 : MoveTable := (.leaf (⟨8, 8, (9, 0, 0), ((17, 6,
    -6), (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0xc51a00a789a189c905b1c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0209 : MoveTable := (.leaf (⟨7,
    11, (9, 0, 0), ((17, 6, 6), (6, 1, -18), (6, -18, 1)), 0x1b, 0x86ac, 0xc5781a30a04a246076256e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0210 : MoveTable := (.node moves1_part_0208 moves1_part_0209)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0211 : MoveTable := (.node moves1_part_0207 moves1_part_0210)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0212 : MoveTable := (.leaf (⟨5, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)),
    0xb4, 0x18a54, 0x22a115676c08860dc933c01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0213 : MoveTable := (.leaf (⟨6, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10, -15), (-10, 15, -6)), 0x93, 0x11163, 0x2087b88351a275a582680a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0214 : MoveTable := (.node moves1_part_0212 moves1_part_0213)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0215 : MoveTable := (.leaf (⟨6,
    17, (14, 0, 0), ((15, -6, 10), (6, -10, -15), (10, 15, -6)), 0xc6, 0x11728,
    0x2083c4ca191cf1312b0940d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0216 : MoveTable := (.leaf (⟨5, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15), (6,
    15, -10)), 0x1e, 0x1888d, 0x22a4120d3aca24b86c081e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0217 : MoveTable := (.node moves1_part_0215 moves1_part_0216)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0218 : MoveTable := (.node moves1_part_0214 moves1_part_0217)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0219 : MoveTable := (.node moves1_part_0211 moves1_part_0218)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0220 : MoveTable := (.node moves1_part_0204 moves1_part_0219)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0221 : MoveTable := (.leaf (⟨3, 19, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (-6, -15, -10)), 0x1e, 0x3a8c,
    0x1702a591518247a1a313807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0222 : MoveTable := (.leaf (⟨2, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6),
    (-6, -10, 15)), 0x36, 0x1832a, 0x1906ac463b8b15200f49023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0223 : MoveTable := (.node moves1_part_0221 moves1_part_0222)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0224 : MoveTable := (.leaf (⟨2, 16, (14, 0,
    0), ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0x190895c73096d7810a18489,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0225 : MoveTable := (.leaf (⟨3, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15), (6, -15, -10)), 0xb4, 0x3855,
    0x170204ca8b1251b50f381c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0226 : MoveTable := (.node moves1_part_0224 moves1_part_0225)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0227 : MoveTable := (.node moves1_part_0223 moves1_part_0226)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0230 : MoveTable := (.node moves1_part_0228 moves1_part_0229)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0233 : MoveTable := (.node moves1_part_0231 moves1_part_0232)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0234 : MoveTable := (.node moves1_part_0230 moves1_part_0233)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0235 : MoveTable := (.node moves1_part_0227 moves1_part_0234)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0237 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0238 : MoveTable := (.node moves1_part_0236 moves1_part_0237)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0239 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0240 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0241 : MoveTable := (.node moves1_part_0239 moves1_part_0240)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0242 : MoveTable := (.node moves1_part_0238 moves1_part_0241)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0245 : MoveTable := (.node moves1_part_0243 moves1_part_0244)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0248 : MoveTable := (.node moves1_part_0246 moves1_part_0247)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0249 : MoveTable := (.node moves1_part_0245 moves1_part_0248)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0250 : MoveTable := (.node moves1_part_0242 moves1_part_0249)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0251 : MoveTable := (.node moves1_part_0235 moves1_part_0250)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0252 : MoveTable := (.node moves1_part_0220 moves1_part_0251)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0253 : MoveTable := (.node moves1_part_0189 moves1_part_0252)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0254 : MoveTable := (.node moves1_part_0126 moves1_part_0253)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1),
    (2, -1, 2)), 0, 0x1306c, 0x1cb0b4107a62c38864520a6, 0x68540240495be489c5c7618a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0256 : MoveTable := (.leaf (⟨1,
    1, (2, 0, 0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x5b08231d129a54d73c31040a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0257 : MoveTable := (.node moves1_part_0255 moves1_part_0256)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2,
    1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b, 0x28de88ac017255020a679198d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0259 : MoveTable := (.leaf (⟨5, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0260 : MoveTable := (.node moves1_part_0258 moves1_part_0259)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0261 : MoveTable := (.node moves1_part_0257 moves1_part_0260)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0264 : MoveTable := (.node moves1_part_0262 moves1_part_0263)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0267 : MoveTable := (.node moves1_part_0265 moves1_part_0266)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0268 : MoveTable := (.node moves1_part_0264 moves1_part_0267)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0269 : MoveTable := (.node moves1_part_0261 moves1_part_0268)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0271 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0272 : MoveTable := (.node moves1_part_0270 moves1_part_0271)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0273 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0275 : MoveTable := (.node moves1_part_0273 moves1_part_0274)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0276 : MoveTable := (.node moves1_part_0272 moves1_part_0275)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0279 : MoveTable := (.node moves1_part_0277 moves1_part_0278)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0282 : MoveTable := (.node moves1_part_0280 moves1_part_0281)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0283 : MoveTable := (.node moves1_part_0279 moves1_part_0282)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0284 : MoveTable := (.node moves1_part_0276 moves1_part_0283)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0285 : MoveTable := (.node moves1_part_0269 moves1_part_0284)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0288 : MoveTable := (.node moves1_part_0286 moves1_part_0287)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0289 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0290 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0291 : MoveTable := (.node moves1_part_0289 moves1_part_0290)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0292 : MoveTable := (.node moves1_part_0288 moves1_part_0291)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0295 : MoveTable := (.node moves1_part_0293 moves1_part_0294)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0298 : MoveTable := (.node moves1_part_0296 moves1_part_0297)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0299 : MoveTable := (.node moves1_part_0295 moves1_part_0298)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0300 : MoveTable := (.node moves1_part_0292 moves1_part_0299)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0303 : MoveTable := (.node moves1_part_0301 moves1_part_0302)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0305 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0306 : MoveTable := (.node moves1_part_0304 moves1_part_0305)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0307 : MoveTable := (.node moves1_part_0303 moves1_part_0306)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0308 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0310 : MoveTable := (.node moves1_part_0308 moves1_part_0309)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0313 : MoveTable := (.node moves1_part_0311 moves1_part_0312)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0314 : MoveTable := (.node moves1_part_0310 moves1_part_0313)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0315 : MoveTable := (.node moves1_part_0307 moves1_part_0314)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0316 : MoveTable := (.node moves1_part_0300 moves1_part_0315)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0317 : MoveTable := (.node moves1_part_0285 moves1_part_0316)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0319 : MoveTable := (.leaf (⟨3, 0,
    (2, 0, 0), ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f,
    0x9963028e2616644b60e7c911⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0320 : MoveTable := (.node moves1_part_0318 moves1_part_0319)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0,
    5, 0)), 0x63, 0, 0x8532182684e982a2b78c0e, 0x1acc111d4024cac8a24f741a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0322 : MoveTable := (.leaf (⟨3, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x3880a58c262166c93a2d425f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0323 : MoveTable := (.node moves1_part_0321 moves1_part_0322)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0324 : MoveTable := (.node moves1_part_0320 moves1_part_0323)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0, 0), (0, -3,
    -4), (0, 4, -3)), 0x72, 0, 0x230118e3010a17b1686a5ca, 0x104c55a92894271690ef6006e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x52d09088a694e113b1a3239e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0327 : MoveTable := (.node moves1_part_0325 moves1_part_0326)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0330 : MoveTable := (.node moves1_part_0328 moves1_part_0329)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0331 : MoveTable := (.node moves1_part_0327 moves1_part_0330)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0332 : MoveTable := (.node moves1_part_0324 moves1_part_0331)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0335 : MoveTable := (.node moves1_part_0333 moves1_part_0334)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0337 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0338 : MoveTable := (.node moves1_part_0336 moves1_part_0337)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0339 : MoveTable := (.node moves1_part_0335 moves1_part_0338)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0340 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0342 : MoveTable := (.node moves1_part_0340 moves1_part_0341)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0345 : MoveTable := (.node moves1_part_0343 moves1_part_0344)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0346 : MoveTable := (.node moves1_part_0342 moves1_part_0345)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0347 : MoveTable := (.node moves1_part_0339 moves1_part_0346)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0348 : MoveTable := (.node moves1_part_0332 moves1_part_0347)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0351 : MoveTable := (.node moves1_part_0349 moves1_part_0350)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0353 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0354 : MoveTable := (.node moves1_part_0352 moves1_part_0353)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0355 : MoveTable := (.node moves1_part_0351 moves1_part_0354)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0356 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0358 : MoveTable := (.node moves1_part_0356 moves1_part_0357)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0361 : MoveTable := (.node moves1_part_0359 moves1_part_0360)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0362 : MoveTable := (.node moves1_part_0358 moves1_part_0361)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0363 : MoveTable := (.node moves1_part_0355 moves1_part_0362)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0366 : MoveTable := (.node moves1_part_0364 moves1_part_0365)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0368 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0369 : MoveTable := (.node moves1_part_0367 moves1_part_0368)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0370 : MoveTable := (.node moves1_part_0366 moves1_part_0369)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0371 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0373 : MoveTable := (.node moves1_part_0371 moves1_part_0372)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0376 : MoveTable := (.node moves1_part_0374 moves1_part_0375)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0377 : MoveTable := (.node moves1_part_0373 moves1_part_0376)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0378 : MoveTable := (.node moves1_part_0370 moves1_part_0377)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0379 : MoveTable := (.node moves1_part_0363 moves1_part_0378)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0380 : MoveTable := (.node moves1_part_0348 moves1_part_0379)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0381 : MoveTable := (.node moves1_part_0317 moves1_part_0380)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0382 : MoveTable := (.leaf (⟨4, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0383 : MoveTable := (.leaf (⟨4,
    3, (9, 0, 0), ((-15, 0, -8), (8, 0, -15), (0, 17, 0)), 0x63, 0xa8c5, 0,
    0x496504388f899a70cc6a12c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0384 : MoveTable := (.node moves1_part_0382 moves1_part_0383)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0385 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15),
    (0, 17, 0)), 0xc9, 0xaa1c, 0, 0x848a9791c83b4d16016250e61⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0386 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15,
    -8, 0), (-8, -15, 0), (0, 0, 17)), 0xe1, 0x11163, 0, 0x23d0e94125399b15a99300443⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0387 : MoveTable := (.node moves1_part_0385 moves1_part_0386)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0388 : MoveTable := (.node moves1_part_0384 moves1_part_0387)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0389 : MoveTable := (.leaf (⟨11, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x88663230ce41cab5352f80a40⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0390 : MoveTable := (.leaf (⟨1, 5, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (-12, 9,
    8)), 0x1b, 0x19aa0, 0, 0x94ce51018d325448ae081bc2e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0391 : MoveTable := (.node moves1_part_0389 moves1_part_0390)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0392 : MoveTable := (.leaf (⟨1, 6, (1, 0, 0), ((1,
    -12, 12), (-12, 8, 9), (12, 9, 8)), 0x1b, 0x270d, 0, 0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0393 : MoveTable := (.leaf (⟨11, 4, (16, 0, 0), ((-1, 12, 12), (-12,
    8, -9), (-12, -9, 8)), 0xe4, 0x1306c, 0,
    0x1cc3171984594e8048507a5aa⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0394 : MoveTable := (.node moves1_part_0392 moves1_part_0393)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0395 : MoveTable := (.node moves1_part_0391 moves1_part_0394)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0396 : MoveTable := (.node moves1_part_0388 moves1_part_0395)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0397 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -12,
    -8), (8, 12, -9), (12, 1, 12)), 0x36, 0x19aa0, 0, 0x7404d4b068902257854721a6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0398 : MoveTable := (.leaf (⟨2,
    15, (2, 0, 0), ((9, -12, 8), (12, 1, -12), (8, 12, 9)), 0xc6, 0x2959, 0,
    0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0399 : MoveTable := (.node moves1_part_0397 moves1_part_0398)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0400 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -8, -12), (8, -9,
    12),
    (12, 12, 1)), 0x1e, 0xb544, 0, 0x62503839a294405511f30ace6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0401 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0),
    ((-9, 8, -12), (-12, -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0, 0x4e0d3291163ce20a5d259065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0402 : MoveTable := (.node moves1_part_0400 moves1_part_0401)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0403 : MoveTable := (.node moves1_part_0399 moves1_part_0402)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0404 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2,
    0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0405 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -8, -12), (-8,
    -9, 12), (-12, 12, 1)), 0xb4, 0xb82a, 0, 0x1a12c135d02823231d619bc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0406 : MoveTable := (.node moves1_part_0404 moves1_part_0405)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0407 : MoveTable := (.leaf (⟨2,
    15, (15, 0, 0), ((-9, -12, 8), (-12, 1, -12), (-8, 12, 9)), 0x93, 0x22ec, 0,
    0x51a28981b061de272c2349644⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0408 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9),
    (-12, 1, 12)), 0x9c, 0x19115, 0, 0x68a0e40d892c4125ccc43a82f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0409 : MoveTable := (.node moves1_part_0407 moves1_part_0408)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0410 : MoveTable := (.node moves1_part_0406 moves1_part_0409)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0411 : MoveTable := (.node moves1_part_0403 moves1_part_0410)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0412 : MoveTable := (.node moves1_part_0396 moves1_part_0411)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0413 : MoveTable := (.leaf (⟨0, 17, (0, 2, 0), ((-17, 0, 0), (0, -8,
    15), (0, -15, -8)), 0xe4, 0x2c053, 0,
    0x635cf2982239060929709a131⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0414 : MoveTable := (.leaf (⟨0, 17, (0, 8, 0), ((-17, 0, 0), (0, 15,
    -8), (0, -8,
    -15)), 0xd8, 0x2521a, 0, 0x314416b1ee38c805ce4954608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0415 : MoveTable := (.node moves1_part_0413 moves1_part_0414)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0416 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0417 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0418 : MoveTable := (.node moves1_part_0416 moves1_part_0417)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0419 : MoveTable := (.node moves1_part_0415 moves1_part_0418)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0422 : MoveTable := (.node moves1_part_0420 moves1_part_0421)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0424 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0425 : MoveTable := (.node moves1_part_0423 moves1_part_0424)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0426 : MoveTable := (.node moves1_part_0422 moves1_part_0425)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0427 : MoveTable := (.node moves1_part_0419 moves1_part_0426)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0429 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0430 : MoveTable := (.node moves1_part_0428 moves1_part_0429)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0433 : MoveTable := (.node moves1_part_0431 moves1_part_0432)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0434 : MoveTable := (.node moves1_part_0430 moves1_part_0433)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0437 : MoveTable := (.node moves1_part_0435 moves1_part_0436)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0440 : MoveTable := (.node moves1_part_0438 moves1_part_0439)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0441 : MoveTable := (.node moves1_part_0437 moves1_part_0440)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0442 : MoveTable := (.node moves1_part_0434 moves1_part_0441)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0443 : MoveTable := (.node moves1_part_0427 moves1_part_0442)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0444 : MoveTable := (.node moves1_part_0412 moves1_part_0443)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0445 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0), ((-1, 18, 6), (6, 6,
    -17), (-18, 1, -6)), 0x27,
    0x298d0, 0xcc80c414bceb881a54288e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0446 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6),
    (-6, -6, -17)), 0x4e, 0x4ad1, 0x125144036b1c70c0cf5110b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0447 : MoveTable := (.node moves1_part_0445 moves1_part_0446)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0448 : MoveTable := (.leaf (⟨2, 3, (18, 0,
    0), ((-1, 6, 18), (6, -17, 6), (-18, -6, 1)), 0x1b, 0xd702, 0x186126071ac2f8b405521c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0449 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (6, -17, -6)), 0x8d, 0x2046b,
    0xa960cf1709a07c0c142d44, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0450 : MoveTable := (.node moves1_part_0448 moves1_part_0449)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0451 : MoveTable := (.node moves1_part_0447 moves1_part_0450)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0452 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, 6, -18), (18,
    -6, -1), (-6, -17, -6)), 0x72, 0x2074a, 0xa90344e89c6c09a0f22968, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0453 : MoveTable := (.leaf (⟨2, 3, (1, 0,
    0), ((1, 6, 18), (-6, -17, 6), (18, -6, 1)), 0xe4, 0xd423, 0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0454 : MoveTable := (.node moves1_part_0452 moves1_part_0453)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0455 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, -18, 6), (-18,
    -1, -6), (6, -6, -17)), 0xb1, 0x429d,
    0x1253b98d1822279a015a08a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0456 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18, 1,
    -6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0457 : MoveTable := (.node moves1_part_0455 moves1_part_0456)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0458 : MoveTable := (.node moves1_part_0454 moves1_part_0457)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0459 : MoveTable := (.node moves1_part_0451 moves1_part_0458)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0460 : MoveTable := (.leaf (⟨11, 11,
    (9, 0, 0), ((17, -6, -6), (6, 18, -1), (6, -1, 18)), 0xd8, 0x1b1a, 0xa640d4013c2d3c6045b989,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0461 : MoveTable := (.leaf (⟨1, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (-6, 1, 18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0462 : MoveTable := (.node moves1_part_0460 moves1_part_0461)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0463 : MoveTable := (.leaf (⟨1, 10, (10, 0, 0), ((-17, -6, 6), (-6,
    18, 1),
    (6, 1, 18)), 0xd8, 0x1035c, 0xe41302e58123894d043daa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0464 : MoveTable := (.leaf (⟨11, 11, (10, 0, 0), ((-17,
    -6, -6), (-6, 18, -1), (-6, -1, 18)), 0x27, 0x14e5, 0xa6685e202868242274b1cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0465 : MoveTable := (.node moves1_part_0463 moves1_part_0464)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0466 : MoveTable := (.node moves1_part_0462 moves1_part_0465)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0467 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4,
    0x22e011054c0cc789aa3ac23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0468 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, -6, 10), (10,
    -15, 6), (-6,
    -10, -15)), 0xc9, 0x3362, 0x20c5b4c271e25429e048483, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0469 : MoveTable := (.node moves1_part_0467 moves1_part_0468)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0470 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0),
    ((15, -6, 10), (-10, -15, 6), (6, -10, -15)), 0x63, 0x3529, 0x20c2c4ee119ab03d4819029, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0471 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -10, -6), (-6,
    -15, 10), (10, 6, 15)), 0x87, 0x1181d,
    0x22e61a092a0805344f18567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0472 : MoveTable := (.node moves1_part_0470 moves1_part_0471)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0473 : MoveTable := (.node moves1_part_0469 moves1_part_0472)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0474 : MoveTable := (.node moves1_part_0466 moves1_part_0473)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0475 : MoveTable := (.node moves1_part_0459 moves1_part_0474)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0476 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0),
    ((-15, 10, -6), (10, 6, -15), (-6, -15, -10)), 0xe1, 0x18a54, 0x190339716944743d400a464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0477 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -6, -10), (6,
    10, -15), (-10, 15, 6)), 0xc6, 0xa760,
    0x1d142406230b07b44a59c61, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0478 : MoveTable := (.node moves1_part_0476 moves1_part_0477)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0479 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -6, -10), (-6,
    10,
    -15), (10, 15, 6)), 0x93, 0xa12b, 0x1d18158430128509af08ceb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0480 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0),
    ((15, 10, -6), (-10, 6, -15), (6, -15, -10)), 0x4b, 0x1888d, 0x190388ad8adc6029e820d21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0481 : MoveTable := (.node moves1_part_0479 moves1_part_0480)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0482 : MoveTable := (.node moves1_part_0478 moves1_part_0481)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0485 : MoveTable := (.node moves1_part_0483 moves1_part_0484)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0486 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0488 : MoveTable := (.node moves1_part_0486 moves1_part_0487)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0489 : MoveTable := (.node moves1_part_0485 moves1_part_0488)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0490 : MoveTable := (.node moves1_part_0482 moves1_part_0489)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0492 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0493 : MoveTable := (.node moves1_part_0491 moves1_part_0492)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0495 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0496 : MoveTable := (.node moves1_part_0494 moves1_part_0495)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0497 : MoveTable := (.node moves1_part_0493 moves1_part_0496)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0500 : MoveTable := (.node moves1_part_0498 moves1_part_0499)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0503 : MoveTable := (.node moves1_part_0501 moves1_part_0502)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0504 : MoveTable := (.node moves1_part_0500 moves1_part_0503)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0505 : MoveTable := (.node moves1_part_0497 moves1_part_0504)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0506 : MoveTable := (.node moves1_part_0490 moves1_part_0505)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0507 : MoveTable := (.node moves1_part_0475 moves1_part_0506)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0508 : MoveTable := (.node moves1_part_0444 moves1_part_0507)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0509 : MoveTable := (.node moves1_part_0381 moves1_part_0508)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0510 : MoveTable := (.node moves1_part_0254 moves1_part_0509)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0,
    0x14e5, 0x1891a05152e0e200277b4a6, 0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0512 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x16e686004bd9111c8351506,
    0x4c0440054d7ad128ccee33065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0513 : MoveTable := (.node moves1_part_0511 moves1_part_0512)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2),
    (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af, 0x31dc99a86562d1100644809af⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0515 : MoveTable := (.leaf (⟨10,
    3, (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0516 : MoveTable := (.node moves1_part_0514 moves1_part_0515)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0517 : MoveTable := (.node moves1_part_0513 moves1_part_0516)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0520 : MoveTable := (.node moves1_part_0518 moves1_part_0519)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0523 : MoveTable := (.node moves1_part_0521 moves1_part_0522)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0524 : MoveTable := (.node moves1_part_0520 moves1_part_0523)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0525 : MoveTable := (.node moves1_part_0517 moves1_part_0524)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0527 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0528 : MoveTable := (.node moves1_part_0526 moves1_part_0527)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0529 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0531 : MoveTable := (.node moves1_part_0529 moves1_part_0530)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0532 : MoveTable := (.node moves1_part_0528 moves1_part_0531)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0535 : MoveTable := (.node moves1_part_0533 moves1_part_0534)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0538 : MoveTable := (.node moves1_part_0536 moves1_part_0537)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0539 : MoveTable := (.node moves1_part_0535 moves1_part_0538)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0540 : MoveTable := (.node moves1_part_0532 moves1_part_0539)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0541 : MoveTable := (.node moves1_part_0525 moves1_part_0540)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0544 : MoveTable := (.node moves1_part_0542 moves1_part_0543)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0545 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0547 : MoveTable := (.node moves1_part_0545 moves1_part_0546)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0548 : MoveTable := (.node moves1_part_0544 moves1_part_0547)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0551 : MoveTable := (.node moves1_part_0549 moves1_part_0550)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0554 : MoveTable := (.node moves1_part_0552 moves1_part_0553)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0555 : MoveTable := (.node moves1_part_0551 moves1_part_0554)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0556 : MoveTable := (.node moves1_part_0548 moves1_part_0555)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0559 : MoveTable := (.node moves1_part_0557 moves1_part_0558)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0562 : MoveTable := (.node moves1_part_0560 moves1_part_0561)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0563 : MoveTable := (.node moves1_part_0559 moves1_part_0562)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0566 : MoveTable := (.node moves1_part_0564 moves1_part_0565)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0569 : MoveTable := (.node moves1_part_0567 moves1_part_0568)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0570 : MoveTable := (.node moves1_part_0566 moves1_part_0569)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0571 : MoveTable := (.node moves1_part_0563 moves1_part_0570)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0572 : MoveTable := (.node moves1_part_0556 moves1_part_0571)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0573 : MoveTable := (.node moves1_part_0541 moves1_part_0572)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x48805190cb8b8e16c9488326f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0575 : MoveTable := (.leaf (⟨6, 2,
    (2, 0, 0), ((3, 0, 4), (0, -5, 0), (-4, 0, 3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x191012a847901a64cdd08b16f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0576 : MoveTable := (.node moves1_part_0574 moves1_part_0575)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4,
    0, -3)), 0x39, 0, 0xc43b1e048caa83a285882d, 0x24a230d643c42e82a6d7c988⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0578 : MoveTable := (.leaf (⟨11, 1, (2,
    0, 0), ((3, -4, 0), (0, 0, 5), (4, 3, 0)), 0x2d, 0, 0x867a4e562803845c812da1,
    0x1988b480453862e9be0c521b2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0579 : MoveTable := (.node moves1_part_0577 moves1_part_0578)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0580 : MoveTable := (.node moves1_part_0576 moves1_part_0579)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0, 0), (0, -3,
    -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c, 0x21c034a16a6b1ee90833818b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b,
    0x4ad0a200e37b9ac2c6060ce42⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0583 : MoveTable := (.node moves1_part_0581 moves1_part_0582)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0586 : MoveTable := (.node moves1_part_0584 moves1_part_0585)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0587 : MoveTable := (.node moves1_part_0583 moves1_part_0586)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0588 : MoveTable := (.node moves1_part_0580 moves1_part_0587)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0591 : MoveTable := (.node moves1_part_0589 moves1_part_0590)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0593 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0594 : MoveTable := (.node moves1_part_0592 moves1_part_0593)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0595 : MoveTable := (.node moves1_part_0591 moves1_part_0594)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0596 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0598 : MoveTable := (.node moves1_part_0596 moves1_part_0597)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0601 : MoveTable := (.node moves1_part_0599 moves1_part_0600)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0602 : MoveTable := (.node moves1_part_0598 moves1_part_0601)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0603 : MoveTable := (.node moves1_part_0595 moves1_part_0602)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0604 : MoveTable := (.node moves1_part_0588 moves1_part_0603)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0607 : MoveTable := (.node moves1_part_0605 moves1_part_0606)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0609 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0610 : MoveTable := (.node moves1_part_0608 moves1_part_0609)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0611 : MoveTable := (.node moves1_part_0607 moves1_part_0610)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0612 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0614 : MoveTable := (.node moves1_part_0612 moves1_part_0613)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0617 : MoveTable := (.node moves1_part_0615 moves1_part_0616)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0618 : MoveTable := (.node moves1_part_0614 moves1_part_0617)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0619 : MoveTable := (.node moves1_part_0611 moves1_part_0618)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0622 : MoveTable := (.node moves1_part_0620 moves1_part_0621)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0624 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0625 : MoveTable := (.node moves1_part_0623 moves1_part_0624)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0626 : MoveTable := (.node moves1_part_0622 moves1_part_0625)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0627 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0629 : MoveTable := (.node moves1_part_0627 moves1_part_0628)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0632 : MoveTable := (.node moves1_part_0630 moves1_part_0631)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0633 : MoveTable := (.node moves1_part_0629 moves1_part_0632)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0634 : MoveTable := (.node moves1_part_0626 moves1_part_0633)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0635 : MoveTable := (.node moves1_part_0619 moves1_part_0634)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0636 : MoveTable := (.node moves1_part_0604 moves1_part_0635)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0637 : MoveTable := (.node moves1_part_0573 moves1_part_0636)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0638 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15,
    -8, 0), (0, 0, 17), (8, -15, 0)), 0x87, 0x18561, 0, 0x9a2413a9af64065300827452b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0639 : MoveTable := (.leaf (⟨2,
    1, (8, 0, 0), ((15, 0, 8), (0, -17, 0), (8, 0, -15)), 0xc6, 0x3855, 0,
    0x59a114b00e989e42c8e80a86d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0640 : MoveTable := (.node moves1_part_0638 moves1_part_0639)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0641 : MoveTable := (.leaf (⟨8, 2, (8, 0, 0), ((15, 0, -8), (0, -17,
    0),
    (-8, 0, -15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0642 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0),
    ((-15, 8, 0), (0, 0, 17), (8, 15, 0)), 0x78, 0x3362, 0, 0x3b54f9c901195904add1208c0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0643 : MoveTable := (.node moves1_part_0641 moves1_part_0642)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0644 : MoveTable := (.node moves1_part_0640 moves1_part_0643)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0645 : MoveTable := (.leaf (⟨7, 6, (16, 0, 0), ((-1, -12, -12), (12,
    8, -9), (-12, 9, -8)), 0xb1,
    0x10b0b, 0, 0x71de5140115046944973611a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0646 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x8c00229dee0a9239226b230cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0647 : MoveTable := (.node moves1_part_0645 moves1_part_0646)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0648 : MoveTable := (.leaf (⟨7, 6, (16,
    0, 0), ((-1, 12, -12), (12, -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0649 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (-12,
    -9, 8)), 0x4e, 0x10665, 0, 0x2bcee8820248c2a3348c9ae48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0650 : MoveTable := (.node moves1_part_0648 moves1_part_0649)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0651 : MoveTable := (.node moves1_part_0647 moves1_part_0650)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0652 : MoveTable := (.node moves1_part_0644 moves1_part_0651)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0653 : MoveTable := (.leaf (⟨7,
    8, (2, 0, 0), ((9, -12, -8), (-12, -1, -12), (-8, -12, 9)), 0xc6, 0xb82a, 0,
    0x838f34c82b615e088d42311a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0654 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, 12, -8), (8, 12,
    9), (-12,
    -1, 12)), 0x63, 0x8953, 0, 0x540ab930913346e3cc280092f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0655 : MoveTable := (.node moves1_part_0653 moves1_part_0654)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0656 : MoveTable := (.leaf (⟨2, 12, (2, 0, 0),
    ((9, -8, -12), (8, -9, 12), (-12, -12, -1)), 0x4b, 0x13305, 0, 0x9a1227ca23734245960c028c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0657 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0,
    0x2b5d32296f944471a60c41820⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0658 : MoveTable := (.node moves1_part_0656 moves1_part_0657)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0659 : MoveTable := (.node moves1_part_0655 moves1_part_0658)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0660 : MoveTable := (.leaf (⟨2, 10, (2, 0, 0), ((9, 8, -12), (-8,
    -9, -12), (-12, 12, -1)), 0x1e, 0x2959, 0, 0x9b9a57ad4438a32004c864123⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0661 : MoveTable := (.leaf (⟨4, 10, (2,
    0, 0), ((9, 8, 12), (-8, -9, 12), (-12, 12, 1)), 0x4b, 0x108e9, 0,
    0x22d4f2b9b311e510810683069⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0662 : MoveTable := (.node moves1_part_0660 moves1_part_0661)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0663 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12),
    (-8, 12, 9)), 0x6c, 0x1942c, 0, 0x4864b81dd3781856a0c450a23⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0664 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0),
    ((-9, -12, -8), (8, -12, 9), (-12, 1, 12)), 0x36, 0x1754, 0,
    0x911915160b1b8cd4bc020a0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0665 : MoveTable := (.node moves1_part_0663 moves1_part_0664)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0666 : MoveTable := (.node moves1_part_0662 moves1_part_0665)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0667 : MoveTable := (.node moves1_part_0659 moves1_part_0666)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0668 : MoveTable := (.node moves1_part_0652 moves1_part_0667)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0669 : MoveTable := (.leaf (⟨3, 16, (0, 2, 0),
    ((17, 0, 0), (0, -8, 15), (0, 15, 8)), 0x4e, 0x25650, 0, 0x84a33180e4088a66a12c7a96e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0670 : MoveTable := (.leaf (⟨3, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    15), (0, -15, 8)), 0xe4, 0x2c053, 0,
    0x19c0484653298225b9ea4b1a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0671 : MoveTable := (.node moves1_part_0669 moves1_part_0670)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0672 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0673 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0674 : MoveTable := (.node moves1_part_0672 moves1_part_0673)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0675 : MoveTable := (.node moves1_part_0671 moves1_part_0674)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0678 : MoveTable := (.node moves1_part_0676 moves1_part_0677)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0680 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0681 : MoveTable := (.node moves1_part_0679 moves1_part_0680)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0682 : MoveTable := (.node moves1_part_0678 moves1_part_0681)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0683 : MoveTable := (.node moves1_part_0675 moves1_part_0682)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0684 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0686 : MoveTable := (.node moves1_part_0684 moves1_part_0685)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0689 : MoveTable := (.node moves1_part_0687 moves1_part_0688)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0690 : MoveTable := (.node moves1_part_0686 moves1_part_0689)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0693 : MoveTable := (.node moves1_part_0691 moves1_part_0692)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0696 : MoveTable := (.node moves1_part_0694 moves1_part_0695)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0697 : MoveTable := (.node moves1_part_0693 moves1_part_0696)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0698 : MoveTable := (.node moves1_part_0690 moves1_part_0697)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0699 : MoveTable := (.node moves1_part_0683 moves1_part_0698)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0700 : MoveTable := (.node moves1_part_0668 moves1_part_0699)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0701 : MoveTable := (.leaf (⟨4, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4, 0x23a42,
    0xce884035a889809056bcec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0702 : MoveTable := (.leaf (⟨2, 7, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (6, 6,
    17)), 0x1b, 0x58ca, 0x1040c003635e6144ee5952a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0703 : MoveTable := (.node moves1_part_0701 moves1_part_0702)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0704 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -6,
    -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0x1650ba04030488a8666bd27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0705 : MoveTable := (.leaf (⟨1,
    0, (18, 0, 0), ((-1, 6, -18), (18, 6, 1), (6, -17, -6)), 0x27, 0x2b460,
    0xef500b0409634c48173586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0706 : MoveTable := (.node moves1_part_0704 moves1_part_0705)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0707 : MoveTable := (.node moves1_part_0703 moves1_part_0706)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0708 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, 6, -18), (6, 17,
    6), (-18, 6, 1)), 0x4e, 0x2a318, 0xab1200c8102e19a2a3bd2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0709 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0),
    ((-1, -6, -18), (18, -6, 1), (6, 17, -6)), 0x72, 0x1d062, 0x1e758d022c140205313358e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0710 : MoveTable := (.node moves1_part_0708 moves1_part_0709)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0711 : MoveTable := (.leaf (⟨4, 1, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (6, -6, -17)), 0x4e, 0x1c445,
    0x1c62256a00e214160263ced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0712 : MoveTable := (.leaf (⟨2, 1, (1, 0, 0), ((1, 18, 6), (-18, -1,
    6), (6, -6,
    17)), 0x1b, 0x2340d, 0xce4914b180312a05061ded, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0713 : MoveTable := (.node moves1_part_0711 moves1_part_0712)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0714 : MoveTable := (.node moves1_part_0710 moves1_part_0713)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0715 : MoveTable := (.node moves1_part_0707 moves1_part_0714)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0716 : MoveTable := (.leaf (⟨9, 9, (9,
    0, 0), ((17, -6, -6), (-6, -18, 1), (6, -1, 18)), 0x72, 0x19942, 0xe4701831242b2c2266a14f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0717 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6, -1, -18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0718 : MoveTable := (.node moves1_part_0716 moves1_part_0717)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0719 : MoveTable := (.leaf (⟨9, 9, (9, 0, 0), ((17, 6, -6), (-6, 18,
    1),
    (6, 1, 18)), 0x27, 0xb544, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0720 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, 6,
    6), (-6, 18, -1), (6, 1, -18)), 0x8d, 0x1942c, 0xe4585221b00e346057a90d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0721 : MoveTable := (.node moves1_part_0719 moves1_part_0720)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0722 : MoveTable := (.node moves1_part_0718 moves1_part_0721)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0723 : MoveTable := (.leaf (⟨0, 18, (14, 0, 0), ((15, 10, 6), (-6, 15,
    -10), (-10, 6, 15)), 0x87, 0xa8c5,
    0x20f01524444ed7058b32843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0724 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, 6, -10), (-10,
    15, -6), (6,
    10, 15)), 0xc9, 0x3362, 0x20c5b4c271e25429e048483, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0725 : MoveTable := (.node moves1_part_0723 moves1_part_0724)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0726 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0),
    ((-15, 6, -10), (-10, -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0x20b344890954c1a1af01c4e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0727 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15), (-6, -15, 10)), 0xe1, 0x3855,
    0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0728 : MoveTable := (.node moves1_part_0726 moves1_part_0727)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0729 : MoveTable := (.node moves1_part_0725 moves1_part_0728)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0730 : MoveTable := (.node moves1_part_0722 moves1_part_0729)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0731 : MoveTable := (.node moves1_part_0715 moves1_part_0730)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0732 : MoveTable := (.leaf (⟨0, 17, (5, 0, 0),
    ((-15, 10, -6), (-6, -15, -10), (-10, -6, 15)), 0x87, 0xaa1c, 0x110229f171c665b12203425, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0733 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0), ((-15, -6, -10), (-10,
    15, 6), (6, 10, -15)), 0xc9, 0x3529,
    0x17053025224d16bc6871c40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0734 : MoveTable := (.node moves1_part_0732 moves1_part_0733)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0735 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0x190895c73096d7810a18489, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0736 : MoveTable := (.leaf (⟨2, 15, (14,
    0, 0), ((15, 10, -6), (-10, 6, -15), (-6, 15, 10)), 0x1e, 0x18a54, 0x1b13048c829e702dc928d02,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0737 : MoveTable := (.node moves1_part_0735 moves1_part_0736)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0738 : MoveTable := (.node moves1_part_0734 moves1_part_0737)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0741 : MoveTable := (.node moves1_part_0739 moves1_part_0740)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0744 : MoveTable := (.node moves1_part_0742 moves1_part_0743)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0745 : MoveTable := (.node moves1_part_0741 moves1_part_0744)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0746 : MoveTable := (.node moves1_part_0738 moves1_part_0745)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0747 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0748 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0749 : MoveTable := (.node moves1_part_0747 moves1_part_0748)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0751 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0752 : MoveTable := (.node moves1_part_0750 moves1_part_0751)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0753 : MoveTable := (.node moves1_part_0749 moves1_part_0752)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0756 : MoveTable := (.node moves1_part_0754 moves1_part_0755)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0759 : MoveTable := (.node moves1_part_0757 moves1_part_0758)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0760 : MoveTable := (.node moves1_part_0756 moves1_part_0759)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0761 : MoveTable := (.node moves1_part_0753 moves1_part_0760)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0762 : MoveTable := (.node moves1_part_0746 moves1_part_0761)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0763 : MoveTable := (.node moves1_part_0731 moves1_part_0762)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0764 : MoveTable := (.node moves1_part_0700 moves1_part_0763)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0765 : MoveTable := (.node moves1_part_0637 moves1_part_0764)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0x16e03c316b20938c44428c5, 0x811220b40a5c9e87326588ce6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((-1, 2,
    -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187,
    0x448c72096c6a5538446f2b801⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0768 : MoveTable := (.node moves1_part_0766 moves1_part_0767)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2,
    1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b, 0x28de88ac017255020a679198d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0770 : MoveTable := (.leaf (⟨7, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0771 : MoveTable := (.node moves1_part_0769 moves1_part_0770)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0772 : MoveTable := (.node moves1_part_0768 moves1_part_0771)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0775 : MoveTable := (.node moves1_part_0773 moves1_part_0774)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0778 : MoveTable := (.node moves1_part_0776 moves1_part_0777)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0779 : MoveTable := (.node moves1_part_0775 moves1_part_0778)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0780 : MoveTable := (.node moves1_part_0772 moves1_part_0779)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0782 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0783 : MoveTable := (.node moves1_part_0781 moves1_part_0782)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0784 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0786 : MoveTable := (.node moves1_part_0784 moves1_part_0785)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0787 : MoveTable := (.node moves1_part_0783 moves1_part_0786)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0790 : MoveTable := (.node moves1_part_0788 moves1_part_0789)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0793 : MoveTable := (.node moves1_part_0791 moves1_part_0792)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0794 : MoveTable := (.node moves1_part_0790 moves1_part_0793)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0795 : MoveTable := (.node moves1_part_0787 moves1_part_0794)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0796 : MoveTable := (.node moves1_part_0780 moves1_part_0795)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0799 : MoveTable := (.node moves1_part_0797 moves1_part_0798)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0800 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0802 : MoveTable := (.node moves1_part_0800 moves1_part_0801)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0803 : MoveTable := (.node moves1_part_0799 moves1_part_0802)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0806 : MoveTable := (.node moves1_part_0804 moves1_part_0805)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0809 : MoveTable := (.node moves1_part_0807 moves1_part_0808)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0810 : MoveTable := (.node moves1_part_0806 moves1_part_0809)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0811 : MoveTable := (.node moves1_part_0803 moves1_part_0810)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0814 : MoveTable := (.node moves1_part_0812 moves1_part_0813)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0816 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0817 : MoveTable := (.node moves1_part_0815 moves1_part_0816)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0818 : MoveTable := (.node moves1_part_0814 moves1_part_0817)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0819 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0821 : MoveTable := (.node moves1_part_0819 moves1_part_0820)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0824 : MoveTable := (.node moves1_part_0822 moves1_part_0823)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0825 : MoveTable := (.node moves1_part_0821 moves1_part_0824)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0826 : MoveTable := (.node moves1_part_0818 moves1_part_0825)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0827 : MoveTable := (.node moves1_part_0811 moves1_part_0826)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0828 : MoveTable := (.node moves1_part_0796 moves1_part_0827)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x48805190cb8b8e16c9488326f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0830 : MoveTable := (.leaf (⟨10, 2,
    (3, 0, 0), ((-3, 0, -4), (0, 5, 0), (4, 0, -3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x191012a847901a64cdd08b16f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0831 : MoveTable := (.node moves1_part_0829 moves1_part_0830)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0,
    5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f, 0x128e0199612b0936a5d093e28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0833 : MoveTable := (.leaf (⟨3, 3, (3,
    0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0834 : MoveTable := (.node moves1_part_0832 moves1_part_0833)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0835 : MoveTable := (.node moves1_part_0831 moves1_part_0834)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0, 0x230118e3010a17b1686a5ca, 0x104c55a92894271690ef6006e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0837 : MoveTable := (.leaf (⟨3, 5,
    (0, 3, 0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd,
    0x5a548118259c6501b9803bda4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0838 : MoveTable := (.node moves1_part_0836 moves1_part_0837)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0841 : MoveTable := (.node moves1_part_0839 moves1_part_0840)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0842 : MoveTable := (.node moves1_part_0838 moves1_part_0841)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0843 : MoveTable := (.node moves1_part_0835 moves1_part_0842)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0846 : MoveTable := (.node moves1_part_0844 moves1_part_0845)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0848 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0849 : MoveTable := (.node moves1_part_0847 moves1_part_0848)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0850 : MoveTable := (.node moves1_part_0846 moves1_part_0849)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0851 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0853 : MoveTable := (.node moves1_part_0851 moves1_part_0852)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0856 : MoveTable := (.node moves1_part_0854 moves1_part_0855)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0857 : MoveTable := (.node moves1_part_0853 moves1_part_0856)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0858 : MoveTable := (.node moves1_part_0850 moves1_part_0857)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0859 : MoveTable := (.node moves1_part_0843 moves1_part_0858)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0862 : MoveTable := (.node moves1_part_0860 moves1_part_0861)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0864 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0865 : MoveTable := (.node moves1_part_0863 moves1_part_0864)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0866 : MoveTable := (.node moves1_part_0862 moves1_part_0865)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0867 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0869 : MoveTable := (.node moves1_part_0867 moves1_part_0868)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0872 : MoveTable := (.node moves1_part_0870 moves1_part_0871)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0873 : MoveTable := (.node moves1_part_0869 moves1_part_0872)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0874 : MoveTable := (.node moves1_part_0866 moves1_part_0873)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0877 : MoveTable := (.node moves1_part_0875 moves1_part_0876)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0879 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0880 : MoveTable := (.node moves1_part_0878 moves1_part_0879)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0881 : MoveTable := (.node moves1_part_0877 moves1_part_0880)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0882 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0884 : MoveTable := (.node moves1_part_0882 moves1_part_0883)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0887 : MoveTable := (.node moves1_part_0885 moves1_part_0886)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0888 : MoveTable := (.node moves1_part_0884 moves1_part_0887)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0889 : MoveTable := (.node moves1_part_0881 moves1_part_0888)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0890 : MoveTable := (.node moves1_part_0874 moves1_part_0889)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0891 : MoveTable := (.node moves1_part_0859 moves1_part_0890)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0892 : MoveTable := (.node moves1_part_0828 moves1_part_0891)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0893 : MoveTable := (.leaf (⟨8, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0894 : MoveTable := (.leaf (⟨10, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8, 0, 15)), 0xc6, 0x3855, 0,
    0x59a114b00e989e42c8e80a86d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0895 : MoveTable := (.node moves1_part_0893 moves1_part_0894)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0896 : MoveTable := (.leaf (⟨3, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8,
    0, 15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0897 : MoveTable := (.leaf (⟨4, 0, (9, 0, 0), ((-15, 8,
    0), (-8, -15, 0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x1b16d8cd42005d2425f0398a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0898 : MoveTable := (.node moves1_part_0896 moves1_part_0897)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0899 : MoveTable := (.node moves1_part_0895 moves1_part_0898)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0900 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x78da1348905880854d3171d85⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0901 : MoveTable := (.leaf (⟨4, 6, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (-12,
    -8, -9)), 0x27, 0x108e9, 0, 0x7b8a700a301a92162da834893⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0902 : MoveTable := (.node moves1_part_0900 moves1_part_0901)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0903 : MoveTable := (.leaf (⟨11, 5, (16, 0, 0),
    ((-1, 12, -12), (-12, 8, 9), (12, 9, 8)), 0xe4, 0x19115, 0, 0x29e726b00222926705e344171⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0904 : MoveTable := (.leaf (⟨3, 7, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9), (-12, -9, 8)), 0x1b, 0x86ac, 0,
    0x240d2685e34080b3c4b3629c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0905 : MoveTable := (.node moves1_part_0903 moves1_part_0904)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0906 : MoveTable := (.node moves1_part_0902 moves1_part_0905)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0907 : MoveTable := (.node moves1_part_0899 moves1_part_0906)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0908 : MoveTable := (.leaf (⟨11, 13, (2, 0, 0), ((9, -12,
    -8), (8, 12, -9), (12, 1, 12)), 0x36, 0x19aa0, 0, 0x7404d4b068902257854721a6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0909 : MoveTable := (.leaf (⟨3,
    9, (2, 0, 0), ((9, -12, 8), (-12, -1, 12), (8, 12, 9)), 0x6c, 0x1ab01, 0,
    0x53808648cf24c301346b29d31⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0910 : MoveTable := (.node moves1_part_0908 moves1_part_0909)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0911 : MoveTable := (.leaf (⟨0, 12, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12),
    (12, 12, 1)), 0x4b, 0x13305, 0, 0x9a1227ca23734245960c028c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0912 : MoveTable := (.leaf (⟨10, 9, (2, 0, 0), ((9,
    -8, 12), (-12, -12, 1), (8, -9, -12)), 0x2d, 0x1306c, 0, 0x33d920214e84c243ae2d488a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0913 : MoveTable := (.node moves1_part_0911 moves1_part_0912)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0914 : MoveTable := (.node moves1_part_0910 moves1_part_0913)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0915 : MoveTable := (.leaf (⟨5, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87,
    0x8953, 0, 0x8bd816a56719a13208aa74900⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0916 : MoveTable := (.leaf (⟨6, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12, -12, -1)), 0x1e, 0x8ae2, 0, 0x2a97024a2c199cd005277cc48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0917 : MoveTable := (.node moves1_part_0915 moves1_part_0916)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0918 : MoveTable := (.leaf (⟨5, 10,
    (2, 0, 0), ((9, 12, -8), (-8, 12, 9), (-12, 1, -12)), 0x9c, 0x10665, 0,
    0x511eb6966e90a278206148186⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0919 : MoveTable := (.leaf (⟨4, 9, (15, 0, 0), ((-9, -12, -8), (12,
    -1, -12), (-8,
    12, -9)), 0xc6, 0x13305, 0, 0x61a4f501c80c0934c4a71ac4d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0920 : MoveTable := (.node moves1_part_0918 moves1_part_0919)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0921 : MoveTable := (.node moves1_part_0917 moves1_part_0920)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0922 : MoveTable := (.node moves1_part_0914 moves1_part_0921)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0923 : MoveTable := (.node moves1_part_0907 moves1_part_0922)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0924 : MoveTable := (.leaf (⟨2, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4, 0x2c053, 0,
    0x635cf2982239060929709a131⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0925 : MoveTable := (.leaf (⟨3, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15,
    8)), 0x4e, 0x25650, 0, 0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0926 : MoveTable := (.node moves1_part_0924 moves1_part_0925)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0927 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0928 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0929 : MoveTable := (.node moves1_part_0927 moves1_part_0928)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0930 : MoveTable := (.node moves1_part_0926 moves1_part_0929)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0933 : MoveTable := (.node moves1_part_0931 moves1_part_0932)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0936 : MoveTable := (.node moves1_part_0934 moves1_part_0935)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0937 : MoveTable := (.node moves1_part_0933 moves1_part_0936)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0938 : MoveTable := (.node moves1_part_0930 moves1_part_0937)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0940 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0941 : MoveTable := (.node moves1_part_0939 moves1_part_0940)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0944 : MoveTable := (.node moves1_part_0942 moves1_part_0943)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0945 : MoveTable := (.node moves1_part_0941 moves1_part_0944)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0948 : MoveTable := (.node moves1_part_0946 moves1_part_0947)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0951 : MoveTable := (.node moves1_part_0949 moves1_part_0950)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0952 : MoveTable := (.node moves1_part_0948 moves1_part_0951)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0953 : MoveTable := (.node moves1_part_0945 moves1_part_0952)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0954 : MoveTable := (.node moves1_part_0938 moves1_part_0953)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0955 : MoveTable := (.node moves1_part_0923 moves1_part_0954)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0956 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (18, -1, 6)), 0x8d,
    0x21a13, 0x8a880417a4ad80d67730c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0957 : MoveTable := (.leaf (⟨0, 7, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6),
    (-6, -6, -17)), 0x1b, 0x58ca, 0x1040c003635e6144ee5952a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0958 : MoveTable := (.node moves1_part_0956 moves1_part_0957)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0959 : MoveTable := (.leaf (⟨5, 1, (1, 0,
    0), ((1, -6, -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0x1c602e240a46a820457b587, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0960 : MoveTable := (.leaf (⟨4, 5, (18, 0, 0), ((-1, 6, -18), (-6, 17,
    6), (-18, -6, -1)), 0xe4, 0x210ea,
    0x8a788b1681215c0e3621c6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0961 : MoveTable := (.node moves1_part_0959 moves1_part_0960)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0962 : MoveTable := (.node moves1_part_0958 moves1_part_0961)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0963 : MoveTable := (.leaf (⟨11, 6, (1, 0, 0), ((1, 6, -18), (18,
    -6, -1), (-6, -17, -6)), 0x72, 0x2074a, 0xa90344e89c6c09a0f22968, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0964 : MoveTable := (.leaf (⟨3, 5, (1, 0,
    0), ((1, 6, 18), (6, 17, -6), (18, -6, 1)), 0x4e, 0xc4e8, 0x144485a02c5e238d70321cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0965 : MoveTable := (.node moves1_part_0963 moves1_part_0964)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0966 : MoveTable := (.leaf (⟨6, 0, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (-6, 6, 17)), 0x1b, 0x1d284,
    0x1e72a14b00e02492216b8cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0967 : MoveTable := (.leaf (⟨5, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (18,
    1, -6)), 0x8d, 0x2205d, 0xed519c8104712301079569, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0968 : MoveTable := (.node moves1_part_0966 moves1_part_0967)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0969 : MoveTable := (.node moves1_part_0965 moves1_part_0968)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0970 : MoveTable := (.node moves1_part_0962 moves1_part_0969)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0971 : MoveTable := (.leaf (⟨3, 8,
    (10, 0, 0), ((-17, 6, 6), (6, 18, -1), (6, -1, 18)), 0x27, 0x1ab01, 0xc5781a30a04a246076256e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0972 : MoveTable := (.leaf (⟨11, 10, (9, 0, 0), ((17, -6, 6), (6, 18,
    1), (-6, 1, 18)), 0x27, 0x108e9,
    0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0973 : MoveTable := (.node moves1_part_0971 moves1_part_0972)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0974 : MoveTable := (.leaf (⟨4, 9, (9, 0, 0), ((17, 6, -6), (-6, -1,
    -18),
    (6, -18, -1)), 0xe4, 0x19115, 0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0975 : MoveTable := (.leaf (⟨7, 8, (10, 0, 0), ((-17,
    -6, -6), (6, 1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0xa640d4013c2d3c6045b989, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0976 : MoveTable := (.node moves1_part_0974 moves1_part_0975)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0977 : MoveTable := (.node moves1_part_0973 moves1_part_0976)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0978 : MoveTable := (.leaf (⟨10, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2,
    0x11ac4, 0x22e011054c0cc789aa3ac23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0979 : MoveTable := (.leaf (⟨7, 17, (5, 0, 0), ((-15, -6, 10), (-6,
    -10,
    -15), (-10, 15, -6)), 0x93, 0x11163, 0x2087b88351a275a582680a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0980 : MoveTable := (.node moves1_part_0978 moves1_part_0979)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0981 : MoveTable := (.leaf (⟨9, 14,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163,
    0x22e2c08c01909129ed09c6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0982 : MoveTable := (.leaf (⟨10, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6,
    15, -10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0983 : MoveTable := (.node moves1_part_0981 moves1_part_0982)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0984 : MoveTable := (.node moves1_part_0980 moves1_part_0983)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0985 : MoveTable := (.node moves1_part_0977 moves1_part_0984)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0986 : MoveTable := (.node moves1_part_0970 moves1_part_0985)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0987 : MoveTable := (.leaf (⟨3, 16, (14, 0, 0), ((15, -10, 6), (-10,
    -6, 15), (6, 15, 10)), 0xe1, 0x18a54,
    0x190339716944743d400a464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0988 : MoveTable := (.leaf (⟨8, 15, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6), (6,
    10, -15)), 0x63, 0x18561, 0x1b16282733c905a40e41443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0989 : MoveTable := (.node moves1_part_0987 moves1_part_0988)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0990 : MoveTable := (.leaf (⟨11, 13, (14, 0, 0),
    ((15, -6, -10), (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0x1318196728dcf685481008c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0991 : MoveTable := (.leaf (⟨0, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6, -15), (6, -15, -10)), 0xb4, 0x3855,
    0x170204ca8b1251b50f381c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0992 : MoveTable := (.node moves1_part_0990 moves1_part_0991)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0993 : MoveTable := (.node moves1_part_0989 moves1_part_0992)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0996 : MoveTable := (.node moves1_part_0994 moves1_part_0995)
/-- Generated certificate helper. -/
noncomputable def moves1_part_0997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_0999 : MoveTable := (.node moves1_part_0997 moves1_part_0998)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1000 : MoveTable := (.node moves1_part_0996 moves1_part_0999)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1001 : MoveTable := (.node moves1_part_0993 moves1_part_1000)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1003 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1004 : MoveTable := (.node moves1_part_1002 moves1_part_1003)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1005 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1006 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1007 : MoveTable := (.node moves1_part_1005 moves1_part_1006)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1008 : MoveTable := (.node moves1_part_1004 moves1_part_1007)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1011 : MoveTable := (.node moves1_part_1009 moves1_part_1010)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1014 : MoveTable := (.node moves1_part_1012 moves1_part_1013)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1015 : MoveTable := (.node moves1_part_1011 moves1_part_1014)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1016 : MoveTable := (.node moves1_part_1008 moves1_part_1015)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1017 : MoveTable := (.node moves1_part_1001 moves1_part_1016)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1018 : MoveTable := (.node moves1_part_0986 moves1_part_1017)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1019 : MoveTable := (.node moves1_part_0955 moves1_part_1018)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1020 : MoveTable := (.node moves1_part_0892 moves1_part_1019)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1021 : MoveTable := (.node moves1_part_0765 moves1_part_1020)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1022 : MoveTable := (.node moves1_part_0510 moves1_part_1021)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1023 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, -2,
    -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x795030442b53a0994d84688c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2,
    -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x448c72096c6a5538446f2b801⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1025 : MoveTable := (.node moves1_part_1023 moves1_part_1024)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x1118b920e66a93319600885ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0), ((1, 2,
    2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0x22c4c41a4754da9004ae1be11⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1028 : MoveTable := (.node moves1_part_1026 moves1_part_1027)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1029 : MoveTable := (.node moves1_part_1025 moves1_part_1028)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1032 : MoveTable := (.node moves1_part_1030 moves1_part_1031)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1035 : MoveTable := (.node moves1_part_1033 moves1_part_1034)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1036 : MoveTable := (.node moves1_part_1032 moves1_part_1035)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1037 : MoveTable := (.node moves1_part_1029 moves1_part_1036)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1039 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1040 : MoveTable := (.node moves1_part_1038 moves1_part_1039)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1041 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1043 : MoveTable := (.node moves1_part_1041 moves1_part_1042)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1044 : MoveTable := (.node moves1_part_1040 moves1_part_1043)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1047 : MoveTable := (.node moves1_part_1045 moves1_part_1046)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1050 : MoveTable := (.node moves1_part_1048 moves1_part_1049)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1051 : MoveTable := (.node moves1_part_1047 moves1_part_1050)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1052 : MoveTable := (.node moves1_part_1044 moves1_part_1051)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1053 : MoveTable := (.node moves1_part_1037 moves1_part_1052)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1056 : MoveTable := (.node moves1_part_1054 moves1_part_1055)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1057 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1059 : MoveTable := (.node moves1_part_1057 moves1_part_1058)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1060 : MoveTable := (.node moves1_part_1056 moves1_part_1059)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1063 : MoveTable := (.node moves1_part_1061 moves1_part_1062)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1066 : MoveTable := (.node moves1_part_1064 moves1_part_1065)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1067 : MoveTable := (.node moves1_part_1063 moves1_part_1066)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1068 : MoveTable := (.node moves1_part_1060 moves1_part_1067)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1071 : MoveTable := (.node moves1_part_1069 moves1_part_1070)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1074 : MoveTable := (.node moves1_part_1072 moves1_part_1073)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1075 : MoveTable := (.node moves1_part_1071 moves1_part_1074)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1078 : MoveTable := (.node moves1_part_1076 moves1_part_1077)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1081 : MoveTable := (.node moves1_part_1079 moves1_part_1080)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1082 : MoveTable := (.node moves1_part_1078 moves1_part_1081)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1083 : MoveTable := (.node moves1_part_1075 moves1_part_1082)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1084 : MoveTable := (.node moves1_part_1068 moves1_part_1083)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1085 : MoveTable := (.node moves1_part_1053 moves1_part_1084)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1087 : MoveTable := (.leaf (⟨0, 2,
    (2, 0, 0), ((3, 0, 4), (0, 5, 0), (-4, 0, 3)), 0x93, 0, 0xa76980e1a1647c5305082c,
    0x289471a08169a405be2c74133⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1088 : MoveTable := (.node moves1_part_1086 moves1_part_1087)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4,
    0, 3)), 0xc6, 0, 0xa722d03700cd8262f6044a, 0x3a84509103048cd9a60e645eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1090 : MoveTable := (.leaf (⟨8, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x3880a58c262166c93a2d425f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1091 : MoveTable := (.node moves1_part_1089 moves1_part_1090)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1092 : MoveTable := (.node moves1_part_1088 moves1_part_1091)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0, 0), (0, 4,
    -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x38c804292b639af9985191430⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x52d09088a694e113b1a3239e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1095 : MoveTable := (.node moves1_part_1093 moves1_part_1094)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1098 : MoveTable := (.node moves1_part_1096 moves1_part_1097)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1099 : MoveTable := (.node moves1_part_1095 moves1_part_1098)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1100 : MoveTable := (.node moves1_part_1092 moves1_part_1099)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1103 : MoveTable := (.node moves1_part_1101 moves1_part_1102)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1105 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1106 : MoveTable := (.node moves1_part_1104 moves1_part_1105)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1107 : MoveTable := (.node moves1_part_1103 moves1_part_1106)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1108 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1110 : MoveTable := (.node moves1_part_1108 moves1_part_1109)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1113 : MoveTable := (.node moves1_part_1111 moves1_part_1112)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1114 : MoveTable := (.node moves1_part_1110 moves1_part_1113)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1115 : MoveTable := (.node moves1_part_1107 moves1_part_1114)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1116 : MoveTable := (.node moves1_part_1100 moves1_part_1115)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1119 : MoveTable := (.node moves1_part_1117 moves1_part_1118)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1121 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1122 : MoveTable := (.node moves1_part_1120 moves1_part_1121)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1123 : MoveTable := (.node moves1_part_1119 moves1_part_1122)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1124 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1126 : MoveTable := (.node moves1_part_1124 moves1_part_1125)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1129 : MoveTable := (.node moves1_part_1127 moves1_part_1128)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1130 : MoveTable := (.node moves1_part_1126 moves1_part_1129)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1131 : MoveTable := (.node moves1_part_1123 moves1_part_1130)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1134 : MoveTable := (.node moves1_part_1132 moves1_part_1133)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1137 : MoveTable := (.node moves1_part_1135 moves1_part_1136)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1138 : MoveTable := (.node moves1_part_1134 moves1_part_1137)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1139 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1141 : MoveTable := (.node moves1_part_1139 moves1_part_1140)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1144 : MoveTable := (.node moves1_part_1142 moves1_part_1143)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1145 : MoveTable := (.node moves1_part_1141 moves1_part_1144)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1146 : MoveTable := (.node moves1_part_1138 moves1_part_1145)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1147 : MoveTable := (.node moves1_part_1131 moves1_part_1146)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1148 : MoveTable := (.node moves1_part_1116 moves1_part_1147)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1149 : MoveTable := (.node moves1_part_1085 moves1_part_1148)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1150 : MoveTable := (.leaf (⟨3, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1151 : MoveTable := (.leaf (⟨6,
    0, (8, 0, 0), ((15, 0, 8), (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0,
    0x50a335b46c905c0340892a0ef⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1152 : MoveTable := (.node moves1_part_1150 moves1_part_1151)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1153 : MoveTable := (.leaf (⟨9, 1, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0),
    (-8, 0, -15)), 0x39, 0x1888d, 0, 0x7300989a0b14c8f91507505a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1154 : MoveTable := (.leaf (⟨1, 2, (8, 0, 0),
    ((15, -8, 0), (0, 0, 17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0xc9137b54728e0c5a62e11006⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1155 : MoveTable := (.node moves1_part_1153 moves1_part_1154)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1156 : MoveTable := (.node moves1_part_1152 moves1_part_1155)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1157 : MoveTable := (.leaf (⟨7, 5, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (-12, 9, -8)), 0x4e,
    0xbb10, 0, 0x681822ccf24988a5c51078dc1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1158 : MoveTable := (.leaf (⟨4, 5, (16, 0, 0), ((-1, -12, 12), (-12,
    9,
    8), (12, 8, 9)), 0xd8, 0xb82a, 0, 0x6344039653225467a1cb0c470⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1159 : MoveTable := (.node moves1_part_1157 moves1_part_1158)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1160 : MoveTable := (.leaf (⟨3, 5, (16,
    0, 0), ((-1, 12, -12), (-12, -9, -8), (12, -8, -9)), 0x27, 0xb544, 0,
    0x9ac9c8a73292480e215b90f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1161 : MoveTable := (.leaf (⟨10, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8,
    9)), 0xd8, 0x1a225, 0, 0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1162 : MoveTable := (.node moves1_part_1160 moves1_part_1161)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1163 : MoveTable := (.node moves1_part_1159 moves1_part_1162)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1164 : MoveTable := (.node moves1_part_1156 moves1_part_1163)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1165 : MoveTable := (.leaf (⟨7, 14,
    (2, 0, 0), ((9, -12, -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1166 : MoveTable := (.leaf (⟨3, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12), (-8,
    -12, -9)), 0xc6, 0x2959, 0, 0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1167 : MoveTable := (.node moves1_part_1165 moves1_part_1166)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1168 : MoveTable := (.leaf (⟨2, 13, (2, 0, 0),
    ((9, -8, -12), (8, -9, 12), (12, 12, 1)), 0x1e, 0xb544, 0, 0x62503839a294405511f30ace6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1169 : MoveTable := (.leaf (⟨10, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0,
    0x4e0d3291163ce20a5d259065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1170 : MoveTable := (.node moves1_part_1168 moves1_part_1169)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1171 : MoveTable := (.node moves1_part_1167 moves1_part_1170)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1172 : MoveTable := (.leaf (⟨0, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87, 0x8953, 0, 0x8bd816a56719a13208aa74900⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1173 : MoveTable := (.leaf (⟨10, 11, (2, 0,
    0), ((9, 8, 12), (-8, -9, 12), (12, -12, -1)), 0x1e, 0x8ae2, 0,
    0x2a97024a2c199cd005277cc48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1174 : MoveTable := (.node moves1_part_1172 moves1_part_1173)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1175 : MoveTable := (.leaf (⟨9, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1,
    -12), (8, -12, -9)), 0xc6, 0x14e5, 0, 0x59da96062f99a0392802411c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1176 : MoveTable := (.leaf (⟨7, 13, (2, 0,
    0), ((9, 12, 8), (8, -12, 9), (12, -1, -12)), 0x9c, 0x19115, 0,
    0x68a0e40d892c4125ccc43a82f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1177 : MoveTable := (.node moves1_part_1175 moves1_part_1176)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1178 : MoveTable := (.node moves1_part_1174 moves1_part_1177)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1179 : MoveTable := (.node moves1_part_1171 moves1_part_1178)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1180 : MoveTable := (.node moves1_part_1164 moves1_part_1179)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1181 : MoveTable := (.leaf (⟨5, 17, (0, 2, 0),
    ((17, 0, 0), (0, -8, 15), (0, -15, -8)), 0x1b, 0x2c688, 0, 0x7b9ac104c500c878a51382d52⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1182 : MoveTable := (.leaf (⟨4, 17, (0, 9, 0), ((17, 0, 0), (0, -15,
    8), (0, 8, 15)), 0xd8, 0x2521a, 0,
    0x314416b1ee38c805ce4954608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1183 : MoveTable := (.node moves1_part_1181 moves1_part_1182)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1185 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1186 : MoveTable := (.node moves1_part_1184 moves1_part_1185)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1187 : MoveTable := (.node moves1_part_1183 moves1_part_1186)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1188 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1190 : MoveTable := (.node moves1_part_1188 moves1_part_1189)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1193 : MoveTable := (.node moves1_part_1191 moves1_part_1192)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1194 : MoveTable := (.node moves1_part_1190 moves1_part_1193)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1195 : MoveTable := (.node moves1_part_1187 moves1_part_1194)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1196 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1198 : MoveTable := (.node moves1_part_1196 moves1_part_1197)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1201 : MoveTable := (.node moves1_part_1199 moves1_part_1200)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1202 : MoveTable := (.node moves1_part_1198 moves1_part_1201)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1205 : MoveTable := (.node moves1_part_1203 moves1_part_1204)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1208 : MoveTable := (.node moves1_part_1206 moves1_part_1207)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1209 : MoveTable := (.node moves1_part_1205 moves1_part_1208)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1210 : MoveTable := (.node moves1_part_1202 moves1_part_1209)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1211 : MoveTable := (.node moves1_part_1195 moves1_part_1210)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1212 : MoveTable := (.node moves1_part_1180 moves1_part_1211)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1213 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((-1, 18, 6), (6, 6,
    -17), (-18, 1, -6)), 0x27, 0x298d0,
    0xcc80c414bceb881a54288e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1214 : MoveTable := (.leaf (⟨2, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (-6, -6,
    -17)), 0x4e, 0x4ad1, 0x125144036b1c70c0cf5110b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1215 : MoveTable := (.node moves1_part_1213 moves1_part_1214)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1216 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((-1,
    6, 18), (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0x1a70a2261a84e830045a5e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1217 : MoveTable := (.leaf (⟨7,
    6, (1, 0, 0), ((1, -6, 18), (18, 6, 1), (-6, 17, 6)), 0x8d, 0x2046b, 0xa960cf1709a07c0c142d44,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1218 : MoveTable := (.node moves1_part_1216 moves1_part_1217)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1219 : MoveTable := (.node moves1_part_1215 moves1_part_1218)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1220 : MoveTable := (.leaf (⟨7, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)),
    0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1221 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((-1, -6, -18), (6,
    17, -6), (-18, 6, -1)), 0xe4, 0xd423, 0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1222 : MoveTable := (.node moves1_part_1220 moves1_part_1221)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1223 : MoveTable := (.leaf (⟨10, 0,
    (1, 0, 0), ((1, 18, -6), (-18, -1, -6), (-6, 6, 17)), 0x1b, 0x1d284,
    0x1e72a14b00e02492216b8cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1224 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (18,
    1, -6)), 0x8d, 0x2205d, 0xed519c8104712301079569, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1225 : MoveTable := (.node moves1_part_1223 moves1_part_1224)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1226 : MoveTable := (.node moves1_part_1222 moves1_part_1225)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1227 : MoveTable := (.node moves1_part_1219 moves1_part_1226)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1228 : MoveTable := (.leaf (⟨10,
    11, (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953,
    0xc5509011b40f3c22472d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1229 : MoveTable := (.leaf (⟨3, 10, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (-6,
    -18, -1)), 0xe4, 0x2a63, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1230 : MoveTable := (.node moves1_part_1228 moves1_part_1229)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1231 : MoveTable := (.leaf (⟨4, 10, (9, 0, 0),
    ((17, 6, -6), (6, 1, 18), (-6, 18, 1)), 0x1b, 0x270d, 0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1232 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (6, 1, -18)), 0x72, 0x22ec,
    0x87609c102c692c606435ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1233 : MoveTable := (.node moves1_part_1231 moves1_part_1232)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1234 : MoveTable := (.node moves1_part_1230 moves1_part_1233)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1235 : MoveTable := (.leaf (⟨7, 12, (5, 0, 0), ((-15, -10, -6),
    (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0x22a115676c08860dc933c01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1236 : MoveTable := (.leaf (⟨10, 17,
    (14, 0, 0), ((15, 6, -10), (6, 10, 15), (10, -15, 6)), 0x93, 0x11163,
    0x2087b88351a275a582680a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1237 : MoveTable := (.node moves1_part_1235 moves1_part_1236)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1238 : MoveTable := (.leaf (⟨6, 19, (5, 0, 0), ((-15, 6, -10), (-10,
    -15,
    6), (6, -10, -15)), 0x9c, 0x1832a, 0x20b344890954c1a1af01c4e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1239 : MoveTable := (.leaf (⟨11, 15, (14, 0,
    0), ((15, -10, -6), (-10, -6, -15), (-6, -15, 10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1240 : MoveTable := (.node moves1_part_1238 moves1_part_1239)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1241 : MoveTable := (.node moves1_part_1237 moves1_part_1240)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1242 : MoveTable := (.node moves1_part_1234 moves1_part_1241)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1243 : MoveTable := (.node moves1_part_1227 moves1_part_1242)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1244 : MoveTable := (.leaf (⟨1, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15),
    (-6, -15, -10)), 0xe1, 0x18a54, 0x190339716944743d400a464, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1245 : MoveTable := (.leaf (⟨9, 15, (14, 0, 0),
    ((15, 6, 10), (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0x1b16282733c905a40e41443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1246 : MoveTable := (.node moves1_part_1244 moves1_part_1245)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1247 : MoveTable := (.leaf (⟨5, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b,
    0x1d18158430128509af08ceb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1248 : MoveTable := (.leaf (⟨4, 19, (14, 0, 0), ((15, 10, -6), (10,
    -6, 15), (-6,
    15, 10)), 0xb4, 0x3855, 0x170204ca8b1251b50f381c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1249 : MoveTable := (.node moves1_part_1247 moves1_part_1248)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1250 : MoveTable := (.node moves1_part_1246 moves1_part_1249)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1251 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1252 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1253 : MoveTable := (.node moves1_part_1251 moves1_part_1252)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1255 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1256 : MoveTable := (.node moves1_part_1254 moves1_part_1255)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1257 : MoveTable := (.node moves1_part_1253 moves1_part_1256)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1258 : MoveTable := (.node moves1_part_1250 moves1_part_1257)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1259 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1261 : MoveTable := (.node moves1_part_1259 moves1_part_1260)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1263 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1264 : MoveTable := (.node moves1_part_1262 moves1_part_1263)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1265 : MoveTable := (.node moves1_part_1261 moves1_part_1264)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1266 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1268 : MoveTable := (.node moves1_part_1266 moves1_part_1267)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1269 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1271 : MoveTable := (.node moves1_part_1269 moves1_part_1270)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1272 : MoveTable := (.node moves1_part_1268 moves1_part_1271)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1273 : MoveTable := (.node moves1_part_1265 moves1_part_1272)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1274 : MoveTable := (.node moves1_part_1258 moves1_part_1273)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1275 : MoveTable := (.node moves1_part_1243 moves1_part_1274)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1276 : MoveTable := (.node moves1_part_1212 moves1_part_1275)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1277 : MoveTable := (.node moves1_part_1149 moves1_part_1276)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1,
    -2, -2), (2, 2, -1), (2, -1, 2)), 0, 0x1306c, 0x1cb0b4107a62c38864520a6,
    0x68540240495be489c5c7618a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1279 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2,
    -1)), 0, 0x1035c, 0x10d48e0152df1014c271187, 0x448c72096c6a5538446f2b801⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1280 : MoveTable := (.node moves1_part_1278 moves1_part_1279)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x1a88292f1c42b018a2238ec, 0x1118b920e66a93319600885ee⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2,
    -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1283 : MoveTable := (.node moves1_part_1281 moves1_part_1282)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1284 : MoveTable := (.node moves1_part_1280 moves1_part_1283)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1287 : MoveTable := (.node moves1_part_1285 moves1_part_1286)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1290 : MoveTable := (.node moves1_part_1288 moves1_part_1289)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1291 : MoveTable := (.node moves1_part_1287 moves1_part_1290)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1292 : MoveTable := (.node moves1_part_1284 moves1_part_1291)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1294 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1295 : MoveTable := (.node moves1_part_1293 moves1_part_1294)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1296 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1298 : MoveTable := (.node moves1_part_1296 moves1_part_1297)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1299 : MoveTable := (.node moves1_part_1295 moves1_part_1298)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1302 : MoveTable := (.node moves1_part_1300 moves1_part_1301)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1305 : MoveTable := (.node moves1_part_1303 moves1_part_1304)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1306 : MoveTable := (.node moves1_part_1302 moves1_part_1305)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1307 : MoveTable := (.node moves1_part_1299 moves1_part_1306)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1308 : MoveTable := (.node moves1_part_1292 moves1_part_1307)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1311 : MoveTable := (.node moves1_part_1309 moves1_part_1310)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1312 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1314 : MoveTable := (.node moves1_part_1312 moves1_part_1313)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1315 : MoveTable := (.node moves1_part_1311 moves1_part_1314)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1318 : MoveTable := (.node moves1_part_1316 moves1_part_1317)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1321 : MoveTable := (.node moves1_part_1319 moves1_part_1320)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1322 : MoveTable := (.node moves1_part_1318 moves1_part_1321)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1323 : MoveTable := (.node moves1_part_1315 moves1_part_1322)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1326 : MoveTable := (.node moves1_part_1324 moves1_part_1325)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1329 : MoveTable := (.node moves1_part_1327 moves1_part_1328)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1330 : MoveTable := (.node moves1_part_1326 moves1_part_1329)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1331 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1333 : MoveTable := (.node moves1_part_1331 moves1_part_1332)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1336 : MoveTable := (.node moves1_part_1334 moves1_part_1335)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1337 : MoveTable := (.node moves1_part_1333 moves1_part_1336)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1338 : MoveTable := (.node moves1_part_1330 moves1_part_1337)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1339 : MoveTable := (.node moves1_part_1323 moves1_part_1338)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1340 : MoveTable := (.node moves1_part_1308 moves1_part_1339)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4, -3, 0),
    (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3, 0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1342 : MoveTable := (.leaf (⟨7, 0,
    (2, 0, 0), ((3, 0, 4), (4, 0, -3), (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f,
    0x9963028e2616644b60e7c911⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1343 : MoveTable := (.node moves1_part_1341 moves1_part_1342)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0,
    5, 0)), 0x63, 0, 0x8532182684e982a2b78c0e, 0x1acc111d4024cac8a24f741a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1345 : MoveTable := (.leaf (⟨10, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x3880a58c262166c93a2d425f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1346 : MoveTable := (.node moves1_part_1344 moves1_part_1345)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1347 : MoveTable := (.node moves1_part_1343 moves1_part_1346)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0, 0), (0, 4,
    -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f, 0x38c804292b639af9985191430⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec,
    0x5216919c04635cf14a6134225⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1350 : MoveTable := (.node moves1_part_1348 moves1_part_1349)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1353 : MoveTable := (.node moves1_part_1351 moves1_part_1352)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1354 : MoveTable := (.node moves1_part_1350 moves1_part_1353)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1355 : MoveTable := (.node moves1_part_1347 moves1_part_1354)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1358 : MoveTable := (.node moves1_part_1356 moves1_part_1357)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1360 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1361 : MoveTable := (.node moves1_part_1359 moves1_part_1360)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1362 : MoveTable := (.node moves1_part_1358 moves1_part_1361)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1363 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1365 : MoveTable := (.node moves1_part_1363 moves1_part_1364)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1368 : MoveTable := (.node moves1_part_1366 moves1_part_1367)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1369 : MoveTable := (.node moves1_part_1365 moves1_part_1368)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1370 : MoveTable := (.node moves1_part_1362 moves1_part_1369)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1371 : MoveTable := (.node moves1_part_1355 moves1_part_1370)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1374 : MoveTable := (.node moves1_part_1372 moves1_part_1373)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1376 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1377 : MoveTable := (.node moves1_part_1375 moves1_part_1376)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1378 : MoveTable := (.node moves1_part_1374 moves1_part_1377)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1379 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1381 : MoveTable := (.node moves1_part_1379 moves1_part_1380)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1384 : MoveTable := (.node moves1_part_1382 moves1_part_1383)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1385 : MoveTable := (.node moves1_part_1381 moves1_part_1384)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1386 : MoveTable := (.node moves1_part_1378 moves1_part_1385)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1389 : MoveTable := (.node moves1_part_1387 moves1_part_1388)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1391 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1392 : MoveTable := (.node moves1_part_1390 moves1_part_1391)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1393 : MoveTable := (.node moves1_part_1389 moves1_part_1392)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1394 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1396 : MoveTable := (.node moves1_part_1394 moves1_part_1395)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1399 : MoveTable := (.node moves1_part_1397 moves1_part_1398)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1400 : MoveTable := (.node moves1_part_1396 moves1_part_1399)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1401 : MoveTable := (.node moves1_part_1393 moves1_part_1400)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1402 : MoveTable := (.node moves1_part_1386 moves1_part_1401)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1403 : MoveTable := (.node moves1_part_1371 moves1_part_1402)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1404 : MoveTable := (.node moves1_part_1340 moves1_part_1403)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1405 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1406 : MoveTable := (.leaf (⟨7,
    3, (9, 0, 0), ((-15, 0, -8), (8, 0, -15), (0, 17, 0)), 0x63, 0xa8c5, 0,
    0x496504388f899a70cc6a12c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1407 : MoveTable := (.node moves1_part_1405 moves1_part_1406)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1408 : MoveTable := (.leaf (⟨5, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15),
    (0, 17, 0)), 0xc9, 0xaa1c, 0, 0x848a9791c83b4d16016250e61⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1409 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((15,
    -8, 0), (0, 0, 17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0xc9137b54728e0c5a62e11006⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1410 : MoveTable := (.node moves1_part_1408 moves1_part_1409)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1411 : MoveTable := (.node moves1_part_1407 moves1_part_1410)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1412 : MoveTable := (.leaf (⟨5, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x88663230ce41cab5352f80a40⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1413 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (-12, -8,
    -9)), 0x72, 0x8ae2, 0, 0x8488608daf12d009aa293b8ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1414 : MoveTable := (.node moves1_part_1412 moves1_part_1413)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1415 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1,
    -12, 12), (-12, 8, 9), (-12, -9, -8)), 0x4e, 0x1754, 0, 0x185ed940c41216089e655312e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1416 : MoveTable := (.leaf (⟨11, 7, (16, 0, 0), ((-1, 12, 12), (12,
    -8, 9), (12, 9, -8)), 0x1b, 0x86ac, 0,
    0x240d2685e34080b3c4b3629c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1417 : MoveTable := (.node moves1_part_1415 moves1_part_1416)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1418 : MoveTable := (.node moves1_part_1414 moves1_part_1417)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1419 : MoveTable := (.node moves1_part_1411 moves1_part_1418)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1420 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -12,
    -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0, 0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1421 : MoveTable := (.leaf (⟨8,
    12, (15, 0, 0), ((-9, 12, -8), (-8, -12, -9), (12, 1, -12)), 0x9c, 0x13948, 0,
    0x4cc488bc720b88d040cb3954c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1422 : MoveTable := (.node moves1_part_1420 moves1_part_1421)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1423 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -8, -12), (12, 12,
    1),
    (-8, 9, -12)), 0x78, 0x1754, 0, 0x6ad278b1e184c66401d22a882⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1424 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0),
    ((-9, 8, -12), (-8, 9, 12), (12, 12, -1)), 0x1e, 0x1a225, 0, 0x1ca2f121336b8812ad90500e6⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1425 : MoveTable := (.node moves1_part_1423 moves1_part_1424)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1426 : MoveTable := (.node moves1_part_1422 moves1_part_1425)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1427 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, -8, 12), (-8,
    -9, -12), (12, -12, 1)), 0xb4,
    0x1ab01, 0, 0x7c6439a502091cd31c0a83165⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1428 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (-12, 12, 1)), 0xe1, 0x13a21, 0, 0x125131c64f205ae39940640ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1429 : MoveTable := (.node moves1_part_1427 moves1_part_1428)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1430 : MoveTable := (.leaf (⟨3, 12,
    (15, 0, 0), ((-9, -12, 8), (-8, 12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x40a6990df1691c1628a759a00⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1431 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (-12, 1,
    12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1432 : MoveTable := (.node moves1_part_1430 moves1_part_1431)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1433 : MoveTable := (.node moves1_part_1429 moves1_part_1432)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1434 : MoveTable := (.node moves1_part_1426 moves1_part_1433)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1435 : MoveTable := (.node moves1_part_1419 moves1_part_1434)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1436 : MoveTable := (.leaf (⟨4, 16, (0, 9, 0), ((17, 0, 0), (0, -15,
    -8), (0, -8, 15)), 0x27, 0x254c1, 0,
    0x94e1101067118256290e6ad2f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1437 : MoveTable := (.leaf (⟨4, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, 15,
    -8)), 0x1b, 0x2c688, 0, 0x200e39ca30104c54358953dcb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1438 : MoveTable := (.node moves1_part_1436 moves1_part_1437)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1440 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1441 : MoveTable := (.node moves1_part_1439 moves1_part_1440)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1442 : MoveTable := (.node moves1_part_1438 moves1_part_1441)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1443 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1445 : MoveTable := (.node moves1_part_1443 moves1_part_1444)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1448 : MoveTable := (.node moves1_part_1446 moves1_part_1447)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1449 : MoveTable := (.node moves1_part_1445 moves1_part_1448)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1450 : MoveTable := (.node moves1_part_1442 moves1_part_1449)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1452 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1453 : MoveTable := (.node moves1_part_1451 moves1_part_1452)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1456 : MoveTable := (.node moves1_part_1454 moves1_part_1455)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1457 : MoveTable := (.node moves1_part_1453 moves1_part_1456)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1460 : MoveTable := (.node moves1_part_1458 moves1_part_1459)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1463 : MoveTable := (.node moves1_part_1461 moves1_part_1462)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1464 : MoveTable := (.node moves1_part_1460 moves1_part_1463)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1465 : MoveTable := (.node moves1_part_1457 moves1_part_1464)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1466 : MoveTable := (.node moves1_part_1450 moves1_part_1465)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1467 : MoveTable := (.node moves1_part_1435 moves1_part_1466)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1468 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 18, 6), (-18, 1,
    -6), (-6, -6, 17)), 0x4e,
    0x2885a, 0x88804606b0cf889c75a4aa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1469 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, -18, 6), (-6, -6,
    -17),
    (-18, 1, 6)), 0xd8, 0x14a58, 0x1a71c441721460408c4956f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1470 : MoveTable := (.node moves1_part_1468 moves1_part_1469)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1471 : MoveTable := (.leaf (⟨3, 7, (18, 0,
    0), ((-1, 6, 18), (-18, -6, 1), (-6, 17, -6)), 0x72, 0x5313, 0x1041b6060bc0c8b8474ad45, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1472 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (6, -17, -6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1473 : MoveTable := (.node moves1_part_1471 moves1_part_1472)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1474 : MoveTable := (.node moves1_part_1470 moves1_part_1473)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1475 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, 6, -18), (-6,
    -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1476 : MoveTable := (.leaf (⟨8, 7, (18, 0,
    0), ((-1, -6, -18), (-18, 6, -1), (-6, -17, 6)), 0x8d, 0x56a1, 0x104601e1341a3389d12a969,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1477 : MoveTable := (.node moves1_part_1475 moves1_part_1476)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1478 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (6, -6, -17)), 0xe4, 0x545c,
    0x10433dac1820171e22524ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1479 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -18, -6), (-18,
    -1, 6), (-6,
    6, -17)), 0xb1, 0x284cc, 0x887998d00c303b8515152b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1480 : MoveTable := (.node moves1_part_1478 moves1_part_1479)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1481 : MoveTable := (.node moves1_part_1477 moves1_part_1480)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1482 : MoveTable := (.node moves1_part_1474 moves1_part_1481)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1483 : MoveTable := (.leaf (⟨11,
    8, (9, 0, 0), ((17, -6, -6), (-6, -18, 1), (-6, 1, -18)), 0x27, 0x1ab01,
    0xc5781a30a04a246076256e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1484 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (6, -1,
    -18)), 0x8d, 0x13a21, 0xa603c6d40542890f062d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1485 : MoveTable := (.node moves1_part_1483 moves1_part_1484)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1486 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17,
    -6, 6), (6, 1, 18), (6, -18, -1)), 0xb1, 0x1a14c, 0xc51a00a789a189c905b1c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1487 : MoveTable := (.leaf (⟨5,
    11, (10, 0, 0), ((-17, -6, -6), (-6, 18, -1), (-6, -1, 18)), 0x27, 0x14e5,
    0xa6685e202868242274b1cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1488 : MoveTable := (.node moves1_part_1486 moves1_part_1487)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1489 : MoveTable := (.node moves1_part_1485 moves1_part_1488)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1490 : MoveTable := (.leaf (⟨0, 15, (14, 0, 0), ((15, 10, 6), (-10,
    6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0x22d09984540ef5812e2a062, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1491 : MoveTable := (.leaf (⟨9, 12, (14, 0,
    0), ((15, 6, -10), (10, -15, 6), (6, 10, 15)), 0x63, 0x1832a, 0x22a6ac824160773123784c0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1492 : MoveTable := (.node moves1_part_1490 moves1_part_1491)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1493 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, 6, -10), (6,
    -10, -15), (10, 15, -6)), 0x39, 0xa12b,
    0x20f244ad01d280adcc1186a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1494 : MoveTable := (.leaf (⟨5, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15),
    (-6, -15, 10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1495 : MoveTable := (.node moves1_part_1493 moves1_part_1494)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1496 : MoveTable := (.node moves1_part_1492 moves1_part_1495)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1497 : MoveTable := (.node moves1_part_1489 moves1_part_1496)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1498 : MoveTable := (.node moves1_part_1482 moves1_part_1497)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1499 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (6, 15, 10)), 0x4b, 0x3855,
    0x151221b059c45725830bc06, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1500 : MoveTable := (.leaf (⟨0, 12, (5, 0, 0), ((-15, -6, -10), (-10,
    15, 6), (-6,
    -10, 15)), 0x9c, 0x3362, 0x1515b4442a0f06386979820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1501 : MoveTable := (.node moves1_part_1499 moves1_part_1500)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1502 : MoveTable := (.leaf (⟨5, 18, (14, 0, 0),
    ((15, -6, -10), (-6, 10, -15), (-10, -15, -6)), 0xc6, 0x11163, 0x1f0891a5381095858e10cca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1503 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10), (10, -6, 15)), 0x2d, 0x1181d,
    0x1f0280898a1a70b96c30943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1504 : MoveTable := (.node moves1_part_1502 moves1_part_1503)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1505 : MoveTable := (.node moves1_part_1501 moves1_part_1504)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1507 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1508 : MoveTable := (.node moves1_part_1506 moves1_part_1507)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1510 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1511 : MoveTable := (.node moves1_part_1509 moves1_part_1510)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1512 : MoveTable := (.node moves1_part_1508 moves1_part_1511)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1513 : MoveTable := (.node moves1_part_1505 moves1_part_1512)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1514 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1515 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1516 : MoveTable := (.node moves1_part_1514 moves1_part_1515)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1517 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1519 : MoveTable := (.node moves1_part_1517 moves1_part_1518)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1520 : MoveTable := (.node moves1_part_1516 moves1_part_1519)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1523 : MoveTable := (.node moves1_part_1521 moves1_part_1522)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1524 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1526 : MoveTable := (.node moves1_part_1524 moves1_part_1525)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1527 : MoveTable := (.node moves1_part_1523 moves1_part_1526)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1528 : MoveTable := (.node moves1_part_1520 moves1_part_1527)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1529 : MoveTable := (.node moves1_part_1513 moves1_part_1528)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1530 : MoveTable := (.node moves1_part_1498 moves1_part_1529)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1531 : MoveTable := (.node moves1_part_1467 moves1_part_1530)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1532 : MoveTable := (.node moves1_part_1404 moves1_part_1531)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1533 : MoveTable := (.node moves1_part_1277 moves1_part_1532)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2,
    1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6, 0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1535 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115,
    0x14f60a20439b0098a359127, 0x43c65081718292e6b0d23cc44⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1536 : MoveTable := (.node moves1_part_1534 moves1_part_1535)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0),
    ((1, 2, -2), (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af,
    0x31dc99a86562d1100644809af⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1,
    -2)), 0, 0xbb10, 0x1ea6c10e8818228c263912b, 0xac1140de54ba0a110f3349ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1539 : MoveTable := (.node moves1_part_1537 moves1_part_1538)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1540 : MoveTable := (.node moves1_part_1536 moves1_part_1539)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1542 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1543 : MoveTable := (.node moves1_part_1541 moves1_part_1542)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1546 : MoveTable := (.node moves1_part_1544 moves1_part_1545)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1547 : MoveTable := (.node moves1_part_1543 moves1_part_1546)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1548 : MoveTable := (.node moves1_part_1540 moves1_part_1547)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1551 : MoveTable := (.node moves1_part_1549 moves1_part_1550)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1554 : MoveTable := (.node moves1_part_1552 moves1_part_1553)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1555 : MoveTable := (.node moves1_part_1551 moves1_part_1554)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1557 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1558 : MoveTable := (.node moves1_part_1556 moves1_part_1557)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1561 : MoveTable := (.node moves1_part_1559 moves1_part_1560)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1562 : MoveTable := (.node moves1_part_1558 moves1_part_1561)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1563 : MoveTable := (.node moves1_part_1555 moves1_part_1562)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1564 : MoveTable := (.node moves1_part_1548 moves1_part_1563)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1567 : MoveTable := (.node moves1_part_1565 moves1_part_1566)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1570 : MoveTable := (.node moves1_part_1568 moves1_part_1569)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1571 : MoveTable := (.node moves1_part_1567 moves1_part_1570)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1573 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1574 : MoveTable := (.node moves1_part_1572 moves1_part_1573)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1575 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1577 : MoveTable := (.node moves1_part_1575 moves1_part_1576)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1578 : MoveTable := (.node moves1_part_1574 moves1_part_1577)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1579 : MoveTable := (.node moves1_part_1571 moves1_part_1578)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1582 : MoveTable := (.node moves1_part_1580 moves1_part_1581)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1585 : MoveTable := (.node moves1_part_1583 moves1_part_1584)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1586 : MoveTable := (.node moves1_part_1582 moves1_part_1585)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1587 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1588 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1589 : MoveTable := (.node moves1_part_1587 moves1_part_1588)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1590 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1592 : MoveTable := (.node moves1_part_1590 moves1_part_1591)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1593 : MoveTable := (.node moves1_part_1589 moves1_part_1592)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1594 : MoveTable := (.node moves1_part_1586 moves1_part_1593)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1595 : MoveTable := (.node moves1_part_1579 moves1_part_1594)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1596 : MoveTable := (.node moves1_part_1564 moves1_part_1595)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1597 : MoveTable := (.leaf (⟨9, 2, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x40c24114ea6c8c08b9697cd90⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0x289471a08169a405be2c74133⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1599 : MoveTable := (.node moves1_part_1597 moves1_part_1598)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1600 : MoveTable := (.leaf (⟨2, 1,
    (2, 0, 0), ((3, 0, -4), (0, -5, 0), (4, 0, 3)), 0x93, 0, 0x862a923780ec8a20e6882b,
    0x32c64015220b8f1621f29b60a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)),
    0x78, 0, 0xa7720c46ac038c1e90a982, 0x11caa40464301b2641f35a62e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1602 : MoveTable := (.node moves1_part_1600 moves1_part_1601)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1603 : MoveTable := (.node moves1_part_1599 moves1_part_1602)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1604 : MoveTable := (.leaf (⟨7,
    5, (0, 2, 0), ((5, 0, 0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x230118e3010a17b1686a5ca,
    0x104c55a92894271690ef6006e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)),
    0x27, 0, 0x2112840438c465a1ec525cd, 0x5a548118259c6501b9803bda4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1606 : MoveTable := (.node moves1_part_1604 moves1_part_1605)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1607 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1609 : MoveTable := (.node moves1_part_1607 moves1_part_1608)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1610 : MoveTable := (.node moves1_part_1606 moves1_part_1609)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1611 : MoveTable := (.node moves1_part_1603 moves1_part_1610)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1614 : MoveTable := (.node moves1_part_1612 moves1_part_1613)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1617 : MoveTable := (.node moves1_part_1615 moves1_part_1616)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1618 : MoveTable := (.node moves1_part_1614 moves1_part_1617)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1621 : MoveTable := (.node moves1_part_1619 moves1_part_1620)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1624 : MoveTable := (.node moves1_part_1622 moves1_part_1623)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1625 : MoveTable := (.node moves1_part_1621 moves1_part_1624)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1626 : MoveTable := (.node moves1_part_1618 moves1_part_1625)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1627 : MoveTable := (.node moves1_part_1611 moves1_part_1626)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1630 : MoveTable := (.node moves1_part_1628 moves1_part_1629)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1633 : MoveTable := (.node moves1_part_1631 moves1_part_1632)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1634 : MoveTable := (.node moves1_part_1630 moves1_part_1633)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1637 : MoveTable := (.node moves1_part_1635 moves1_part_1636)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1640 : MoveTable := (.node moves1_part_1638 moves1_part_1639)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1641 : MoveTable := (.node moves1_part_1637 moves1_part_1640)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1642 : MoveTable := (.node moves1_part_1634 moves1_part_1641)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1643 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1645 : MoveTable := (.node moves1_part_1643 moves1_part_1644)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1648 : MoveTable := (.node moves1_part_1646 moves1_part_1647)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1649 : MoveTable := (.node moves1_part_1645 moves1_part_1648)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1652 : MoveTable := (.node moves1_part_1650 moves1_part_1651)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1655 : MoveTable := (.node moves1_part_1653 moves1_part_1654)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1656 : MoveTable := (.node moves1_part_1652 moves1_part_1655)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1657 : MoveTable := (.node moves1_part_1649 moves1_part_1656)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1658 : MoveTable := (.node moves1_part_1642 moves1_part_1657)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1659 : MoveTable := (.node moves1_part_1627 moves1_part_1658)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1660 : MoveTable := (.node moves1_part_1596 moves1_part_1659)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1661 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, 8, 0), (0, 0, 17),
    (8, -15, 0)), 0x78, 0x3362, 0,
    0x82e26025cc7cc8209c656c948⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1662 : MoveTable := (.leaf (⟨8, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8, 0,
    15)), 0x6c, 0x18a54, 0, 0x4818e5c0d1792621b42a3a0b2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1663 : MoveTable := (.node moves1_part_1661 moves1_part_1662)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1664 : MoveTable := (.leaf (⟨6, 2, (9, 0, 0),
    ((-15, 0, 8), (0, -17, 0), (8, 0, 15)), 0xc6, 0x3855, 0, 0x6bcea906682c06c88960499c4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1665 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8, 15, 0)), 0x87, 0x18561, 0,
    0x392c84566209f3521b219427⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1666 : MoveTable := (.node moves1_part_1664 moves1_part_1665)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1667 : MoveTable := (.node moves1_part_1663 moves1_part_1666)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1668 : MoveTable := (.leaf (⟨6, 6, (16, 0, 0), ((-1, -12, -12), (12,
    -9, 8), (-12, -8, 9)), 0x8d, 0x2959, 0, 0x80a203b8af50c295b10d91a64⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1669 : MoveTable := (.leaf (⟨9, 4, (1, 0,
    0), ((1, 12, -12), (12, -9, -8), (12, 8, 9)), 0x8d, 0x13a21, 0,
    0x9c461311cc2a1678264a0344f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1670 : MoveTable := (.node moves1_part_1668 moves1_part_1669)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1671 : MoveTable := (.leaf (⟨6, 4, (16, 0, 0), ((-1, 12, -12), (-12,
    -9,
    -8), (-12, 8, 9)), 0x72, 0x13305, 0, 0x8e33638863ad05789a054930⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1672 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0),
    ((1, -12, -12), (12, 9, -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1673 : MoveTable := (.node moves1_part_1671 moves1_part_1672)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1674 : MoveTable := (.node moves1_part_1670 moves1_part_1673)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1675 : MoveTable := (.node moves1_part_1667 moves1_part_1674)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1676 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (-12, -1, -12)),
    0xc9, 0x2a63, 0, 0x6ccae53c8b89e426192018608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1677 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, -12, 8), (-8,
    -12, -9), (12, 1, -12)), 0x63, 0x8953, 0, 0x540ab930913346e3cc280092f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1678 : MoveTable := (.node moves1_part_1676 moves1_part_1677)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1679 : MoveTable := (.leaf (⟨7,
    15, (15, 0, 0), ((-9, 8, 12), (-12, -12, -1), (-8, 9, -12)), 0x2d, 0x270d, 0,
    0x8a9066ce007b0474864e22ca3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1680 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12, 12,
    -1)), 0x4b, 0x1942c, 0, 0x139b01a50c8c8a022a6f584c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1681 : MoveTable := (.node moves1_part_1679 moves1_part_1680)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1682 : MoveTable := (.node moves1_part_1678 moves1_part_1681)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1683 : MoveTable := (.leaf (⟨7, 15, (15, 0,
    0), ((-9, -8, 12), (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0,
    0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1684 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (12, -12,
    -1)), 0xb4, 0xb82a, 0, 0x1a12c135d02823231d619bc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1685 : MoveTable := (.node moves1_part_1683 moves1_part_1684)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1686 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9,
    12, -8), (-8, 12, 9), (-12, 1, -12)), 0x9c, 0x10665, 0, 0x511eb6966e90a278206148186⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1687 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, 12, 8), (-8, 12,
    -9), (12, -1, -12)), 0x36, 0x1754, 0,
    0x911915160b1b8cd4bc020a0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1688 : MoveTable := (.node moves1_part_1686 moves1_part_1687)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1689 : MoveTable := (.node moves1_part_1685 moves1_part_1688)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1690 : MoveTable := (.node moves1_part_1682 moves1_part_1689)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1691 : MoveTable := (.node moves1_part_1675 moves1_part_1690)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1692 : MoveTable := (.leaf (⟨7, 17, (0, 15, 0),
    ((17, 0, 0), (0, 8, -15), (0, 15, 8)), 0xe4, 0x2c053, 0, 0x635cf2982239060929709a131⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1693 : MoveTable := (.leaf (⟨7, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15, 8)), 0x4e, 0x25650, 0,
    0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1694 : MoveTable := (.node moves1_part_1692 moves1_part_1693)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1696 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1697 : MoveTable := (.node moves1_part_1695 moves1_part_1696)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1698 : MoveTable := (.node moves1_part_1694 moves1_part_1697)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1699 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1701 : MoveTable := (.node moves1_part_1699 moves1_part_1700)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1702 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1704 : MoveTable := (.node moves1_part_1702 moves1_part_1703)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1705 : MoveTable := (.node moves1_part_1701 moves1_part_1704)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1706 : MoveTable := (.node moves1_part_1698 moves1_part_1705)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1707 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1709 : MoveTable := (.node moves1_part_1707 moves1_part_1708)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1712 : MoveTable := (.node moves1_part_1710 moves1_part_1711)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1713 : MoveTable := (.node moves1_part_1709 moves1_part_1712)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1716 : MoveTable := (.node moves1_part_1714 moves1_part_1715)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1719 : MoveTable := (.node moves1_part_1717 moves1_part_1718)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1720 : MoveTable := (.node moves1_part_1716 moves1_part_1719)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1721 : MoveTable := (.node moves1_part_1713 moves1_part_1720)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1722 : MoveTable := (.node moves1_part_1706 moves1_part_1721)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1723 : MoveTable := (.node moves1_part_1691 moves1_part_1722)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1724 : MoveTable := (.leaf (⟨3, 6, (1, 0, 0), ((1, -18, -6), (18, -1,
    6), (-6, -6, 17)), 0x1b, 0x20a99,
    0xa988860634ee805e65208b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1725 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, 18, -6), (6, 6,
    17), (-18, 1,
    6)), 0x8d, 0xd898, 0x1861c0227a567044ad4114e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1726 : MoveTable := (.node moves1_part_1724 moves1_part_1725)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1727 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, -6,
    -18), (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0x1c602e240a46a820457b587, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1728 : MoveTable := (.leaf (⟨8,
    0, (1, 0, 0), ((1, -6, 18), (-18, -6, -1), (-6, 17, 6)), 0x27, 0x2b460,
    0xef500b0409634c48173586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1729 : MoveTable := (.node moves1_part_1727 moves1_part_1728)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1730 : MoveTable := (.node moves1_part_1726 moves1_part_1729)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1731 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, 6, -18), (-18,
    6, 1), (6, 17, 6)), 0x8d, 0x23151, 0xce1a8298900b116083b58f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1732 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0),
    ((1, 6, 18), (-18, 6, -1), (-6, -17, 6)), 0x72, 0x1d062, 0x1e758d022c140205313358e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1733 : MoveTable := (.node moves1_part_1731 moves1_part_1732)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1734 : MoveTable := (.leaf (⟨3, 6, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (-6, 6, 17)), 0xb1, 0x429d,
    0x1253b98d1822279a015a08a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1735 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18,
    -1, 6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1736 : MoveTable := (.node moves1_part_1734 moves1_part_1735)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1737 : MoveTable := (.node moves1_part_1733 moves1_part_1736)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1738 : MoveTable := (.node moves1_part_1730 moves1_part_1737)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1739 : MoveTable := (.leaf (⟨9, 11,
    (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953, 0xc5509011b40f3c22472d2c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1740 : MoveTable := (.leaf (⟨6, 11, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (6, 18, 1)), 0xb1, 0x18ab,
    0xa61282868de081c917256c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1741 : MoveTable := (.node moves1_part_1739 moves1_part_1740)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1742 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((-17, -6, 6), (-6,
    -1,
    -18), (-6, 18, 1)), 0x4e, 0x1754, 0xa603c6d40542890f062d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1743 : MoveTable := (.leaf (⟨6, 9, (9, 0, 0),
    ((17, 6, 6), (-6, -1, 18), (6, -18, 1)), 0xb1, 0xb0a5, 0x8748d600b84c3422553da8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1744 : MoveTable := (.node moves1_part_1742 moves1_part_1743)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1745 : MoveTable := (.node moves1_part_1741 moves1_part_1744)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1746 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0), ((15, 10, 6), (-6,
    15, -10), (-10, 6, 15)), 0x87, 0xa8c5,
    0x20f01524444ed7058b32843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1747 : MoveTable := (.leaf (⟨6, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0x20f424e0696246396150cc2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1748 : MoveTable := (.node moves1_part_1746 moves1_part_1747)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1749 : MoveTable := (.leaf (⟨0, 14, (14, 0,
    0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0x22e2c08c01909129ed09c6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1750 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, 10, 6), (6, 15,
    -10), (-10, -6, -15)), 0x87, 0x1181d,
    0x22e61a092a0805344f18567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1751 : MoveTable := (.node moves1_part_1749 moves1_part_1750)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1752 : MoveTable := (.node moves1_part_1748 moves1_part_1751)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1753 : MoveTable := (.node moves1_part_1745 moves1_part_1752)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1754 : MoveTable := (.node moves1_part_1738 moves1_part_1753)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1755 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0),
    ((15, -10, 6), (-6, -15, -10), (-10, -6, 15)), 0x78, 0x11ac4, 0x1f03b5114900562dc11a846, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1756 : MoveTable := (.leaf (⟨0, 13, (5, 0, 0), ((-15, -6, -10), (-6,
    -10, 15), (10, -15, -6)), 0x39, 0x11163,
    0x1317b8653acd04282d61002, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1757 : MoveTable := (.node moves1_part_1755 moves1_part_1756)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1758 : MoveTable := (.leaf (⟨6, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10,
    15), (-10, -15, -6)), 0x6c, 0x11728, 0x1318196728dcf685481008c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1759 : MoveTable := (.leaf (⟨4, 14, (5, 0,
    0), ((-15, -10, 6), (6, -15, -10), (-10, 6, -15)), 0x78, 0xaa1c, 0x1d1200a88258613d4d38563,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1760 : MoveTable := (.node moves1_part_1758 moves1_part_1759)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1761 : MoveTable := (.node moves1_part_1757 moves1_part_1760)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1763 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1764 : MoveTable := (.node moves1_part_1762 moves1_part_1763)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1766 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1767 : MoveTable := (.node moves1_part_1765 moves1_part_1766)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1768 : MoveTable := (.node moves1_part_1764 moves1_part_1767)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1769 : MoveTable := (.node moves1_part_1761 moves1_part_1768)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1770 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1772 : MoveTable := (.node moves1_part_1770 moves1_part_1771)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1775 : MoveTable := (.node moves1_part_1773 moves1_part_1774)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1776 : MoveTable := (.node moves1_part_1772 moves1_part_1775)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1779 : MoveTable := (.node moves1_part_1777 moves1_part_1778)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1780 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1782 : MoveTable := (.node moves1_part_1780 moves1_part_1781)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1783 : MoveTable := (.node moves1_part_1779 moves1_part_1782)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1784 : MoveTable := (.node moves1_part_1776 moves1_part_1783)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1785 : MoveTable := (.node moves1_part_1769 moves1_part_1784)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1786 : MoveTable := (.node moves1_part_1754 moves1_part_1785)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1787 : MoveTable := (.node moves1_part_1723 moves1_part_1786)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1788 : MoveTable := (.node moves1_part_1660 moves1_part_1787)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x98d45338e94458b6be0291001⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0), ((-1, 2,
    -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x18950a0372171090e0699e5,
    0x54ca33992e621719400d0bc82⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1791 : MoveTable := (.node moves1_part_1789 moves1_part_1790)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2),
    (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9, 0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1793 : MoveTable := (.leaf (⟨3,
    3, (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1794 : MoveTable := (.node moves1_part_1792 moves1_part_1793)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1795 : MoveTable := (.node moves1_part_1791 moves1_part_1794)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1798 : MoveTable := (.node moves1_part_1796 moves1_part_1797)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1801 : MoveTable := (.node moves1_part_1799 moves1_part_1800)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1802 : MoveTable := (.node moves1_part_1798 moves1_part_1801)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1803 : MoveTable := (.node moves1_part_1795 moves1_part_1802)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1805 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1806 : MoveTable := (.node moves1_part_1804 moves1_part_1805)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1807 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1809 : MoveTable := (.node moves1_part_1807 moves1_part_1808)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1810 : MoveTable := (.node moves1_part_1806 moves1_part_1809)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1813 : MoveTable := (.node moves1_part_1811 moves1_part_1812)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1816 : MoveTable := (.node moves1_part_1814 moves1_part_1815)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1817 : MoveTable := (.node moves1_part_1813 moves1_part_1816)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1818 : MoveTable := (.node moves1_part_1810 moves1_part_1817)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1819 : MoveTable := (.node moves1_part_1803 moves1_part_1818)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1822 : MoveTable := (.node moves1_part_1820 moves1_part_1821)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1823 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1825 : MoveTable := (.node moves1_part_1823 moves1_part_1824)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1826 : MoveTable := (.node moves1_part_1822 moves1_part_1825)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1829 : MoveTable := (.node moves1_part_1827 moves1_part_1828)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1832 : MoveTable := (.node moves1_part_1830 moves1_part_1831)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1833 : MoveTable := (.node moves1_part_1829 moves1_part_1832)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1834 : MoveTable := (.node moves1_part_1826 moves1_part_1833)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1837 : MoveTable := (.node moves1_part_1835 moves1_part_1836)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1840 : MoveTable := (.node moves1_part_1838 moves1_part_1839)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1841 : MoveTable := (.node moves1_part_1837 moves1_part_1840)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1842 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1844 : MoveTable := (.node moves1_part_1842 moves1_part_1843)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1847 : MoveTable := (.node moves1_part_1845 moves1_part_1846)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1848 : MoveTable := (.node moves1_part_1844 moves1_part_1847)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1849 : MoveTable := (.node moves1_part_1841 moves1_part_1848)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1850 : MoveTable := (.node moves1_part_1834 moves1_part_1849)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1851 : MoveTable := (.node moves1_part_1819 moves1_part_1850)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0, 0, 5),
    (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2, 0x48805190cb8b8e16c9488326f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1853 : MoveTable := (.leaf (⟨7, 1,
    (3, 0, 0), ((-3, 0, -4), (0, 5, 0), (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b,
    0x1152022c66706274324f6cd50⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1854 : MoveTable := (.node moves1_part_1852 moves1_part_1853)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0,
    5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f, 0x128e0199612b0936a5d093e28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1856 : MoveTable := (.leaf (⟨10, 3, (3,
    0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1857 : MoveTable := (.node moves1_part_1855 moves1_part_1856)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1858 : MoveTable := (.node moves1_part_1854 moves1_part_1857)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0, 0), (0, -3,
    -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c, 0x21c034a16a6b1ee90833818b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b,
    0x4ad0a200e37b9ac2c6060ce42⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1861 : MoveTable := (.node moves1_part_1859 moves1_part_1860)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1864 : MoveTable := (.node moves1_part_1862 moves1_part_1863)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1865 : MoveTable := (.node moves1_part_1861 moves1_part_1864)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1866 : MoveTable := (.node moves1_part_1858 moves1_part_1865)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1869 : MoveTable := (.node moves1_part_1867 moves1_part_1868)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1871 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1872 : MoveTable := (.node moves1_part_1870 moves1_part_1871)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1873 : MoveTable := (.node moves1_part_1869 moves1_part_1872)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1874 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1876 : MoveTable := (.node moves1_part_1874 moves1_part_1875)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1879 : MoveTable := (.node moves1_part_1877 moves1_part_1878)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1880 : MoveTable := (.node moves1_part_1876 moves1_part_1879)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1881 : MoveTable := (.node moves1_part_1873 moves1_part_1880)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1882 : MoveTable := (.node moves1_part_1866 moves1_part_1881)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1885 : MoveTable := (.node moves1_part_1883 moves1_part_1884)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1887 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1888 : MoveTable := (.node moves1_part_1886 moves1_part_1887)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1889 : MoveTable := (.node moves1_part_1885 moves1_part_1888)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1890 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1892 : MoveTable := (.node moves1_part_1890 moves1_part_1891)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1895 : MoveTable := (.node moves1_part_1893 moves1_part_1894)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1896 : MoveTable := (.node moves1_part_1892 moves1_part_1895)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1897 : MoveTable := (.node moves1_part_1889 moves1_part_1896)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1900 : MoveTable := (.node moves1_part_1898 moves1_part_1899)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1902 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1903 : MoveTable := (.node moves1_part_1901 moves1_part_1902)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1904 : MoveTable := (.node moves1_part_1900 moves1_part_1903)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1905 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1907 : MoveTable := (.node moves1_part_1905 moves1_part_1906)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1910 : MoveTable := (.node moves1_part_1908 moves1_part_1909)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1911 : MoveTable := (.node moves1_part_1907 moves1_part_1910)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1912 : MoveTable := (.node moves1_part_1904 moves1_part_1911)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1913 : MoveTable := (.node moves1_part_1897 moves1_part_1912)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1914 : MoveTable := (.node moves1_part_1882 moves1_part_1913)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1915 : MoveTable := (.node moves1_part_1851 moves1_part_1914)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1916 : MoveTable := (.leaf (⟨10, 3, (9, 0, 0), ((-15,
    -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0, 0x721e42a6128b4c7188209b14b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1917 : MoveTable := (.leaf (⟨11, 3, (8, 0, 0), ((15, 0, 8), (-8, 0,
    15), (0, 17, 0)), 0x36, 0x11ac4, 0,
    0x411cf4c8b069e260304b1a833⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1918 : MoveTable := (.node moves1_part_1916 moves1_part_1917)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1919 : MoveTable := (.leaf (⟨2, 0, (9, 0, 0), ((-15, 0, 8), (-8, 0,
    -15),
    (0, 17, 0)), 0x36, 0x11ac4, 0, 0x9c44a60dab0383279d0549206⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1920 : MoveTable := (.leaf (⟨5, 1, (9, 0, 0), ((-15,
    8, 0), (0, 0, 17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x34570639201126f42a4d28ce1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1921 : MoveTable := (.node moves1_part_1919 moves1_part_1920)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1922 : MoveTable := (.node moves1_part_1918 moves1_part_1921)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1923 : MoveTable := (.leaf (⟨0, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x78da1348905880854d3171d85⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1924 : MoveTable := (.leaf (⟨4, 4, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (12, -9,
    -8)), 0x4e, 0x1a868, 0, 0x730c4186713a1656a9e914012⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1925 : MoveTable := (.node moves1_part_1923 moves1_part_1924)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1926 : MoveTable := (.leaf (⟨2, 6, (16, 0, 0),
    ((-1, 12, -12), (12, -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0, 0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1927 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0,
    0x3388c98e2159ca813c0d92a09⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1928 : MoveTable := (.node moves1_part_1926 moves1_part_1927)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1929 : MoveTable := (.node moves1_part_1925 moves1_part_1928)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1930 : MoveTable := (.node moves1_part_1922 moves1_part_1929)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1931 : MoveTable := (.leaf (⟨2, 14, (2, 0, 0), ((9, -12,
    -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0, 0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1932 : MoveTable := (.leaf (⟨9,
    10, (15, 0, 0), ((-9, 12, -8), (8, 12, 9), (12, 1, -12)), 0x36, 0x10b0b, 0,
    0x5bc8a74cad3c4523300908d10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1933 : MoveTable := (.node moves1_part_1931 moves1_part_1932)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1934 : MoveTable := (.leaf (⟨8, 8, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1),
    (8, -9, 12)), 0xd2, 0x19115, 0, 0x925617426763ca051a2d1a044⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1935 : MoveTable := (.leaf (⟨10, 14, (2, 0, 0),
    ((9, -8, 12), (12, 12, -1), (-8, 9, 12)), 0xd2, 0x86ac, 0, 0xb1f13ad2d9c0c30224e51444⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1936 : MoveTable := (.node moves1_part_1934 moves1_part_1935)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1937 : MoveTable := (.node moves1_part_1933 moves1_part_1936)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1938 : MoveTable := (.leaf (⟨9, 9, (2, 0, 0), ((9, 8, -12), (-12, 12,
    -1), (8, 9, 12)), 0x78,
    0x13948, 0, 0x931e67290020670194496c567⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1939 : MoveTable := (.leaf (⟨4, 15, (2, 0, 0), ((9, 8, 12), (12, -12,
    -1), (8, 9, -12)), 0x78, 0x2a63, 0, 0x321510426d3898f1956474829⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1940 : MoveTable := (.node moves1_part_1938 moves1_part_1939)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1941 : MoveTable := (.leaf (⟨4, 8, (2,
    0, 0), ((9, 12, -8), (-12, 1, -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x4864b81dd3781856a0c450a23⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1942 : MoveTable := (.leaf (⟨6, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12,
    -1, -12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1943 : MoveTable := (.node moves1_part_1941 moves1_part_1942)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1944 : MoveTable := (.node moves1_part_1940 moves1_part_1943)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1945 : MoveTable := (.node moves1_part_1937 moves1_part_1944)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1946 : MoveTable := (.node moves1_part_1930 moves1_part_1945)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1947 : MoveTable := (.leaf (⟨7, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)), 0x4e, 0x25650, 0,
    0x84a33180e4088a66a12c7a96e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1948 : MoveTable := (.leaf (⟨6, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15,
    8)), 0x4e, 0x25650, 0, 0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1949 : MoveTable := (.node moves1_part_1947 moves1_part_1948)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1951 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1952 : MoveTable := (.node moves1_part_1950 moves1_part_1951)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1953 : MoveTable := (.node moves1_part_1949 moves1_part_1952)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1956 : MoveTable := (.node moves1_part_1954 moves1_part_1955)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1958 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1959 : MoveTable := (.node moves1_part_1957 moves1_part_1958)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1960 : MoveTable := (.node moves1_part_1956 moves1_part_1959)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1961 : MoveTable := (.node moves1_part_1953 moves1_part_1960)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1963 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1964 : MoveTable := (.node moves1_part_1962 moves1_part_1963)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1967 : MoveTable := (.node moves1_part_1965 moves1_part_1966)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1968 : MoveTable := (.node moves1_part_1964 moves1_part_1967)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1971 : MoveTable := (.node moves1_part_1969 moves1_part_1970)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1974 : MoveTable := (.node moves1_part_1972 moves1_part_1973)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1975 : MoveTable := (.node moves1_part_1971 moves1_part_1974)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1976 : MoveTable := (.node moves1_part_1968 moves1_part_1975)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1977 : MoveTable := (.node moves1_part_1961 moves1_part_1976)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1978 : MoveTable := (.node moves1_part_1946 moves1_part_1977)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1979 : MoveTable := (.leaf (⟨10, 2, (1, 0, 0), ((1, -18, -6), (-6, -6,
    17), (-18, 1, -6)), 0x72,
    0x22ac8, 0xed88c22438ca801844acaf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1980 : MoveTable := (.leaf (⟨8, 4, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17), (18, -1, -6)), 0x72, 0x15843, 0x16504041439841c4ca79da9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1981 : MoveTable := (.node moves1_part_1979 moves1_part_1980)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1982 : MoveTable := (.leaf (⟨4, 4, (1,
    0, 0), ((1, -6, -18), (6, -17, 6), (-18, -6, 1)), 0xe4, 0x15119, 0x1650ba04030488a8666bd27,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1983 : MoveTable := (.leaf (⟨6, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1984 : MoveTable := (.node moves1_part_1982 moves1_part_1983)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1985 : MoveTable := (.node moves1_part_1981 moves1_part_1984)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1986 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, 6, -18), (-6,
    -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1987 : MoveTable := (.leaf (⟨9, 1, (18, 0,
    0), ((-1, -6, -18), (18, -6, 1), (-6, -17, 6)), 0x27, 0x1c0a9, 0x1c650d2124560289103b1af,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1988 : MoveTable := (.node moves1_part_1986 moves1_part_1987)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1989 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, 18, -6), (-6, 6,
    17), (18, 1, 6)), 0x72, 0xd0d4,
    0x1863ad2f106036962072888, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1990 : MoveTable := (.leaf (⟨9, 5, (1, 0, 0), ((1, 18, 6), (6, -6,
    17), (18, 1,
    -6)), 0x72, 0x21685, 0x8a6952f088113ac704198e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1991 : MoveTable := (.node moves1_part_1989 moves1_part_1990)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1992 : MoveTable := (.node moves1_part_1988 moves1_part_1991)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1993 : MoveTable := (.node moves1_part_1985 moves1_part_1992)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1994 : MoveTable := (.leaf (⟨3, 11,
    (10, 0, 0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953, 0xc5509011b40f3c22472d2c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1995 : MoveTable := (.leaf (⟨2, 9, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (6, -1, -18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1996 : MoveTable := (.node moves1_part_1994 moves1_part_1995)
/-- Generated certificate helper. -/
noncomputable def moves1_part_1997 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((-17, -6, 6), (-6,
    18, 1),
    (-6, -1, -18)), 0x8d, 0x851d, 0xc50b44f50103810f14b98b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1998 : MoveTable := (.leaf (⟨0, 8, (10, 0, 0), ((-17,
    -6, -6), (6, 1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0xa640d4013c2d3c6045b989, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_1999 : MoveTable := (.node moves1_part_1997 moves1_part_1998)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2000 : MoveTable := (.node moves1_part_1996 moves1_part_1999)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2001 : MoveTable := (.leaf (⟨4, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)), 0xb4,
    0x18a54, 0x22a115676c08860dc933c01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2002 : MoveTable := (.leaf (⟨7, 13, (14, 0, 0), ((15, 6, -10), (6, 10,
    15), (-10, 15, -6)), 0xc6, 0xa12b, 0x22973ca359e06521a160082, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2003 : MoveTable := (.node moves1_part_2001 moves1_part_2002)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2004 : MoveTable := (.leaf (⟨1, 18,
    (14, 0, 0), ((15, -6, 10), (-6, 10, 15), (-10, -15, 6)), 0x39, 0xa12b,
    0x20f244ad01d280adcc1186a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2005 : MoveTable := (.leaf (⟨11, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15), (6,
    15, -10)), 0x1e, 0x1888d, 0x22a4120d3aca24b86c081e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2006 : MoveTable := (.node moves1_part_2004 moves1_part_2005)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2007 : MoveTable := (.node moves1_part_2003 moves1_part_2006)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2008 : MoveTable := (.node moves1_part_2000 moves1_part_2007)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2009 : MoveTable := (.node moves1_part_1993 moves1_part_2008)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2010 : MoveTable := (.leaf (⟨9, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10, -6, 15)), 0x87, 0xaa1c,
    0x110229f171c665b12203425, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2011 : MoveTable := (.leaf (⟨3, 13, (5, 0, 0), ((-15, -6, -10), (-6,
    -10, 15),
    (10, -15, -6)), 0x39, 0x11163, 0x1317b8653acd04282d61002, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2012 : MoveTable := (.node moves1_part_2010 moves1_part_2011)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2013 : MoveTable := (.leaf (⟨9, 13, (14, 0,
    0), ((15, -6, -10), (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0x1318196728dcf685481008c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2014 : MoveTable := (.leaf (⟨8, 13, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (10, -6, 15)), 0x87, 0x11ac4,
    0x13138ccf839650a1aa20980, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2015 : MoveTable := (.node moves1_part_2013 moves1_part_2014)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2016 : MoveTable := (.node moves1_part_2012 moves1_part_2015)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2019 : MoveTable := (.node moves1_part_2017 moves1_part_2018)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2021 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2022 : MoveTable := (.node moves1_part_2020 moves1_part_2021)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2023 : MoveTable := (.node moves1_part_2019 moves1_part_2022)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2024 : MoveTable := (.node moves1_part_2016 moves1_part_2023)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2026 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2027 : MoveTable := (.node moves1_part_2025 moves1_part_2026)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2028 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2030 : MoveTable := (.node moves1_part_2028 moves1_part_2029)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2031 : MoveTable := (.node moves1_part_2027 moves1_part_2030)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2034 : MoveTable := (.node moves1_part_2032 moves1_part_2033)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2037 : MoveTable := (.node moves1_part_2035 moves1_part_2036)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2038 : MoveTable := (.node moves1_part_2034 moves1_part_2037)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2039 : MoveTable := (.node moves1_part_2031 moves1_part_2038)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2040 : MoveTable := (.node moves1_part_2024 moves1_part_2039)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2041 : MoveTable := (.node moves1_part_2009 moves1_part_2040)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2042 : MoveTable := (.node moves1_part_1978 moves1_part_2041)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2043 : MoveTable := (.node moves1_part_1915 moves1_part_2042)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2044 : MoveTable := (.node moves1_part_1788 moves1_part_2043)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2045 : MoveTable := (.node moves1_part_1533 moves1_part_2044)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2046 : MoveTable := (.node moves1_part_1022 moves1_part_2045)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0),
    ((-1, 2, 2), (-2, 1, -2), (2, 2, -1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x795030442b53a0994d84688c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)),
    0, 0x13305, 0x1cb782216353019c8241945, 0x534011113092d0f638b31c4c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2049 : MoveTable := (.node moves1_part_2047 moves1_part_2048)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2050 : MoveTable := (.leaf (⟨10, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)),
    0, 0x2959, 0x1a87c54b80523308053918e, 0x22c4c41a4754da9004ae1be11⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2052 : MoveTable := (.node moves1_part_2050 moves1_part_2051)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2053 : MoveTable := (.node moves1_part_2049 moves1_part_2052)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2056 : MoveTable := (.node moves1_part_2054 moves1_part_2055)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2059 : MoveTable := (.node moves1_part_2057 moves1_part_2058)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2060 : MoveTable := (.node moves1_part_2056 moves1_part_2059)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2061 : MoveTable := (.node moves1_part_2053 moves1_part_2060)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2064 : MoveTable := (.node moves1_part_2062 moves1_part_2063)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2067 : MoveTable := (.node moves1_part_2065 moves1_part_2066)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2068 : MoveTable := (.node moves1_part_2064 moves1_part_2067)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2070 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2071 : MoveTable := (.node moves1_part_2069 moves1_part_2070)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2074 : MoveTable := (.node moves1_part_2072 moves1_part_2073)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2075 : MoveTable := (.node moves1_part_2071 moves1_part_2074)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2076 : MoveTable := (.node moves1_part_2068 moves1_part_2075)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2077 : MoveTable := (.node moves1_part_2061 moves1_part_2076)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2080 : MoveTable := (.node moves1_part_2078 moves1_part_2079)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2083 : MoveTable := (.node moves1_part_2081 moves1_part_2082)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2084 : MoveTable := (.node moves1_part_2080 moves1_part_2083)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2087 : MoveTable := (.node moves1_part_2085 moves1_part_2086)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2090 : MoveTable := (.node moves1_part_2088 moves1_part_2089)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2091 : MoveTable := (.node moves1_part_2087 moves1_part_2090)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2092 : MoveTable := (.node moves1_part_2084 moves1_part_2091)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2095 : MoveTable := (.node moves1_part_2093 moves1_part_2094)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2098 : MoveTable := (.node moves1_part_2096 moves1_part_2097)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2099 : MoveTable := (.node moves1_part_2095 moves1_part_2098)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2100 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2101 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2102 : MoveTable := (.node moves1_part_2100 moves1_part_2101)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2103 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2105 : MoveTable := (.node moves1_part_2103 moves1_part_2104)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2106 : MoveTable := (.node moves1_part_2102 moves1_part_2105)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2107 : MoveTable := (.node moves1_part_2099 moves1_part_2106)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2108 : MoveTable := (.node moves1_part_2092 moves1_part_2107)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2109 : MoveTable := (.node moves1_part_2077 moves1_part_2108)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2110 : MoveTable := (.leaf (⟨4, 3, (3, 0,
    0), ((-3, -4, 0), (4, -3, 0), (0, 0, 5)), 0x1e, 0, 0xc7105cf2154b636301a500,
    0x49ca0098887c0439b14b749b1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0,
    -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0x289471a08169a405be2c74133⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2112 : MoveTable := (.node moves1_part_2110 moves1_part_2111)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2113 : MoveTable := (.leaf (⟨6, 1,
    (3, 0, 0), ((-3, 0, 4), (0, -5, 0), (-4, 0, -3)), 0x39, 0, 0xc43b1e048caa83a285882d,
    0x24a230d643c42e82a6d7c988⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)),
    0xe1, 0, 0xe652c8573c418c18d02503, 0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2115 : MoveTable := (.node moves1_part_2113 moves1_part_2114)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2116 : MoveTable := (.node moves1_part_2112 moves1_part_2115)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2117 : MoveTable := (.leaf (⟨9,
    4, (0, 2, 0), ((5, 0, 0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x180e452d0973d8d894d098452⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)),
    0x72, 0, 0x2302080530c27525cd5a1ec, 0x5216919c04635cf14a6134225⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2119 : MoveTable := (.node moves1_part_2117 moves1_part_2118)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2120 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2122 : MoveTable := (.node moves1_part_2120 moves1_part_2121)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2123 : MoveTable := (.node moves1_part_2119 moves1_part_2122)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2124 : MoveTable := (.node moves1_part_2116 moves1_part_2123)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2127 : MoveTable := (.node moves1_part_2125 moves1_part_2126)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2129 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2130 : MoveTable := (.node moves1_part_2128 moves1_part_2129)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2131 : MoveTable := (.node moves1_part_2127 moves1_part_2130)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2133 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2134 : MoveTable := (.node moves1_part_2132 moves1_part_2133)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2135 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2137 : MoveTable := (.node moves1_part_2135 moves1_part_2136)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2138 : MoveTable := (.node moves1_part_2134 moves1_part_2137)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2139 : MoveTable := (.node moves1_part_2131 moves1_part_2138)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2140 : MoveTable := (.node moves1_part_2124 moves1_part_2139)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2143 : MoveTable := (.node moves1_part_2141 moves1_part_2142)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2146 : MoveTable := (.node moves1_part_2144 moves1_part_2145)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2147 : MoveTable := (.node moves1_part_2143 moves1_part_2146)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2150 : MoveTable := (.node moves1_part_2148 moves1_part_2149)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2153 : MoveTable := (.node moves1_part_2151 moves1_part_2152)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2154 : MoveTable := (.node moves1_part_2150 moves1_part_2153)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2155 : MoveTable := (.node moves1_part_2147 moves1_part_2154)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2156 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2158 : MoveTable := (.node moves1_part_2156 moves1_part_2157)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2161 : MoveTable := (.node moves1_part_2159 moves1_part_2160)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2162 : MoveTable := (.node moves1_part_2158 moves1_part_2161)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2165 : MoveTable := (.node moves1_part_2163 moves1_part_2164)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2168 : MoveTable := (.node moves1_part_2166 moves1_part_2167)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2169 : MoveTable := (.node moves1_part_2165 moves1_part_2168)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2170 : MoveTable := (.node moves1_part_2162 moves1_part_2169)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2171 : MoveTable := (.node moves1_part_2155 moves1_part_2170)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2172 : MoveTable := (.node moves1_part_2140 moves1_part_2171)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2173 : MoveTable := (.node moves1_part_2109 moves1_part_2172)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2174 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, -8, 0), (-8, 15,
    0), (0, 0, 17)), 0xe1, 0x11163, 0,
    0x8aa621ad8d74801290e67c109⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2175 : MoveTable := (.leaf (⟨6, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8, 0,
    15)), 0x6c, 0x18a54, 0, 0x4818e5c0d1792621b42a3a0b2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2176 : MoveTable := (.node moves1_part_2174 moves1_part_2175)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2177 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((15,
    0, -8), (0, -17, 0), (-8, 0, -15)), 0x6c, 0x18a54, 0, 0x94c2869dea1b0b07112658222⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2178 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0,
    0x1b16d8cd42005d2425f0398a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2179 : MoveTable := (.node moves1_part_2177 moves1_part_2178)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2180 : MoveTable := (.node moves1_part_2176 moves1_part_2179)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2181 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, 12, 12), (12,
    8, -9), (-12, 9, -8)), 0x4e, 0xbb10, 0, 0x681822ccf24988a5c51078dc1⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2182 : MoveTable := (.leaf (⟨0, 6, (1, 0,
    0), ((1, 12, -12), (-12, 9, 8), (12, 8, 9)), 0x27, 0x108e9, 0, 0x7b8a700a301a92162da834893⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2183 : MoveTable := (.node moves1_part_2181 moves1_part_2182)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2184 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, -12, 12), (12, -8,
    -9), (-12, -9, -8)), 0xe4, 0x19115,
    0, 0x29e726b00222926705e344171⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2185 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, -12, -12), (-12,
    -9, 8), (12,
    -8, 9)), 0x72, 0x22ec, 0, 0x4450795c74846a24cd26a18b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2186 : MoveTable := (.node moves1_part_2184 moves1_part_2185)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2187 : MoveTable := (.node moves1_part_2183 moves1_part_2186)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2188 : MoveTable := (.node moves1_part_2180 moves1_part_2187)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2189 : MoveTable := (.leaf (⟨7,
    10, (15, 0, 0), ((-9, 12, 8), (8, 12, -9), (12, 1, 12)), 0xc9, 0x2a63, 0,
    0x6ccae53c8b89e426192018608⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2190 : MoveTable := (.leaf (⟨8, 15, (2, 0, 0), ((9, -12, 8), (12, 1,
    -12), (8, 12,
    9)), 0xc6, 0x2959, 0, 0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2191 : MoveTable := (.node moves1_part_2189 moves1_part_2190)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2192 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9,
    8, 12), (12, 12, 1), (-8, 9, -12)), 0x87, 0x1a14c, 0, 0x7214093d869c08159db112465⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2193 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (8, -9, -12)), 0x2d, 0x1306c, 0,
    0x33d920214e84c243ae2d488a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2194 : MoveTable := (.node moves1_part_2192 moves1_part_2193)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2195 : MoveTable := (.node moves1_part_2191 moves1_part_2194)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2196 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9, -8, 12), (12,
    -12, 1), (-8, -9, -12)), 0x78, 0x13948, 0, 0x931e67290020670194496c567⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2197 : MoveTable := (.leaf (⟨6, 9, (2,
    0, 0), ((9, 8, 12), (-12, 12, 1), (8, 9, -12)), 0xd2, 0x1a868, 0,
    0x290e331f20921328d228b4eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2198 : MoveTable := (.node moves1_part_2196 moves1_part_2197)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2199 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, -12, 8), (8,
    -12, -9),
    (12, -1, 12)), 0x9c, 0x10665, 0, 0x511eb6966e90a278206148186⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2200 : MoveTable := (.leaf (⟨8, 9, (2, 0, 0), ((9,
    12, 8), (-12, 1, 12), (8, -12, 9)), 0xc6, 0x13305, 0, 0x61a4f501c80c0934c4a71ac4d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2201 : MoveTable := (.node moves1_part_2199 moves1_part_2200)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2202 : MoveTable := (.node moves1_part_2198 moves1_part_2201)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2203 : MoveTable := (.node moves1_part_2195 moves1_part_2202)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2204 : MoveTable := (.node moves1_part_2188 moves1_part_2203)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2205 : MoveTable := (.leaf (⟨9, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15,
    -8)), 0xb1, 0x2508b, 0, 0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2206 : MoveTable := (.leaf (⟨9, 16, (0, 2, 0), ((17, 0, 0),
    (0, -8, -15), (0, 15, -8)), 0x1b, 0x2c688, 0, 0x200e39ca30104c54358953dcb⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2207 : MoveTable := (.node moves1_part_2205 moves1_part_2206)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2209 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2210 : MoveTable := (.node moves1_part_2208 moves1_part_2209)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2211 : MoveTable := (.node moves1_part_2207 moves1_part_2210)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2214 : MoveTable := (.node moves1_part_2212 moves1_part_2213)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2217 : MoveTable := (.node moves1_part_2215 moves1_part_2216)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2218 : MoveTable := (.node moves1_part_2214 moves1_part_2217)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2219 : MoveTable := (.node moves1_part_2211 moves1_part_2218)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2222 : MoveTable := (.node moves1_part_2220 moves1_part_2221)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2224 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2225 : MoveTable := (.node moves1_part_2223 moves1_part_2224)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2226 : MoveTable := (.node moves1_part_2222 moves1_part_2225)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2227 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2229 : MoveTable := (.node moves1_part_2227 moves1_part_2228)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2232 : MoveTable := (.node moves1_part_2230 moves1_part_2231)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2233 : MoveTable := (.node moves1_part_2229 moves1_part_2232)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2234 : MoveTable := (.node moves1_part_2226 moves1_part_2233)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2235 : MoveTable := (.node moves1_part_2219 moves1_part_2234)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2236 : MoveTable := (.node moves1_part_2204 moves1_part_2235)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2237 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (18, -1, 6)), 0x8d, 0x21a13, 0x8a880417a4ad80d67730c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2238 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0),
    ((-1, 18, -6), (-6, -6, -17), (-18, 1, 6)), 0x27, 0xca83, 0x144044224bda51c0eb71988, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2239 : MoveTable := (.node moves1_part_2237 moves1_part_2238)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2240 : MoveTable := (.leaf (⟨7, 1, (18, 0, 0), ((-1, 6, 18), (18, 6,
    -1), (-6, 17, -6)), 0xd8, 0x1c350,
    0x1c602e240a46a820457b587, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2241 : MoveTable := (.leaf (⟨8, 5, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (18, 6,
    1)), 0xe4, 0x210ea, 0x8a788b1681215c0e3621c6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2242 : MoveTable := (.node moves1_part_2240 moves1_part_2241)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2243 : MoveTable := (.node moves1_part_2239 moves1_part_2242)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2244 : MoveTable := (.leaf (⟨7, 1, (18, 0, 0),
    ((-1, -6, 18), (18, -6, -1), (-6, -17, -6)), 0x8d, 0x23151, 0xce1a8298900b116083b58f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2245 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, 6, 18), (-6, -17,
    6), (18, -6, 1)), 0xe4, 0xd423,
    0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2246 : MoveTable := (.node moves1_part_2244 moves1_part_2245)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2247 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 18, -6), (6, -6,
    -17),
    (18, 1, 6)), 0xd8, 0xc615, 0x1442b5e91062059e03430ce, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2248 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1,
    -18, -6), (-6, 6, -17), (-18, -1, 6)), 0x72, 0x21685, 0x8a6952f088113ac704198e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2249 : MoveTable := (.node moves1_part_2247 moves1_part_2248)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2250 : MoveTable := (.node moves1_part_2246 moves1_part_2249)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2251 : MoveTable := (.node moves1_part_2243 moves1_part_2250)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2252 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((-17, 6, 6), (6, -1,
    18), (-6, -18, 1)), 0x4e,
    0xbb10, 0x87609c102c692c606435ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2253 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, 6, -6), (-6,
    -18,
    -1), (6, -1, -18)), 0x27, 0x108e9, 0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2254 : MoveTable := (.node moves1_part_2252 moves1_part_2253)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2255 : MoveTable := (.leaf (⟨0, 9, (10,
    0, 0), ((-17, -6, 6), (6, 1, 18), (-6, 18, 1)), 0xe4, 0x19115, 0xe41a40b70582818b1535e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2256 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (6, 1, -18)), 0x72, 0x22ec,
    0x87609c102c692c606435ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2257 : MoveTable := (.node moves1_part_2255 moves1_part_2256)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2258 : MoveTable := (.node moves1_part_2254 moves1_part_2257)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2259 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, 10, 6), (10,
    -6, -15), (-6, 15, -10)), 0xe1, 0x1888d, 0x20b09146644a968de83b802, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2260 : MoveTable := (.leaf (⟨7, 19, (5,
    0, 0), ((-15, -6, 10), (-10, 15, -6), (6, 10, 15)), 0x36, 0x18561, 0x20b628a1492267b503708e0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2261 : MoveTable := (.node moves1_part_2259 moves1_part_2260)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2262 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, 6, -10), (6,
    -10, -15), (10, 15, -6)), 0x39,
    0xa12b, 0x20f244ad01d280adcc1186a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2263 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, 10, 6), (-6,
    -15,
    10), (-10, -6, -15)), 0x2d, 0x11ac4, 0x2085122f3b8c362c49005a5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2264 : MoveTable := (.node moves1_part_2262 moves1_part_2263)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2265 : MoveTable := (.node moves1_part_2261 moves1_part_2264)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2266 : MoveTable := (.node moves1_part_2258 moves1_part_2265)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2267 : MoveTable := (.node moves1_part_2251 moves1_part_2266)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2268 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15, -10)), 0x1e,
    0x3a8c, 0x1702a591518247a1a313807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2269 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, -6, -10), (6,
    10,
    -15), (10, -15, -6)), 0x93, 0x11728, 0x1f04a0072b4917302b51862, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2270 : MoveTable := (.node moves1_part_2268 moves1_part_2269)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2271 : MoveTable := (.leaf (⟨7, 19,
    (5, 0, 0), ((-15, 6, 10), (-10, -15, -6), (6, -10, 15)), 0x63, 0x3362,
    0x170899242858a40ded008ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2272 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (-10,
    6, -15)), 0xd2, 0xa8c5, 0x11030cee8bd441258b285a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2273 : MoveTable := (.node moves1_part_2271 moves1_part_2272)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2274 : MoveTable := (.node moves1_part_2270 moves1_part_2273)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2275 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2277 : MoveTable := (.node moves1_part_2275 moves1_part_2276)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2280 : MoveTable := (.node moves1_part_2278 moves1_part_2279)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2281 : MoveTable := (.node moves1_part_2277 moves1_part_2280)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2282 : MoveTable := (.node moves1_part_2274 moves1_part_2281)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2284 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2285 : MoveTable := (.node moves1_part_2283 moves1_part_2284)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2287 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2288 : MoveTable := (.node moves1_part_2286 moves1_part_2287)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2289 : MoveTable := (.node moves1_part_2285 moves1_part_2288)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2290 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2292 : MoveTable := (.node moves1_part_2290 moves1_part_2291)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2295 : MoveTable := (.node moves1_part_2293 moves1_part_2294)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2296 : MoveTable := (.node moves1_part_2292 moves1_part_2295)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2297 : MoveTable := (.node moves1_part_2289 moves1_part_2296)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2298 : MoveTable := (.node moves1_part_2282 moves1_part_2297)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2299 : MoveTable := (.node moves1_part_2267 moves1_part_2298)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2300 : MoveTable := (.node moves1_part_2236 moves1_part_2299)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2301 : MoveTable := (.node moves1_part_2173 moves1_part_2300)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1,
    -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x795030442b53a0994d84688c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2303 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)),
    0, 0x13305, 0x1cb782216353019c8241945, 0x534011113092d0f638b31c4c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2304 : MoveTable := (.node moves1_part_2302 moves1_part_2303)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2305 : MoveTable := (.leaf (⟨7, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1,
    2)), 0, 0x13948, 0x1cb6452f801a120c473150a, 0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2307 : MoveTable := (.node moves1_part_2305 moves1_part_2306)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2308 : MoveTable := (.node moves1_part_2304 moves1_part_2307)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2310 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2311 : MoveTable := (.node moves1_part_2309 moves1_part_2310)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2314 : MoveTable := (.node moves1_part_2312 moves1_part_2313)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2315 : MoveTable := (.node moves1_part_2311 moves1_part_2314)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2316 : MoveTable := (.node moves1_part_2308 moves1_part_2315)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2319 : MoveTable := (.node moves1_part_2317 moves1_part_2318)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2322 : MoveTable := (.node moves1_part_2320 moves1_part_2321)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2323 : MoveTable := (.node moves1_part_2319 moves1_part_2322)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2325 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2326 : MoveTable := (.node moves1_part_2324 moves1_part_2325)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2329 : MoveTable := (.node moves1_part_2327 moves1_part_2328)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2330 : MoveTable := (.node moves1_part_2326 moves1_part_2329)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2331 : MoveTable := (.node moves1_part_2323 moves1_part_2330)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2332 : MoveTable := (.node moves1_part_2316 moves1_part_2331)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2335 : MoveTable := (.node moves1_part_2333 moves1_part_2334)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2337 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2338 : MoveTable := (.node moves1_part_2336 moves1_part_2337)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2339 : MoveTable := (.node moves1_part_2335 moves1_part_2338)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2341 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2342 : MoveTable := (.node moves1_part_2340 moves1_part_2341)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2343 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2345 : MoveTable := (.node moves1_part_2343 moves1_part_2344)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2346 : MoveTable := (.node moves1_part_2342 moves1_part_2345)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2347 : MoveTable := (.node moves1_part_2339 moves1_part_2346)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2350 : MoveTable := (.node moves1_part_2348 moves1_part_2349)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2353 : MoveTable := (.node moves1_part_2351 moves1_part_2352)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2354 : MoveTable := (.node moves1_part_2350 moves1_part_2353)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2355 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2356 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2357 : MoveTable := (.node moves1_part_2355 moves1_part_2356)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2358 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2360 : MoveTable := (.node moves1_part_2358 moves1_part_2359)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2361 : MoveTable := (.node moves1_part_2357 moves1_part_2360)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2362 : MoveTable := (.node moves1_part_2354 moves1_part_2361)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2363 : MoveTable := (.node moves1_part_2347 moves1_part_2362)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2364 : MoveTable := (.node moves1_part_2332 moves1_part_2363)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2365 : MoveTable := (.leaf (⟨3, 2, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x40c24114ea6c8c08b9697cd90⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)),
    0xc6, 0, 0x8661c0f1a545741115844d, 0x20d66124a089dc1541b393d0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2367 : MoveTable := (.node moves1_part_2365 moves1_part_2366)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2368 : MoveTable := (.leaf (⟨6, 3, (2,
    0, 0), ((3, 0, -4), (-4, 0, -3), (0, 5, 0)), 0x9c, 0, 0xe62bd615088e8362c40069,
    0x22026281271c04f92e2c6cdca⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4, -3,
    0)), 0x87, 0, 0xc44bca7530608c10e13561, 0x280495988309dd17cd9042a4d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2370 : MoveTable := (.node moves1_part_2368 moves1_part_2369)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2371 : MoveTable := (.node moves1_part_2367 moves1_part_2370)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x180e452d0973d8d894d098452⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)),
    0x27, 0, 0x2112840438c465a1ec525cd, 0x5a548118259c6501b9803bda4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2374 : MoveTable := (.node moves1_part_2372 moves1_part_2373)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2375 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2377 : MoveTable := (.node moves1_part_2375 moves1_part_2376)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2378 : MoveTable := (.node moves1_part_2374 moves1_part_2377)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2379 : MoveTable := (.node moves1_part_2371 moves1_part_2378)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2382 : MoveTable := (.node moves1_part_2380 moves1_part_2381)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2384 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2385 : MoveTable := (.node moves1_part_2383 moves1_part_2384)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2386 : MoveTable := (.node moves1_part_2382 moves1_part_2385)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2388 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2389 : MoveTable := (.node moves1_part_2387 moves1_part_2388)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2390 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2392 : MoveTable := (.node moves1_part_2390 moves1_part_2391)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2393 : MoveTable := (.node moves1_part_2389 moves1_part_2392)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2394 : MoveTable := (.node moves1_part_2386 moves1_part_2393)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2395 : MoveTable := (.node moves1_part_2379 moves1_part_2394)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2398 : MoveTable := (.node moves1_part_2396 moves1_part_2397)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2401 : MoveTable := (.node moves1_part_2399 moves1_part_2400)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2402 : MoveTable := (.node moves1_part_2398 moves1_part_2401)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2405 : MoveTable := (.node moves1_part_2403 moves1_part_2404)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2408 : MoveTable := (.node moves1_part_2406 moves1_part_2407)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2409 : MoveTable := (.node moves1_part_2405 moves1_part_2408)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2410 : MoveTable := (.node moves1_part_2402 moves1_part_2409)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2411 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2413 : MoveTable := (.node moves1_part_2411 moves1_part_2412)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2416 : MoveTable := (.node moves1_part_2414 moves1_part_2415)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2417 : MoveTable := (.node moves1_part_2413 moves1_part_2416)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2420 : MoveTable := (.node moves1_part_2418 moves1_part_2419)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2423 : MoveTable := (.node moves1_part_2421 moves1_part_2422)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2424 : MoveTable := (.node moves1_part_2420 moves1_part_2423)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2425 : MoveTable := (.node moves1_part_2417 moves1_part_2424)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2426 : MoveTable := (.node moves1_part_2410 moves1_part_2425)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2427 : MoveTable := (.node moves1_part_2395 moves1_part_2426)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2428 : MoveTable := (.node moves1_part_2364 moves1_part_2427)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2429 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4, 0xa12b, 0,
    0x6ad8312a7193820214c783d28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2430 : MoveTable := (.leaf (⟨4, 2, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (8, 0,
    -15)), 0x93, 0x3a8c, 0, 0x51ded44c3260e05238c902c51⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2431 : MoveTable := (.node moves1_part_2429 moves1_part_2430)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2432 : MoveTable := (.leaf (⟨0, 1, (8, 0, 0), ((15,
    0, -8), (0, 17, 0), (8, 0, 15)), 0x93, 0x3a8c, 0, 0x8c0cb7018923c5368d4141e45⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2433 : MoveTable := (.leaf (⟨10,
    2, (8, 0, 0), ((15, -8, 0), (0, 0, 17), (-8, -15, 0)), 0xd2, 0x1832a, 0,
    0xc9137b54728e0c5a62e11006⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2434 : MoveTable := (.node moves1_part_2432 moves1_part_2433)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2435 : MoveTable := (.node moves1_part_2431 moves1_part_2434)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2436 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 12, 12), (12, -9,
    8), (-12, -8, 9)), 0x72, 0x19942, 0, 0x996470344c490ca43d6e88603⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2437 : MoveTable := (.leaf (⟨10, 7, (16, 0,
    0), ((-1, -12, 12), (12, -9, -8), (12, 8, 9)), 0x72, 0x8ae2, 0,
    0x8488608daf12d009aa293b8ac⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2438 : MoveTable := (.node moves1_part_2436 moves1_part_2437)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2439 : MoveTable := (.leaf (⟨2, 7, (16, 0, 0), ((-1, 12, -12), (12,
    -8,
    -9), (12, 9, 8)), 0x4e, 0x1754, 0, 0x185ed940c41216089e655312e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2440 : MoveTable := (.leaf (⟨5, 6, (1, 0, 0),
    ((1, -12, -12), (-12, 8, -9), (12, 9, -8)), 0x4e, 0x10665, 0,
    0x2bcee8820248c2a3348c9ae48⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2441 : MoveTable := (.node moves1_part_2439 moves1_part_2440)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2442 : MoveTable := (.node moves1_part_2438 moves1_part_2441)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2443 : MoveTable := (.node moves1_part_2435 moves1_part_2442)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2444 : MoveTable := (.leaf (⟨11, 11, (2, 0, 0), ((9, -12,
    -8), (-8, -12, 9), (12, 1, 12)), 0x9c, 0x18ab, 0, 0x8b0925c0aa699c399d01101e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2445 : MoveTable := (.leaf (⟨7,
    12, (2, 0, 0), ((9, -12, 8), (8, 12, 9), (-12, -1, 12)), 0x9c, 0x13948, 0,
    0x4cc488bc720b88d040cb3954c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2446 : MoveTable := (.node moves1_part_2444 moves1_part_2445)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2447 : MoveTable := (.leaf (⟨7, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1),
    (-8, 9, -12)), 0x87, 0x1a14c, 0, 0x7214093d869c08159db112465⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2448 : MoveTable := (.leaf (⟨10, 10, (2, 0, 0),
    ((9, -8, 12), (-8, 9, 12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x2b5d32296f944471a60c41820⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2449 : MoveTable := (.node moves1_part_2447 moves1_part_2448)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2450 : MoveTable := (.node moves1_part_2446 moves1_part_2449)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2451 : MoveTable := (.leaf (⟨9, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2,
    0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2452 : MoveTable := (.leaf (⟨9, 13, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (12, -12, -1)), 0xb4, 0xb82a, 0, 0x1a12c135d02823231d619bc8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2453 : MoveTable := (.node moves1_part_2451 moves1_part_2452)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2454 : MoveTable := (.leaf (⟨4, 14,
    (15, 0, 0), ((-9, -12, 8), (-12, 1, -12), (8, -12, -9)), 0xc6, 0x14e5, 0,
    0x59da96062f99a0392802411c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2455 : MoveTable := (.leaf (⟨9, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12,
    -1, -12)), 0xc9, 0x1a14c, 0, 0x88df248a682342e530e532c10⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2456 : MoveTable := (.node moves1_part_2454 moves1_part_2455)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2457 : MoveTable := (.node moves1_part_2453 moves1_part_2456)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2458 : MoveTable := (.node moves1_part_2450 moves1_part_2457)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2459 : MoveTable := (.node moves1_part_2443 moves1_part_2458)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2460 : MoveTable := (.leaf (⟨8, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2461 : MoveTable := (.leaf (⟨9, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    -15), (0, -15,
    8)), 0x4e, 0x25650, 0, 0x284c2639af180e44c6685c24a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2462 : MoveTable := (.node moves1_part_2460 moves1_part_2461)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2464 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2465 : MoveTable := (.node moves1_part_2463 moves1_part_2464)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2466 : MoveTable := (.node moves1_part_2462 moves1_part_2465)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2469 : MoveTable := (.node moves1_part_2467 moves1_part_2468)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2472 : MoveTable := (.node moves1_part_2470 moves1_part_2471)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2473 : MoveTable := (.node moves1_part_2469 moves1_part_2472)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2474 : MoveTable := (.node moves1_part_2466 moves1_part_2473)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2476 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2477 : MoveTable := (.node moves1_part_2475 moves1_part_2476)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2480 : MoveTable := (.node moves1_part_2478 moves1_part_2479)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2481 : MoveTable := (.node moves1_part_2477 moves1_part_2480)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2484 : MoveTable := (.node moves1_part_2482 moves1_part_2483)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2487 : MoveTable := (.node moves1_part_2485 moves1_part_2486)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2488 : MoveTable := (.node moves1_part_2484 moves1_part_2487)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2489 : MoveTable := (.node moves1_part_2481 moves1_part_2488)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2490 : MoveTable := (.node moves1_part_2474 moves1_part_2489)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2491 : MoveTable := (.node moves1_part_2459 moves1_part_2490)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2492 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)), 0xe4,
    0x23a42, 0xce884035a889809056bcec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2493 : MoveTable := (.leaf (⟨7, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17), (-18, 1, 6)), 0x27, 0xca83, 0x144044224bda51c0eb71988, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2494 : MoveTable := (.node moves1_part_2492 moves1_part_2493)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2495 : MoveTable := (.leaf (⟨4, 2, (18,
    0, 0), ((-1, 6, 18), (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0x1a70a2261a84e830045a5e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2496 : MoveTable := (.leaf (⟨9, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3,
    0x8868cd078580744e24a965, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2497 : MoveTable := (.node moves1_part_2495 moves1_part_2496)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2498 : MoveTable := (.node moves1_part_2494 moves1_part_2497)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2499 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, 6, -18), (-18,
    6, 1), (-6, -17, -6)), 0xd8, 0x2b10a, 0xef1ac488140a09229331ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2500 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0),
    ((1, 6, 18), (18, -6, 1), (6, 17, -6)), 0x8d, 0x56a1, 0x104601e1341a3389d12a969, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2501 : MoveTable := (.node moves1_part_2499 moves1_part_2500)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2502 : MoveTable := (.leaf (⟨9, 6, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (-6, 6, 17)), 0xb1, 0x429d,
    0x1253b98d1822279a015a08a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2503 : MoveTable := (.leaf (⟨9, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18,
    -1, 6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2504 : MoveTable := (.node moves1_part_2502 moves1_part_2503)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2505 : MoveTable := (.node moves1_part_2501 moves1_part_2504)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2506 : MoveTable := (.node moves1_part_2498 moves1_part_2505)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2507 : MoveTable := (.leaf (⟨5, 9,
    (10, 0, 0), ((-17, 6, 6), (6, 18, -1), (-6, 1, -18)), 0x72, 0x19942, 0xe4701831242b2c2266a14f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2508 : MoveTable := (.leaf (⟨2, 8, (9, 0, 0), ((17, -6, 6), (-6, -18,
    -1), (-6, 1, 18)), 0x8d, 0x13a21,
    0xa603c6d40542890f062d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2509 : MoveTable := (.node moves1_part_2507 moves1_part_2508)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2510 : MoveTable := (.leaf (⟨10, 8, (9, 0, 0), ((17, 6, -6), (-6, -1,
    -18),
    (-6, 18, 1)), 0xb1, 0x1a14c, 0xc51a00a789a189c905b1c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2511 : MoveTable := (.leaf (⟨6, 10, (10, 0, 0), ((-17,
    -6, -6), (-6, -1, 18), (6, -18, 1)), 0x4e, 0x10665, 0xe4701831242b2c2266a14f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2512 : MoveTable := (.node moves1_part_2510 moves1_part_2511)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2513 : MoveTable := (.node moves1_part_2509 moves1_part_2512)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2514 : MoveTable := (.leaf (⟨5, 16, (14, 0, 0), ((15, 10, 6), (-10, 6,
    15), (6, -15, 10)), 0x1e, 0x3855,
    0x20c11da55c4ce5010f22461, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2515 : MoveTable := (.leaf (⟨7, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15),
    (-10, 15, -6)), 0x6c, 0xa760, 0x20f424e0696246396150cc2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2516 : MoveTable := (.node moves1_part_2514 moves1_part_2515)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2517 : MoveTable := (.leaf (⟨3, 14, (14, 0,
    0), ((15, -6, 10), (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0x22e2c08c01909129ed09c6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2518 : MoveTable := (.leaf (⟨4, 17, (14, 0, 0), ((15, -10, -6), (6,
    15, -10), (10, 6, 15)), 0x2d, 0x11ac4,
    0x2085122f3b8c362c49005a5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2519 : MoveTable := (.node moves1_part_2517 moves1_part_2518)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2520 : MoveTable := (.node moves1_part_2516 moves1_part_2519)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2521 : MoveTable := (.node moves1_part_2513 moves1_part_2520)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2522 : MoveTable := (.node moves1_part_2506 moves1_part_2521)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2523 : MoveTable := (.leaf (⟨10, 19, (14, 0, 0),
    ((15, -10, 6), (10, 6, -15), (-6, -15, -10)), 0x1e, 0x3a8c, 0x1702a591518247a1a313807, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2524 : MoveTable := (.leaf (⟨7, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6), (-6, -10, 15)), 0x36, 0x1832a,
    0x1906ac463b8b15200f49023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2525 : MoveTable := (.node moves1_part_2523 moves1_part_2524)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2526 : MoveTable := (.leaf (⟨8, 14, (5, 0, 0), ((-15, 6, 10), (6, -10,
    15), (-10, -15, -6)), 0x93, 0xa12b, 0x1d18158430128509af08ceb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2527 : MoveTable := (.leaf (⟨2, 17, (5, 0, 0),
    ((-15, -10, 6), (-6, 15, 10), (-10, 6, -15)), 0xd2, 0xa8c5, 0x11030cee8bd441258b285a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2528 : MoveTable := (.node moves1_part_2526 moves1_part_2527)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2529 : MoveTable := (.node moves1_part_2525 moves1_part_2528)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2532 : MoveTable := (.node moves1_part_2530 moves1_part_2531)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2533 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2535 : MoveTable := (.node moves1_part_2533 moves1_part_2534)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2536 : MoveTable := (.node moves1_part_2532 moves1_part_2535)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2537 : MoveTable := (.node moves1_part_2529 moves1_part_2536)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2539 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2540 : MoveTable := (.node moves1_part_2538 moves1_part_2539)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2543 : MoveTable := (.node moves1_part_2541 moves1_part_2542)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2544 : MoveTable := (.node moves1_part_2540 moves1_part_2543)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2547 : MoveTable := (.node moves1_part_2545 moves1_part_2546)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2548 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2550 : MoveTable := (.node moves1_part_2548 moves1_part_2549)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2551 : MoveTable := (.node moves1_part_2547 moves1_part_2550)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2552 : MoveTable := (.node moves1_part_2544 moves1_part_2551)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2553 : MoveTable := (.node moves1_part_2537 moves1_part_2552)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2554 : MoveTable := (.node moves1_part_2522 moves1_part_2553)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2555 : MoveTable := (.node moves1_part_2491 moves1_part_2554)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2556 : MoveTable := (.node moves1_part_2428 moves1_part_2555)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2557 : MoveTable := (.node moves1_part_2301 moves1_part_2556)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0,
    0x10665, 0x10d0ac714be0a28806638e4, 0x91d061308b4cdaa7ba2180065⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2559 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0),
    ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0x43c65081718292e6b0d23cc44⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2560 : MoveTable := (.node moves1_part_2558 moves1_part_2559)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2),
    (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9, 0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2562 : MoveTable := (.leaf (⟨2,
    3, (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x282d48a04449eb194cc3ba33⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2563 : MoveTable := (.node moves1_part_2561 moves1_part_2562)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2564 : MoveTable := (.node moves1_part_2560 moves1_part_2563)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2567 : MoveTable := (.node moves1_part_2565 moves1_part_2566)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2570 : MoveTable := (.node moves1_part_2568 moves1_part_2569)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2571 : MoveTable := (.node moves1_part_2567 moves1_part_2570)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2572 : MoveTable := (.node moves1_part_2564 moves1_part_2571)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2574 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2575 : MoveTable := (.node moves1_part_2573 moves1_part_2574)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2576 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2578 : MoveTable := (.node moves1_part_2576 moves1_part_2577)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2579 : MoveTable := (.node moves1_part_2575 moves1_part_2578)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2582 : MoveTable := (.node moves1_part_2580 moves1_part_2581)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2585 : MoveTable := (.node moves1_part_2583 moves1_part_2584)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2586 : MoveTable := (.node moves1_part_2582 moves1_part_2585)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2587 : MoveTable := (.node moves1_part_2579 moves1_part_2586)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2588 : MoveTable := (.node moves1_part_2572 moves1_part_2587)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2591 : MoveTable := (.node moves1_part_2589 moves1_part_2590)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2592 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2594 : MoveTable := (.node moves1_part_2592 moves1_part_2593)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2595 : MoveTable := (.node moves1_part_2591 moves1_part_2594)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2598 : MoveTable := (.node moves1_part_2596 moves1_part_2597)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2601 : MoveTable := (.node moves1_part_2599 moves1_part_2600)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2602 : MoveTable := (.node moves1_part_2598 moves1_part_2601)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2603 : MoveTable := (.node moves1_part_2595 moves1_part_2602)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2606 : MoveTable := (.node moves1_part_2604 moves1_part_2605)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2609 : MoveTable := (.node moves1_part_2607 moves1_part_2608)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2610 : MoveTable := (.node moves1_part_2606 moves1_part_2609)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2611 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2613 : MoveTable := (.node moves1_part_2611 moves1_part_2612)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2616 : MoveTable := (.node moves1_part_2614 moves1_part_2615)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2617 : MoveTable := (.node moves1_part_2613 moves1_part_2616)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2618 : MoveTable := (.node moves1_part_2610 moves1_part_2617)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2619 : MoveTable := (.node moves1_part_2603 moves1_part_2618)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2620 : MoveTable := (.node moves1_part_2588 moves1_part_2619)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0), ((-3, -4, 0), (0, 0,
    5), (4, -3, 0)), 0x2d, 0, 0xa71816d2190e4be1113141, 0x514e220c28934067452b9be0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2622 : MoveTable := (.leaf (⟨9,
    3, (3, 0, 0), ((-3, 0, -4), (4, 0, -3), (0, 5, 0)), 0x36, 0, 0xe67104a0ade5645b048c08,
    0x305043a40578a0353a6d64572⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2623 : MoveTable := (.node moves1_part_2621 moves1_part_2622)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4,
    0, -3)), 0x93, 0, 0x862a923780ec8a20e6882b, 0x32c64015220b8f1621f29b60a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2625 : MoveTable := (.leaf (⟨7, 3, (3,
    0, 0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0x90c8494e010df06c5d252e6c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2626 : MoveTable := (.node moves1_part_2624 moves1_part_2625)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2627 : MoveTable := (.node moves1_part_2623 moves1_part_2626)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0, 0), (0, 4,
    -3), (0, 3, 4)), 0x1b, 0, 0x23001ca2098835bd0c4a9ae, 0x308a14ad0a9ca3061c6d7100f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x21120c26288074316f729a9,
    0x4a16a314418c27203dc41b587⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2630 : MoveTable := (.node moves1_part_2628 moves1_part_2629)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2633 : MoveTable := (.node moves1_part_2631 moves1_part_2632)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2634 : MoveTable := (.node moves1_part_2630 moves1_part_2633)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2635 : MoveTable := (.node moves1_part_2627 moves1_part_2634)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2638 : MoveTable := (.node moves1_part_2636 moves1_part_2637)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2640 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2641 : MoveTable := (.node moves1_part_2639 moves1_part_2640)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2642 : MoveTable := (.node moves1_part_2638 moves1_part_2641)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2643 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2645 : MoveTable := (.node moves1_part_2643 moves1_part_2644)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2648 : MoveTable := (.node moves1_part_2646 moves1_part_2647)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2649 : MoveTable := (.node moves1_part_2645 moves1_part_2648)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2650 : MoveTable := (.node moves1_part_2642 moves1_part_2649)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2651 : MoveTable := (.node moves1_part_2635 moves1_part_2650)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2654 : MoveTable := (.node moves1_part_2652 moves1_part_2653)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2656 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2657 : MoveTable := (.node moves1_part_2655 moves1_part_2656)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2658 : MoveTable := (.node moves1_part_2654 moves1_part_2657)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2659 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2661 : MoveTable := (.node moves1_part_2659 moves1_part_2660)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2664 : MoveTable := (.node moves1_part_2662 moves1_part_2663)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2665 : MoveTable := (.node moves1_part_2661 moves1_part_2664)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2666 : MoveTable := (.node moves1_part_2658 moves1_part_2665)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2669 : MoveTable := (.node moves1_part_2667 moves1_part_2668)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2671 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2672 : MoveTable := (.node moves1_part_2670 moves1_part_2671)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2673 : MoveTable := (.node moves1_part_2669 moves1_part_2672)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2674 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2676 : MoveTable := (.node moves1_part_2674 moves1_part_2675)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2679 : MoveTable := (.node moves1_part_2677 moves1_part_2678)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2680 : MoveTable := (.node moves1_part_2676 moves1_part_2679)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2681 : MoveTable := (.node moves1_part_2673 moves1_part_2680)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2682 : MoveTable := (.node moves1_part_2666 moves1_part_2681)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2683 : MoveTable := (.node moves1_part_2651 moves1_part_2682)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2684 : MoveTable := (.node moves1_part_2620 moves1_part_2683)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2685 : MoveTable := (.leaf (⟨10, 0, (9, 0, 0), ((-15,
    -8, 0), (-8, 15, 0), (0, 0, 17)), 0xe1, 0x11163, 0, 0x8aa621ad8d74801290e67c109⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2686 : MoveTable := (.leaf (⟨3,
    1, (9, 0, 0), ((-15, 0, -8), (0, 17, 0), (-8, 0, 15)), 0xc6, 0x3855, 0,
    0x59a114b00e989e42c8e80a86d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2687 : MoveTable := (.node moves1_part_2685 moves1_part_2686)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2688 : MoveTable := (.leaf (⟨9, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15),
    (0, 17, 0)), 0xc9, 0xaa1c, 0, 0x848a9791c83b4d16016250e61⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2689 : MoveTable := (.leaf (⟨7, 0, (9, 0, 0), ((-15,
    8, 0), (-8, -15, 0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x1b16d8cd42005d2425f0398a4⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2690 : MoveTable := (.node moves1_part_2688 moves1_part_2689)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2691 : MoveTable := (.node moves1_part_2687 moves1_part_2690)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2692 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x78da1348905880854d3171d85⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2693 : MoveTable := (.leaf (⟨8, 6, (1, 0, 0), ((1, 12, -12), (-12, -8,
    -9), (12,
    -9, -8)), 0xe4, 0x2a63, 0, 0x8c00229dee0a9239226b230cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2694 : MoveTable := (.node moves1_part_2692 moves1_part_2693)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2695 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0),
    ((1, -12, 12), (-12, 8, 9), (12, 9, 8)), 0x1b, 0x270d, 0, 0x1021173ce51a541699845cd12⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2696 : MoveTable := (.leaf (⟨9, 5, (16, 0, 0), ((-1, 12, 12), (-12,
    -9, 8), (12, -8, 9)), 0x8d, 0x1942c, 0,
    0x3c8b3609a0518891c03172de8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2697 : MoveTable := (.node moves1_part_2695 moves1_part_2696)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2698 : MoveTable := (.node moves1_part_2694 moves1_part_2697)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2699 : MoveTable := (.node moves1_part_2691 moves1_part_2698)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2700 : MoveTable := (.leaf (⟨10, 8, (15, 0, 0), ((-9, 12,
    8), (12, 1, 12), (8, 12, -9)), 0xc6, 0xb82a, 0, 0x838f34c82b615e088d42311a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2701 : MoveTable := (.leaf (⟨3, 11,
    (2, 0, 0), ((9, -12, 8), (-8, -12, -9), (12, 1, -12)), 0x63, 0x8953, 0,
    0x540ab930913346e3cc280092f⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2702 : MoveTable := (.node moves1_part_2700 moves1_part_2701)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2703 : MoveTable := (.leaf (⟨9, 11, (2, 0, 0), ((9, -8, -12), (-8, 9,
    -12),
    (12, 12, 1)), 0xb4, 0x851d, 0, 0x82d45646446b8c340a6f3a420⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2704 : MoveTable := (.leaf (⟨4, 13, (2, 0, 0), ((9,
    -8, 12), (8, -9, -12), (12, 12, -1)), 0x4b, 0x1942c, 0, 0x139b01a50c8c8a022a6f584c7⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2705 : MoveTable := (.node moves1_part_2703 moves1_part_2704)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2706 : MoveTable := (.node moves1_part_2702 moves1_part_2705)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2707 : MoveTable := (.leaf (⟨5, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2,
    0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2708 : MoveTable := (.leaf (⟨1, 15, (15, 0, 0), ((-9, -8, -12), (-12,
    12, 1), (-8, -9, 12)), 0x78, 0x2a63, 0, 0x321510426d3898f1956474829⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2709 : MoveTable := (.node moves1_part_2707 moves1_part_2708)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2710 : MoveTable := (.leaf (⟨7, 11,
    (2, 0, 0), ((9, 12, -8), (-8, 12, 9), (12, -1, 12)), 0xc9, 0x86ac, 0,
    0x5960a8919270da67a44040667⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2711 : MoveTable := (.leaf (⟨4, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12, 9), (-12,
    1, 12)), 0x36, 0x1754, 0, 0x911915160b1b8cd4bc020a0f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2712 : MoveTable := (.node moves1_part_2710 moves1_part_2711)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2713 : MoveTable := (.node moves1_part_2709 moves1_part_2712)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2714 : MoveTable := (.node moves1_part_2706 moves1_part_2713)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2715 : MoveTable := (.node moves1_part_2699 moves1_part_2714)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2716 : MoveTable := (.leaf (⟨11, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1, 0x2508b, 0,
    0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2717 : MoveTable := (.leaf (⟨10, 17, (0, 8, 0), ((17, 0, 0), (0, 15,
    -8), (0, -8,
    -15)), 0x27, 0x254c1, 0, 0x88a673d8d010674422a4ca6b⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2718 : MoveTable := (.node moves1_part_2716 moves1_part_2717)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2720 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2721 : MoveTable := (.node moves1_part_2719 moves1_part_2720)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2722 : MoveTable := (.node moves1_part_2718 moves1_part_2721)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2725 : MoveTable := (.node moves1_part_2723 moves1_part_2724)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2728 : MoveTable := (.node moves1_part_2726 moves1_part_2727)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2729 : MoveTable := (.node moves1_part_2725 moves1_part_2728)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2730 : MoveTable := (.node moves1_part_2722 moves1_part_2729)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2732 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2733 : MoveTable := (.node moves1_part_2731 moves1_part_2732)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2736 : MoveTable := (.node moves1_part_2734 moves1_part_2735)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2737 : MoveTable := (.node moves1_part_2733 moves1_part_2736)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2740 : MoveTable := (.node moves1_part_2738 moves1_part_2739)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2743 : MoveTable := (.node moves1_part_2741 moves1_part_2742)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2744 : MoveTable := (.node moves1_part_2740 moves1_part_2743)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2745 : MoveTable := (.node moves1_part_2737 moves1_part_2744)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2746 : MoveTable := (.node moves1_part_2730 moves1_part_2745)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2747 : MoveTable := (.node moves1_part_2715 moves1_part_2746)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2748 : MoveTable := (.leaf (⟨4, 6, (1, 0, 0), ((1, -18, -6), (18, -1,
    6), (-6, -6, 17)), 0x1b,
    0x20a99, 0xa988860634ee805e65208b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2749 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -18, 6), (-18, 1,
    6),
    (-6, -6, -17)), 0xe4, 0x1d811, 0x1e7140605a9050c489619cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2750 : MoveTable := (.node moves1_part_2748 moves1_part_2749)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2751 : MoveTable := (.leaf (⟨7, 0, (1, 0,
    0), ((1, -6, -18), (-18, -6, 1), (-6, 17, -6)), 0x8d, 0x1d508, 0x1e702a051206b8a424731a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2752 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6, -17, -6)), 0x27, 0x2b460,
    0xef500b0409634c48173586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2753 : MoveTable := (.node moves1_part_2751 moves1_part_2752)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2754 : MoveTable := (.node moves1_part_2750 moves1_part_2753)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2755 : MoveTable := (.leaf (⟨10, 4, (18, 0, 0), ((-1, -6, 18), (-6,
    -17, -6), (18, -6, -1)), 0x4e, 0x2a318, 0xab1200c8102e19a2a3bd2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2756 : MoveTable := (.leaf (⟨3, 0, (1, 0,
    0), ((1, 6, 18), (-18, 6, -1), (-6, -17, 6)), 0x72, 0x1d062, 0x1e758d022c140205313358e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2757 : MoveTable := (.node moves1_part_2755 moves1_part_2756)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2758 : MoveTable := (.leaf (⟨1, 3, (18, 0, 0), ((-1, -18, 6), (6, -6,
    -17), (-18, -1, -6)), 0x72, 0xd0d4,
    0x1863ad2f106036962072888, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2759 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18, 1,
    -6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2760 : MoveTable := (.node moves1_part_2758 moves1_part_2759)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2761 : MoveTable := (.node moves1_part_2757 moves1_part_2760)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2762 : MoveTable := (.node moves1_part_2754 moves1_part_2761)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2763 : MoveTable := (.leaf (⟨9, 10,
    (9, 0, 0), ((17, -6, -6), (6, -1, 18), (-6, -18, 1)), 0xb1, 0x10b0b, 0xe4585221b00e346057a90d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2764 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((-17, 6, -6), (6, 18,
    1), (-6, 1, 18)), 0xd8, 0xb82a,
    0x870386c48961814d16a90f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2765 : MoveTable := (.node moves1_part_2763 moves1_part_2764)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2766 : MoveTable := (.leaf (⟨8, 9, (10, 0, 0), ((-17, -6, 6), (6, -18,
    -1),
    (-6, -1, -18)), 0x27, 0xb544, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2767 : MoveTable := (.leaf (⟨4, 8, (10, 0, 0), ((-17,
    -6, -6), (6, 1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0xa640d4013c2d3c6045b989, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2768 : MoveTable := (.node moves1_part_2766 moves1_part_2767)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2769 : MoveTable := (.node moves1_part_2765 moves1_part_2768)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2770 : MoveTable := (.leaf (⟨10, 13, (5, 0, 0), ((-15, -10, -6), (-6,
    15, -10), (10, -6, -15)), 0x2d,
    0xaa1c, 0x22919de6740ab4054d23040, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2771 : MoveTable := (.leaf (⟨10, 12, (5, 0, 0), ((-15, -6, 10), (-10,
    15,
    -6), (-6, -10, -15)), 0x63, 0x1832a, 0x22a6ac824160773123784c0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2772 : MoveTable := (.node moves1_part_2770 moves1_part_2771)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2773 : MoveTable := (.leaf (⟨3, 12,
    (5, 0, 0), ((-15, 6, -10), (-10, -15, 6), (-6, 10, 15)), 0xc9, 0x18561,
    0x22a3c0a81116d1a58e0182f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2774 : MoveTable := (.leaf (⟨3, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6, 15,
    -10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2775 : MoveTable := (.node moves1_part_2773 moves1_part_2774)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2776 : MoveTable := (.node moves1_part_2772 moves1_part_2775)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2777 : MoveTable := (.node moves1_part_2769 moves1_part_2776)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2778 : MoveTable := (.node moves1_part_2762 moves1_part_2777)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2779 : MoveTable := (.leaf (⟨2, 13, (14, 0, 0), ((15, -10, 6), (6, 15,
    10), (-10, -6, 15)), 0xd2, 0x1181d,
    0x1312add0798675350103044, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2780 : MoveTable := (.leaf (⟨4, 13, (14, 0, 0), ((15, 6, 10), (6, 10,
    -15), (-10,
    15, 6)), 0x39, 0x11163, 0x1317b8653acd04282d61002, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2781 : MoveTable := (.node moves1_part_2779 moves1_part_2780)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2782 : MoveTable := (.leaf (⟨6, 16, (14, 0, 0),
    ((15, -6, -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0x190895c73096d7810a18489, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2783 : MoveTable := (.leaf (⟨9, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15), (6, -15, -10)), 0x4b, 0x1888d,
    0x190388ad8adc6029e820d21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2784 : MoveTable := (.node moves1_part_2782 moves1_part_2783)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2785 : MoveTable := (.node moves1_part_2781 moves1_part_2784)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2788 : MoveTable := (.node moves1_part_2786 moves1_part_2787)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2791 : MoveTable := (.node moves1_part_2789 moves1_part_2790)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2792 : MoveTable := (.node moves1_part_2788 moves1_part_2791)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2793 : MoveTable := (.node moves1_part_2785 moves1_part_2792)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2794 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2795 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2796 : MoveTable := (.node moves1_part_2794 moves1_part_2795)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2797 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2799 : MoveTable := (.node moves1_part_2797 moves1_part_2798)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2800 : MoveTable := (.node moves1_part_2796 moves1_part_2799)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2803 : MoveTable := (.node moves1_part_2801 moves1_part_2802)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2806 : MoveTable := (.node moves1_part_2804 moves1_part_2805)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2807 : MoveTable := (.node moves1_part_2803 moves1_part_2806)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2808 : MoveTable := (.node moves1_part_2800 moves1_part_2807)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2809 : MoveTable := (.node moves1_part_2793 moves1_part_2808)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2810 : MoveTable := (.node moves1_part_2778 moves1_part_2809)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2811 : MoveTable := (.node moves1_part_2747 moves1_part_2810)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2812 : MoveTable := (.node moves1_part_2684 moves1_part_2811)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2, 1, -2)), 0, 0x86ac, 0x12c1287043a2b204076bcc5, 0x719271ccaa4322b849a078444⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2814 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115,
    0x14f60a20439b0098a359127, 0x43c65081718292e6b0d23cc44⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2815 : MoveTable := (.node moves1_part_2813 moves1_part_2814)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0),
    ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x62b7a0a38254e31da261253⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1, 2, 2), (-2, 2, -1),
    (-2, -1, 2)),
    0, 0x8953, 0x12c5c5c880d4238024299ed, 0x3a4ce516635c5882082f03650⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2818 : MoveTable := (.node moves1_part_2816 moves1_part_2817)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2819 : MoveTable := (.node moves1_part_2815 moves1_part_2818)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2822 : MoveTable := (.node moves1_part_2820 moves1_part_2821)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2825 : MoveTable := (.node moves1_part_2823 moves1_part_2824)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2826 : MoveTable := (.node moves1_part_2822 moves1_part_2825)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2827 : MoveTable := (.node moves1_part_2819 moves1_part_2826)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2830 : MoveTable := (.node moves1_part_2828 moves1_part_2829)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2833 : MoveTable := (.node moves1_part_2831 moves1_part_2832)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2834 : MoveTable := (.node moves1_part_2830 moves1_part_2833)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2836 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2837 : MoveTable := (.node moves1_part_2835 moves1_part_2836)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2840 : MoveTable := (.node moves1_part_2838 moves1_part_2839)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2841 : MoveTable := (.node moves1_part_2837 moves1_part_2840)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2842 : MoveTable := (.node moves1_part_2834 moves1_part_2841)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2843 : MoveTable := (.node moves1_part_2827 moves1_part_2842)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2846 : MoveTable := (.node moves1_part_2844 moves1_part_2845)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2848 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2849 : MoveTable := (.node moves1_part_2847 moves1_part_2848)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2850 : MoveTable := (.node moves1_part_2846 moves1_part_2849)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2852 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2853 : MoveTable := (.node moves1_part_2851 moves1_part_2852)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2854 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2856 : MoveTable := (.node moves1_part_2854 moves1_part_2855)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2857 : MoveTable := (.node moves1_part_2853 moves1_part_2856)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2858 : MoveTable := (.node moves1_part_2850 moves1_part_2857)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2861 : MoveTable := (.node moves1_part_2859 moves1_part_2860)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2864 : MoveTable := (.node moves1_part_2862 moves1_part_2863)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2865 : MoveTable := (.node moves1_part_2861 moves1_part_2864)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2866 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2867 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2868 : MoveTable := (.node moves1_part_2866 moves1_part_2867)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2869 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2871 : MoveTable := (.node moves1_part_2869 moves1_part_2870)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2872 : MoveTable := (.node moves1_part_2868 moves1_part_2871)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2873 : MoveTable := (.node moves1_part_2865 moves1_part_2872)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2874 : MoveTable := (.node moves1_part_2858 moves1_part_2873)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2875 : MoveTable := (.node moves1_part_2843 moves1_part_2874)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2876 : MoveTable := (.leaf (⟨2, 0, (2, 0,
    0), ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x500473046b64ca483d286c5d2⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)),
    0xc9, 0, 0x8549c2d131065c5507006f, 0x9963028e2616644b60e7c911⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2878 : MoveTable := (.node moves1_part_2876 moves1_part_2877)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2879 : MoveTable := (.leaf (⟨11, 3, (2,
    0, 0), ((3, 0, -4), (-4, 0, -3), (0, 5, 0)), 0x9c, 0, 0xe62bd615088e8362c40069,
    0x22026281271c04f92e2c6cdca⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3,
    0)), 0x78, 0, 0xa7720c46ac038c1e90a982, 0x11caa40464301b2641f35a62e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2881 : MoveTable := (.node moves1_part_2879 moves1_part_2880)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2882 : MoveTable := (.node moves1_part_2878 moves1_part_2881)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x180e452d0973d8d894d098452⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)),
    0x1b, 0, 0x2303002438865729a94316f, 0x5a92800c87731ed34e222ca01⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2885 : MoveTable := (.node moves1_part_2883 moves1_part_2884)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2886 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2888 : MoveTable := (.node moves1_part_2886 moves1_part_2887)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2889 : MoveTable := (.node moves1_part_2885 moves1_part_2888)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2890 : MoveTable := (.node moves1_part_2882 moves1_part_2889)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2893 : MoveTable := (.node moves1_part_2891 moves1_part_2892)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2895 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2896 : MoveTable := (.node moves1_part_2894 moves1_part_2895)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2897 : MoveTable := (.node moves1_part_2893 moves1_part_2896)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2899 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2900 : MoveTable := (.node moves1_part_2898 moves1_part_2899)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2901 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2903 : MoveTable := (.node moves1_part_2901 moves1_part_2902)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2904 : MoveTable := (.node moves1_part_2900 moves1_part_2903)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2905 : MoveTable := (.node moves1_part_2897 moves1_part_2904)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2906 : MoveTable := (.node moves1_part_2890 moves1_part_2905)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2909 : MoveTable := (.node moves1_part_2907 moves1_part_2908)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2912 : MoveTable := (.node moves1_part_2910 moves1_part_2911)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2913 : MoveTable := (.node moves1_part_2909 moves1_part_2912)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2916 : MoveTable := (.node moves1_part_2914 moves1_part_2915)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2919 : MoveTable := (.node moves1_part_2917 moves1_part_2918)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2920 : MoveTable := (.node moves1_part_2916 moves1_part_2919)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2921 : MoveTable := (.node moves1_part_2913 moves1_part_2920)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2922 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2924 : MoveTable := (.node moves1_part_2922 moves1_part_2923)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2927 : MoveTable := (.node moves1_part_2925 moves1_part_2926)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2928 : MoveTable := (.node moves1_part_2924 moves1_part_2927)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2931 : MoveTable := (.node moves1_part_2929 moves1_part_2930)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2934 : MoveTable := (.node moves1_part_2932 moves1_part_2933)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2935 : MoveTable := (.node moves1_part_2931 moves1_part_2934)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2936 : MoveTable := (.node moves1_part_2928 moves1_part_2935)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2937 : MoveTable := (.node moves1_part_2921 moves1_part_2936)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2938 : MoveTable := (.node moves1_part_2906 moves1_part_2937)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2939 : MoveTable := (.node moves1_part_2875 moves1_part_2938)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2940 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4, 0xa12b, 0,
    0x6ad8312a7193820214c783d28⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2941 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 0, 8), (8, 0,
    -15), (0, 17,
    0)), 0x9c, 0x1181d, 0, 0x50a335b46c905c0340892a0ef⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2942 : MoveTable := (.node moves1_part_2940 moves1_part_2941)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2943 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15,
    0, -8), (0, 17, 0), (8, 0, 15)), 0x93, 0x3a8c, 0, 0x8c0cb7018923c5368d4141e45⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2944 : MoveTable := (.leaf (⟨7,
    1, (8, 0, 0), ((15, -8, 0), (0, 0, 17), (8, 15, 0)), 0x87, 0x18561, 0,
    0x392c84566209f3521b219427⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2945 : MoveTable := (.node moves1_part_2943 moves1_part_2944)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2946 : MoveTable := (.node moves1_part_2942 moves1_part_2945)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2947 : MoveTable := (.leaf (⟨1, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0, 0x88663230ce41cab5352f80a40⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2948 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0),
    ((-1, -12, 12), (12, 8, 9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x8c00229dee0a9239226b230cd⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2949 : MoveTable := (.node moves1_part_2947 moves1_part_2948)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2950 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, 12, -12), (12, 9,
    8), (-12, 8, 9)), 0xd8, 0x1035c, 0,
    0x395cf844400a543992464356c⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2951 : MoveTable := (.leaf (⟨5, 7, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (12, 9,
    -8)), 0x1b, 0x86ac, 0, 0x240d2685e34080b3c4b3629c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2952 : MoveTable := (.node moves1_part_2950 moves1_part_2951)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2953 : MoveTable := (.node moves1_part_2949 moves1_part_2952)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2954 : MoveTable := (.node moves1_part_2946 moves1_part_2953)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2955 : MoveTable := (.leaf (⟨6, 14,
    (2, 0, 0), ((9, -12, -8), (12, 1, 12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x6442f5b4e980e667150400a4a⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2956 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12), (-8,
    -12, -9)), 0xc6, 0x2959, 0, 0x444ca8341313cec248a91856e⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2957 : MoveTable := (.node moves1_part_2955 moves1_part_2956)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2958 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0),
    ((9, -8, -12), (12, 12, 1), (-8, 9, -12)), 0x78, 0x1754, 0, 0x6ad278b1e184c66401d22a882⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2959 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (-8, 9, 12)), 0x78, 0xb0a5, 0,
    0x3c26e0a5727b005329b140c82⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2960 : MoveTable := (.node moves1_part_2958 moves1_part_2959)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2961 : MoveTable := (.node moves1_part_2957 moves1_part_2960)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2962 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, -8, 12),
    (-12, 12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0, 0x6c2608a14611dec28c8b93921⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2963 : MoveTable := (.leaf (⟨3, 8,
    (2, 0, 0), ((9, 8, 12), (-12, 12, 1), (-8, -9, 12)), 0x87, 0x19aa0, 0,
    0xad323ce0e015ec209036c4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2964 : MoveTable := (.node moves1_part_2962 moves1_part_2963)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2965 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12),
    (-8, 12, 9)), 0x6c, 0x1942c, 0, 0x4864b81dd3781856a0c450a23⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2966 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9,
    12, 8), (-12, 1, 12), (-8, 12, -9)), 0x93, 0xb544, 0, 0x99dd05864903cac4348612871⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2967 : MoveTable := (.node moves1_part_2965 moves1_part_2966)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2968 : MoveTable := (.node moves1_part_2964 moves1_part_2967)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2969 : MoveTable := (.node moves1_part_2961 moves1_part_2968)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2970 : MoveTable := (.node moves1_part_2954 moves1_part_2969)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2971 : MoveTable := (.leaf (⟨10, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15,
    -8)), 0xb1, 0x2508b, 0, 0x9c65021c033144172d4f6250d⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2972 : MoveTable := (.leaf (⟨10, 16, (0, 9, 0), ((17, 0,
    0), (0, -15, 8), (0, -8, -15)), 0x8d, 0x2c419, 0, 0x390608ce12308a1531c85b5e9⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2973 : MoveTable := (.node moves1_part_2971 moves1_part_2972)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2975 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2976 : MoveTable := (.node moves1_part_2974 moves1_part_2975)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2977 : MoveTable := (.node moves1_part_2973 moves1_part_2976)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2978 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2980 : MoveTable := (.node moves1_part_2978 moves1_part_2979)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2983 : MoveTable := (.node moves1_part_2981 moves1_part_2982)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2984 : MoveTable := (.node moves1_part_2980 moves1_part_2983)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2985 : MoveTable := (.node moves1_part_2977 moves1_part_2984)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2988 : MoveTable := (.node moves1_part_2986 moves1_part_2987)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2990 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2991 : MoveTable := (.node moves1_part_2989 moves1_part_2990)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2992 : MoveTable := (.node moves1_part_2988 moves1_part_2991)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2993 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2995 : MoveTable := (.node moves1_part_2993 moves1_part_2994)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_2998 : MoveTable := (.node moves1_part_2996 moves1_part_2997)
/-- Generated certificate helper. -/
noncomputable def moves1_part_2999 : MoveTable := (.node moves1_part_2995 moves1_part_2998)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3000 : MoveTable := (.node moves1_part_2992 moves1_part_2999)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3001 : MoveTable := (.node moves1_part_2985 moves1_part_3000)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3002 : MoveTable := (.node moves1_part_2970 moves1_part_3001)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3003 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -18, -6), (6, 6,
    -17), (-18, 1, -6)), 0xd8, 0x2a80b, 0xab800227208c88d467b4e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3004 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0),
    ((1, -18, 6), (-6, -6, -17), (-18, 1, 6)), 0xd8, 0x14a58, 0x1a71c441721460408c4956f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3005 : MoveTable := (.node moves1_part_3003 moves1_part_3004)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3006 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119,
    0x1650ba04030488a8666bd27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3007 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (-18,
    -6, -1)), 0xb1, 0x2a0e1, 0xab7049060102544c36a5e7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3008 : MoveTable := (.node moves1_part_3006 moves1_part_3007)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3009 : MoveTable := (.node moves1_part_3005 moves1_part_3008)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3010 : MoveTable := (.leaf (⟨6, 2, (1, 0,
    0), ((1, 6, -18), (-6, -17, -6), (-18, 6, 1)), 0xe4, 0x22343, 0xed1386a898280120c2a5eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3011 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6), (-18, 6, -1)), 0xe4, 0xd423,
    0x186785633c122281b12390a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3012 : MoveTable := (.node moves1_part_3010 moves1_part_3011)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3013 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, 18, -6), (6, -6,
    -17),
    (-18, -1, -6)), 0x8d, 0x1560c, 0x165231c808a0051a234b4ef, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3014 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0),
    ((-1, -18, -6), (6, -6, 17), (-18, -1, 6)), 0xd8, 0x2909c, 0xcc59de9088702b41171148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3015 : MoveTable := (.node moves1_part_3013 moves1_part_3014)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3016 : MoveTable := (.node moves1_part_3012 moves1_part_3015)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3017 : MoveTable := (.node moves1_part_3009 moves1_part_3016)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3018 : MoveTable := (.leaf (⟨5, 8, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (-6, 1, -18)),
    0x27, 0x1ab01, 0xc5781a30a04a246076256e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3019 : MoveTable := (.leaf (⟨3, 9, (9, 0, 0), ((17, -6, 6), (-6, 1,
    18), (6, 18, 1)), 0x1b, 0x19aa0, 0xe41302e58123894d043daa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3020 : MoveTable := (.node moves1_part_3018 moves1_part_3019)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3021 : MoveTable := (.leaf (⟨3, 9, (9, 0,
    0), ((17, 6, -6), (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0x870ac4960dc0898b07a14d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3022 : MoveTable := (.leaf (⟨1, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (-6, -1, 18)), 0x27, 0x14e5,
    0xa6685e202868242274b1cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3023 : MoveTable := (.node moves1_part_3021 moves1_part_3022)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3024 : MoveTable := (.node moves1_part_3020 moves1_part_3023)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3025 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 10, 6), (-10,
    6, 15), (-6, 15, -10)), 0x4b, 0x3a8c, 0x22d09984540ef5812e2a062, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3026 : MoveTable := (.leaf (⟨3, 18, (14, 0,
    0), ((15, 6, -10), (-6, -10, -15), (-10, 15, -6)), 0x6c, 0xa760, 0x20f424e0696246396150cc2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3027 : MoveTable := (.node moves1_part_3025 moves1_part_3026)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3028 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, -6, 10), (-10,
    -15, 6), (6, -10, -15)), 0x63,
    0x3529, 0x20c2c4ee119ab03d4819029, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3029 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6,
    -15), (-6, -15, 10)), 0xe1, 0x3855, 0x22d79e0a230c17240b10d05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3030 : MoveTable := (.node moves1_part_3028 moves1_part_3029)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3031 : MoveTable := (.node moves1_part_3027 moves1_part_3030)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3032 : MoveTable := (.node moves1_part_3024 moves1_part_3031)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3033 : MoveTable := (.node moves1_part_3017 moves1_part_3032)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3034 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6, 15)), 0x78,
    0x11ac4, 0x1f03b5114900562dc11a846, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3035 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 6, 10), (-10,
    15,
    6), (-6, -10, 15)), 0x63, 0x18561, 0x1b16282733c905a40e41443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3036 : MoveTable := (.node moves1_part_3034 moves1_part_3035)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3037 : MoveTable := (.leaf (⟨4, 15,
    (14, 0, 0), ((15, -6, -10), (-10, -15, -6), (-6, 10, -15)), 0xc9, 0x1832a,
    0x1b1811e63854c7012b188a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3038 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15), (6,
    -15, -10)), 0x4b, 0x1888d, 0x190388ad8adc6029e820d21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3039 : MoveTable := (.node moves1_part_3037 moves1_part_3038)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3040 : MoveTable := (.node moves1_part_3036 moves1_part_3039)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3041 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3043 : MoveTable := (.node moves1_part_3041 moves1_part_3042)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3046 : MoveTable := (.node moves1_part_3044 moves1_part_3045)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3047 : MoveTable := (.node moves1_part_3043 moves1_part_3046)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3048 : MoveTable := (.node moves1_part_3040 moves1_part_3047)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3050 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3051 : MoveTable := (.node moves1_part_3049 moves1_part_3050)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3053 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3054 : MoveTable := (.node moves1_part_3052 moves1_part_3053)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3055 : MoveTable := (.node moves1_part_3051 moves1_part_3054)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3056 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3058 : MoveTable := (.node moves1_part_3056 moves1_part_3057)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3059 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3061 : MoveTable := (.node moves1_part_3059 moves1_part_3060)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3062 : MoveTable := (.node moves1_part_3058 moves1_part_3061)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3063 : MoveTable := (.node moves1_part_3055 moves1_part_3062)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3064 : MoveTable := (.node moves1_part_3048 moves1_part_3063)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3065 : MoveTable := (.node moves1_part_3033 moves1_part_3064)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3066 : MoveTable := (.node moves1_part_3002 moves1_part_3065)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3067 : MoveTable := (.node moves1_part_2939 moves1_part_3066)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3068 : MoveTable := (.node moves1_part_2812 moves1_part_3067)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3069 : MoveTable := (.node moves1_part_2557 moves1_part_3068)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3070 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3072 : MoveTable := (.node moves1_part_3070 moves1_part_3071)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3075 : MoveTable := (.node moves1_part_3073 moves1_part_3074)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3076 : MoveTable := (.node moves1_part_3072 moves1_part_3075)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3079 : MoveTable := (.node moves1_part_3077 moves1_part_3078)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3081 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3082 : MoveTable := (.node moves1_part_3080 moves1_part_3081)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3083 : MoveTable := (.node moves1_part_3079 moves1_part_3082)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3084 : MoveTable := (.node moves1_part_3076 moves1_part_3083)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3087 : MoveTable := (.node moves1_part_3085 moves1_part_3086)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3090 : MoveTable := (.node moves1_part_3088 moves1_part_3089)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3091 : MoveTable := (.node moves1_part_3087 moves1_part_3090)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3094 : MoveTable := (.node moves1_part_3092 moves1_part_3093)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3096 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3097 : MoveTable := (.node moves1_part_3095 moves1_part_3096)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3098 : MoveTable := (.node moves1_part_3094 moves1_part_3097)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3099 : MoveTable := (.node moves1_part_3091 moves1_part_3098)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3100 : MoveTable := (.node moves1_part_3084 moves1_part_3099)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3103 : MoveTable := (.node moves1_part_3101 moves1_part_3102)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3106 : MoveTable := (.node moves1_part_3104 moves1_part_3105)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3107 : MoveTable := (.node moves1_part_3103 moves1_part_3106)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3110 : MoveTable := (.node moves1_part_3108 moves1_part_3109)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3112 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3113 : MoveTable := (.node moves1_part_3111 moves1_part_3112)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3114 : MoveTable := (.node moves1_part_3110 moves1_part_3113)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3115 : MoveTable := (.node moves1_part_3107 moves1_part_3114)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3118 : MoveTable := (.node moves1_part_3116 moves1_part_3117)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3121 : MoveTable := (.node moves1_part_3119 moves1_part_3120)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3122 : MoveTable := (.node moves1_part_3118 moves1_part_3121)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3123 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3125 : MoveTable := (.node moves1_part_3123 moves1_part_3124)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3127 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3128 : MoveTable := (.node moves1_part_3126 moves1_part_3127)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3129 : MoveTable := (.node moves1_part_3125 moves1_part_3128)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3130 : MoveTable := (.node moves1_part_3122 moves1_part_3129)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3131 : MoveTable := (.node moves1_part_3115 moves1_part_3130)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3132 : MoveTable := (.node moves1_part_3100 moves1_part_3131)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3135 : MoveTable := (.node moves1_part_3133 moves1_part_3134)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3138 : MoveTable := (.node moves1_part_3136 moves1_part_3137)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3139 : MoveTable := (.node moves1_part_3135 moves1_part_3138)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3142 : MoveTable := (.node moves1_part_3140 moves1_part_3141)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3145 : MoveTable := (.node moves1_part_3143 moves1_part_3144)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3146 : MoveTable := (.node moves1_part_3142 moves1_part_3145)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3147 : MoveTable := (.node moves1_part_3139 moves1_part_3146)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3150 : MoveTable := (.node moves1_part_3148 moves1_part_3149)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3153 : MoveTable := (.node moves1_part_3151 moves1_part_3152)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3154 : MoveTable := (.node moves1_part_3150 moves1_part_3153)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3157 : MoveTable := (.node moves1_part_3155 moves1_part_3156)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3158 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3160 : MoveTable := (.node moves1_part_3158 moves1_part_3159)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3161 : MoveTable := (.node moves1_part_3157 moves1_part_3160)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3162 : MoveTable := (.node moves1_part_3154 moves1_part_3161)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3163 : MoveTable := (.node moves1_part_3147 moves1_part_3162)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3166 : MoveTable := (.node moves1_part_3164 moves1_part_3165)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3168 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3169 : MoveTable := (.node moves1_part_3167 moves1_part_3168)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3170 : MoveTable := (.node moves1_part_3166 moves1_part_3169)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3171 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3173 : MoveTable := (.node moves1_part_3171 moves1_part_3172)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3176 : MoveTable := (.node moves1_part_3174 moves1_part_3175)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3177 : MoveTable := (.node moves1_part_3173 moves1_part_3176)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3178 : MoveTable := (.node moves1_part_3170 moves1_part_3177)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3179 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3181 : MoveTable := (.node moves1_part_3179 moves1_part_3180)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3183 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3184 : MoveTable := (.node moves1_part_3182 moves1_part_3183)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3185 : MoveTable := (.node moves1_part_3181 moves1_part_3184)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3186 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3188 : MoveTable := (.node moves1_part_3186 moves1_part_3187)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3191 : MoveTable := (.node moves1_part_3189 moves1_part_3190)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3192 : MoveTable := (.node moves1_part_3188 moves1_part_3191)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3193 : MoveTable := (.node moves1_part_3185 moves1_part_3192)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3194 : MoveTable := (.node moves1_part_3178 moves1_part_3193)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3195 : MoveTable := (.node moves1_part_3163 moves1_part_3194)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3196 : MoveTable := (.node moves1_part_3132 moves1_part_3195)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3198 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3199 : MoveTable := (.node moves1_part_3197 moves1_part_3198)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3202 : MoveTable := (.node moves1_part_3200 moves1_part_3201)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3203 : MoveTable := (.node moves1_part_3199 moves1_part_3202)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3205 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3206 : MoveTable := (.node moves1_part_3204 moves1_part_3205)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3207 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3209 : MoveTable := (.node moves1_part_3207 moves1_part_3208)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3210 : MoveTable := (.node moves1_part_3206 moves1_part_3209)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3211 : MoveTable := (.node moves1_part_3203 moves1_part_3210)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3214 : MoveTable := (.node moves1_part_3212 moves1_part_3213)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3217 : MoveTable := (.node moves1_part_3215 moves1_part_3216)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3218 : MoveTable := (.node moves1_part_3214 moves1_part_3217)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3220 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3221 : MoveTable := (.node moves1_part_3219 moves1_part_3220)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3222 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3224 : MoveTable := (.node moves1_part_3222 moves1_part_3223)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3225 : MoveTable := (.node moves1_part_3221 moves1_part_3224)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3226 : MoveTable := (.node moves1_part_3218 moves1_part_3225)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3227 : MoveTable := (.node moves1_part_3211 moves1_part_3226)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3230 : MoveTable := (.node moves1_part_3228 moves1_part_3229)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3233 : MoveTable := (.node moves1_part_3231 moves1_part_3232)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3234 : MoveTable := (.node moves1_part_3230 moves1_part_3233)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3237 : MoveTable := (.node moves1_part_3235 moves1_part_3236)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3240 : MoveTable := (.node moves1_part_3238 moves1_part_3239)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3241 : MoveTable := (.node moves1_part_3237 moves1_part_3240)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3242 : MoveTable := (.node moves1_part_3234 moves1_part_3241)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3243 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3245 : MoveTable := (.node moves1_part_3243 moves1_part_3244)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3248 : MoveTable := (.node moves1_part_3246 moves1_part_3247)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3249 : MoveTable := (.node moves1_part_3245 moves1_part_3248)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3252 : MoveTable := (.node moves1_part_3250 moves1_part_3251)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3255 : MoveTable := (.node moves1_part_3253 moves1_part_3254)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3256 : MoveTable := (.node moves1_part_3252 moves1_part_3255)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3257 : MoveTable := (.node moves1_part_3249 moves1_part_3256)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3258 : MoveTable := (.node moves1_part_3242 moves1_part_3257)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3259 : MoveTable := (.node moves1_part_3227 moves1_part_3258)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3261 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3262 : MoveTable := (.node moves1_part_3260 moves1_part_3261)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3265 : MoveTable := (.node moves1_part_3263 moves1_part_3264)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3266 : MoveTable := (.node moves1_part_3262 moves1_part_3265)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3268 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3269 : MoveTable := (.node moves1_part_3267 moves1_part_3268)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3272 : MoveTable := (.node moves1_part_3270 moves1_part_3271)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3273 : MoveTable := (.node moves1_part_3269 moves1_part_3272)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3274 : MoveTable := (.node moves1_part_3266 moves1_part_3273)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3276 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3277 : MoveTable := (.node moves1_part_3275 moves1_part_3276)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3280 : MoveTable := (.node moves1_part_3278 moves1_part_3279)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3281 : MoveTable := (.node moves1_part_3277 moves1_part_3280)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3284 : MoveTable := (.node moves1_part_3282 moves1_part_3283)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3287 : MoveTable := (.node moves1_part_3285 moves1_part_3286)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3288 : MoveTable := (.node moves1_part_3284 moves1_part_3287)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3289 : MoveTable := (.node moves1_part_3281 moves1_part_3288)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3290 : MoveTable := (.node moves1_part_3274 moves1_part_3289)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3292 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3293 : MoveTable := (.node moves1_part_3291 moves1_part_3292)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3294 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3296 : MoveTable := (.node moves1_part_3294 moves1_part_3295)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3297 : MoveTable := (.node moves1_part_3293 moves1_part_3296)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3299 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3300 : MoveTable := (.node moves1_part_3298 moves1_part_3299)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3303 : MoveTable := (.node moves1_part_3301 moves1_part_3302)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3304 : MoveTable := (.node moves1_part_3300 moves1_part_3303)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3305 : MoveTable := (.node moves1_part_3297 moves1_part_3304)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3307 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3308 : MoveTable := (.node moves1_part_3306 moves1_part_3307)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3309 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3311 : MoveTable := (.node moves1_part_3309 moves1_part_3310)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3312 : MoveTable := (.node moves1_part_3308 moves1_part_3311)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3314 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3315 : MoveTable := (.node moves1_part_3313 moves1_part_3314)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3318 : MoveTable := (.node moves1_part_3316 moves1_part_3317)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3319 : MoveTable := (.node moves1_part_3315 moves1_part_3318)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3320 : MoveTable := (.node moves1_part_3312 moves1_part_3319)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3321 : MoveTable := (.node moves1_part_3305 moves1_part_3320)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3322 : MoveTable := (.node moves1_part_3290 moves1_part_3321)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3323 : MoveTable := (.node moves1_part_3259 moves1_part_3322)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3324 : MoveTable := (.node moves1_part_3196 moves1_part_3323)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3326 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3327 : MoveTable := (.node moves1_part_3325 moves1_part_3326)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3330 : MoveTable := (.node moves1_part_3328 moves1_part_3329)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3331 : MoveTable := (.node moves1_part_3327 moves1_part_3330)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3334 : MoveTable := (.node moves1_part_3332 moves1_part_3333)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3337 : MoveTable := (.node moves1_part_3335 moves1_part_3336)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3338 : MoveTable := (.node moves1_part_3334 moves1_part_3337)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3339 : MoveTable := (.node moves1_part_3331 moves1_part_3338)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3342 : MoveTable := (.node moves1_part_3340 moves1_part_3341)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3345 : MoveTable := (.node moves1_part_3343 moves1_part_3344)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3346 : MoveTable := (.node moves1_part_3342 moves1_part_3345)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3348 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3349 : MoveTable := (.node moves1_part_3347 moves1_part_3348)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3352 : MoveTable := (.node moves1_part_3350 moves1_part_3351)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3353 : MoveTable := (.node moves1_part_3349 moves1_part_3352)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3354 : MoveTable := (.node moves1_part_3346 moves1_part_3353)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3355 : MoveTable := (.node moves1_part_3339 moves1_part_3354)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3358 : MoveTable := (.node moves1_part_3356 moves1_part_3357)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3361 : MoveTable := (.node moves1_part_3359 moves1_part_3360)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3362 : MoveTable := (.node moves1_part_3358 moves1_part_3361)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3364 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3365 : MoveTable := (.node moves1_part_3363 moves1_part_3364)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3366 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3368 : MoveTable := (.node moves1_part_3366 moves1_part_3367)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3369 : MoveTable := (.node moves1_part_3365 moves1_part_3368)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3370 : MoveTable := (.node moves1_part_3362 moves1_part_3369)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3373 : MoveTable := (.node moves1_part_3371 moves1_part_3372)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3376 : MoveTable := (.node moves1_part_3374 moves1_part_3375)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3377 : MoveTable := (.node moves1_part_3373 moves1_part_3376)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3379 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3380 : MoveTable := (.node moves1_part_3378 moves1_part_3379)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3381 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3383 : MoveTable := (.node moves1_part_3381 moves1_part_3382)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3384 : MoveTable := (.node moves1_part_3380 moves1_part_3383)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3385 : MoveTable := (.node moves1_part_3377 moves1_part_3384)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3386 : MoveTable := (.node moves1_part_3370 moves1_part_3385)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3387 : MoveTable := (.node moves1_part_3355 moves1_part_3386)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3388 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3390 : MoveTable := (.node moves1_part_3388 moves1_part_3389)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3393 : MoveTable := (.node moves1_part_3391 moves1_part_3392)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3394 : MoveTable := (.node moves1_part_3390 moves1_part_3393)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3397 : MoveTable := (.node moves1_part_3395 moves1_part_3396)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3400 : MoveTable := (.node moves1_part_3398 moves1_part_3399)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3401 : MoveTable := (.node moves1_part_3397 moves1_part_3400)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3402 : MoveTable := (.node moves1_part_3394 moves1_part_3401)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3403 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3405 : MoveTable := (.node moves1_part_3403 moves1_part_3404)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3408 : MoveTable := (.node moves1_part_3406 moves1_part_3407)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3409 : MoveTable := (.node moves1_part_3405 moves1_part_3408)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3410 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3412 : MoveTable := (.node moves1_part_3410 moves1_part_3411)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3415 : MoveTable := (.node moves1_part_3413 moves1_part_3414)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3416 : MoveTable := (.node moves1_part_3412 moves1_part_3415)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3417 : MoveTable := (.node moves1_part_3409 moves1_part_3416)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3418 : MoveTable := (.node moves1_part_3402 moves1_part_3417)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3419 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3421 : MoveTable := (.node moves1_part_3419 moves1_part_3420)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3424 : MoveTable := (.node moves1_part_3422 moves1_part_3423)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3425 : MoveTable := (.node moves1_part_3421 moves1_part_3424)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3426 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3428 : MoveTable := (.node moves1_part_3426 moves1_part_3427)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3430 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3431 : MoveTable := (.node moves1_part_3429 moves1_part_3430)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3432 : MoveTable := (.node moves1_part_3428 moves1_part_3431)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3433 : MoveTable := (.node moves1_part_3425 moves1_part_3432)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3434 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3436 : MoveTable := (.node moves1_part_3434 moves1_part_3435)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3439 : MoveTable := (.node moves1_part_3437 moves1_part_3438)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3440 : MoveTable := (.node moves1_part_3436 moves1_part_3439)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3441 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3443 : MoveTable := (.node moves1_part_3441 moves1_part_3442)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3445 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3446 : MoveTable := (.node moves1_part_3444 moves1_part_3445)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3447 : MoveTable := (.node moves1_part_3443 moves1_part_3446)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3448 : MoveTable := (.node moves1_part_3440 moves1_part_3447)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3449 : MoveTable := (.node moves1_part_3433 moves1_part_3448)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3450 : MoveTable := (.node moves1_part_3418 moves1_part_3449)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3451 : MoveTable := (.node moves1_part_3387 moves1_part_3450)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3454 : MoveTable := (.node moves1_part_3452 moves1_part_3453)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3457 : MoveTable := (.node moves1_part_3455 moves1_part_3456)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3458 : MoveTable := (.node moves1_part_3454 moves1_part_3457)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3460 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3461 : MoveTable := (.node moves1_part_3459 moves1_part_3460)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3464 : MoveTable := (.node moves1_part_3462 moves1_part_3463)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3465 : MoveTable := (.node moves1_part_3461 moves1_part_3464)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3466 : MoveTable := (.node moves1_part_3458 moves1_part_3465)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3469 : MoveTable := (.node moves1_part_3467 moves1_part_3468)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3472 : MoveTable := (.node moves1_part_3470 moves1_part_3471)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3473 : MoveTable := (.node moves1_part_3469 moves1_part_3472)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3476 : MoveTable := (.node moves1_part_3474 moves1_part_3475)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3477 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3479 : MoveTable := (.node moves1_part_3477 moves1_part_3478)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3480 : MoveTable := (.node moves1_part_3476 moves1_part_3479)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3481 : MoveTable := (.node moves1_part_3473 moves1_part_3480)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3482 : MoveTable := (.node moves1_part_3466 moves1_part_3481)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3485 : MoveTable := (.node moves1_part_3483 moves1_part_3484)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3487 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3488 : MoveTable := (.node moves1_part_3486 moves1_part_3487)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3489 : MoveTable := (.node moves1_part_3485 moves1_part_3488)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3490 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3492 : MoveTable := (.node moves1_part_3490 moves1_part_3491)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3495 : MoveTable := (.node moves1_part_3493 moves1_part_3494)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3496 : MoveTable := (.node moves1_part_3492 moves1_part_3495)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3497 : MoveTable := (.node moves1_part_3489 moves1_part_3496)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3498 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3500 : MoveTable := (.node moves1_part_3498 moves1_part_3499)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3502 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3503 : MoveTable := (.node moves1_part_3501 moves1_part_3502)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3504 : MoveTable := (.node moves1_part_3500 moves1_part_3503)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3505 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3507 : MoveTable := (.node moves1_part_3505 moves1_part_3506)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3510 : MoveTable := (.node moves1_part_3508 moves1_part_3509)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3511 : MoveTable := (.node moves1_part_3507 moves1_part_3510)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3512 : MoveTable := (.node moves1_part_3504 moves1_part_3511)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3513 : MoveTable := (.node moves1_part_3497 moves1_part_3512)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3514 : MoveTable := (.node moves1_part_3482 moves1_part_3513)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3516 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3517 : MoveTable := (.node moves1_part_3515 moves1_part_3516)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3520 : MoveTable := (.node moves1_part_3518 moves1_part_3519)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3521 : MoveTable := (.node moves1_part_3517 moves1_part_3520)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3523 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3524 : MoveTable := (.node moves1_part_3522 moves1_part_3523)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3525 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3527 : MoveTable := (.node moves1_part_3525 moves1_part_3526)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3528 : MoveTable := (.node moves1_part_3524 moves1_part_3527)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3529 : MoveTable := (.node moves1_part_3521 moves1_part_3528)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3531 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3532 : MoveTable := (.node moves1_part_3530 moves1_part_3531)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3535 : MoveTable := (.node moves1_part_3533 moves1_part_3534)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3536 : MoveTable := (.node moves1_part_3532 moves1_part_3535)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3538 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3539 : MoveTable := (.node moves1_part_3537 moves1_part_3538)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3540 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3542 : MoveTable := (.node moves1_part_3540 moves1_part_3541)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3543 : MoveTable := (.node moves1_part_3539 moves1_part_3542)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3544 : MoveTable := (.node moves1_part_3536 moves1_part_3543)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3545 : MoveTable := (.node moves1_part_3529 moves1_part_3544)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3547 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3548 : MoveTable := (.node moves1_part_3546 moves1_part_3547)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3551 : MoveTable := (.node moves1_part_3549 moves1_part_3550)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3552 : MoveTable := (.node moves1_part_3548 moves1_part_3551)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3555 : MoveTable := (.node moves1_part_3553 moves1_part_3554)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3558 : MoveTable := (.node moves1_part_3556 moves1_part_3557)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3559 : MoveTable := (.node moves1_part_3555 moves1_part_3558)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3560 : MoveTable := (.node moves1_part_3552 moves1_part_3559)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3561 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3562 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3563 : MoveTable := (.node moves1_part_3561 moves1_part_3562)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3566 : MoveTable := (.node moves1_part_3564 moves1_part_3565)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3567 : MoveTable := (.node moves1_part_3563 moves1_part_3566)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3570 : MoveTable := (.node moves1_part_3568 moves1_part_3569)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3573 : MoveTable := (.node moves1_part_3571 moves1_part_3572)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3574 : MoveTable := (.node moves1_part_3570 moves1_part_3573)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3575 : MoveTable := (.node moves1_part_3567 moves1_part_3574)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3576 : MoveTable := (.node moves1_part_3560 moves1_part_3575)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3577 : MoveTable := (.node moves1_part_3545 moves1_part_3576)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3578 : MoveTable := (.node moves1_part_3514 moves1_part_3577)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3579 : MoveTable := (.node moves1_part_3451 moves1_part_3578)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3580 : MoveTable := (.node moves1_part_3324 moves1_part_3579)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3583 : MoveTable := (.node moves1_part_3581 moves1_part_3582)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3586 : MoveTable := (.node moves1_part_3584 moves1_part_3585)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3587 : MoveTable := (.node moves1_part_3583 moves1_part_3586)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3590 : MoveTable := (.node moves1_part_3588 moves1_part_3589)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3593 : MoveTable := (.node moves1_part_3591 moves1_part_3592)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3594 : MoveTable := (.node moves1_part_3590 moves1_part_3593)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3595 : MoveTable := (.node moves1_part_3587 moves1_part_3594)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3598 : MoveTable := (.node moves1_part_3596 moves1_part_3597)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3600 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3601 : MoveTable := (.node moves1_part_3599 moves1_part_3600)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3602 : MoveTable := (.node moves1_part_3598 moves1_part_3601)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3603 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3605 : MoveTable := (.node moves1_part_3603 moves1_part_3604)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3608 : MoveTable := (.node moves1_part_3606 moves1_part_3607)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3609 : MoveTable := (.node moves1_part_3605 moves1_part_3608)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3610 : MoveTable := (.node moves1_part_3602 moves1_part_3609)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3611 : MoveTable := (.node moves1_part_3595 moves1_part_3610)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3614 : MoveTable := (.node moves1_part_3612 moves1_part_3613)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3617 : MoveTable := (.node moves1_part_3615 moves1_part_3616)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3618 : MoveTable := (.node moves1_part_3614 moves1_part_3617)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3621 : MoveTable := (.node moves1_part_3619 moves1_part_3620)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3624 : MoveTable := (.node moves1_part_3622 moves1_part_3623)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3625 : MoveTable := (.node moves1_part_3621 moves1_part_3624)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3626 : MoveTable := (.node moves1_part_3618 moves1_part_3625)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3629 : MoveTable := (.node moves1_part_3627 moves1_part_3628)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3631 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3632 : MoveTable := (.node moves1_part_3630 moves1_part_3631)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3633 : MoveTable := (.node moves1_part_3629 moves1_part_3632)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3634 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3636 : MoveTable := (.node moves1_part_3634 moves1_part_3635)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3639 : MoveTable := (.node moves1_part_3637 moves1_part_3638)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3640 : MoveTable := (.node moves1_part_3636 moves1_part_3639)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3641 : MoveTable := (.node moves1_part_3633 moves1_part_3640)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3642 : MoveTable := (.node moves1_part_3626 moves1_part_3641)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3643 : MoveTable := (.node moves1_part_3611 moves1_part_3642)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3646 : MoveTable := (.node moves1_part_3644 moves1_part_3645)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3649 : MoveTable := (.node moves1_part_3647 moves1_part_3648)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3650 : MoveTable := (.node moves1_part_3646 moves1_part_3649)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3652 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3653 : MoveTable := (.node moves1_part_3651 moves1_part_3652)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3654 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3656 : MoveTable := (.node moves1_part_3654 moves1_part_3655)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3657 : MoveTable := (.node moves1_part_3653 moves1_part_3656)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3658 : MoveTable := (.node moves1_part_3650 moves1_part_3657)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3661 : MoveTable := (.node moves1_part_3659 moves1_part_3660)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3664 : MoveTable := (.node moves1_part_3662 moves1_part_3663)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3665 : MoveTable := (.node moves1_part_3661 moves1_part_3664)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3667 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3668 : MoveTable := (.node moves1_part_3666 moves1_part_3667)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3669 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3671 : MoveTable := (.node moves1_part_3669 moves1_part_3670)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3672 : MoveTable := (.node moves1_part_3668 moves1_part_3671)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3673 : MoveTable := (.node moves1_part_3665 moves1_part_3672)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3674 : MoveTable := (.node moves1_part_3658 moves1_part_3673)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3675 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3677 : MoveTable := (.node moves1_part_3675 moves1_part_3676)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3680 : MoveTable := (.node moves1_part_3678 moves1_part_3679)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3681 : MoveTable := (.node moves1_part_3677 moves1_part_3680)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3684 : MoveTable := (.node moves1_part_3682 moves1_part_3683)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3686 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3687 : MoveTable := (.node moves1_part_3685 moves1_part_3686)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3688 : MoveTable := (.node moves1_part_3684 moves1_part_3687)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3689 : MoveTable := (.node moves1_part_3681 moves1_part_3688)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3690 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3692 : MoveTable := (.node moves1_part_3690 moves1_part_3691)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3695 : MoveTable := (.node moves1_part_3693 moves1_part_3694)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3696 : MoveTable := (.node moves1_part_3692 moves1_part_3695)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3699 : MoveTable := (.node moves1_part_3697 moves1_part_3698)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3701 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3702 : MoveTable := (.node moves1_part_3700 moves1_part_3701)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3703 : MoveTable := (.node moves1_part_3699 moves1_part_3702)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3704 : MoveTable := (.node moves1_part_3696 moves1_part_3703)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3705 : MoveTable := (.node moves1_part_3689 moves1_part_3704)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3706 : MoveTable := (.node moves1_part_3674 moves1_part_3705)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3707 : MoveTable := (.node moves1_part_3643 moves1_part_3706)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3709 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3710 : MoveTable := (.node moves1_part_3708 moves1_part_3709)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3711 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3713 : MoveTable := (.node moves1_part_3711 moves1_part_3712)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3714 : MoveTable := (.node moves1_part_3710 moves1_part_3713)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3717 : MoveTable := (.node moves1_part_3715 moves1_part_3716)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3720 : MoveTable := (.node moves1_part_3718 moves1_part_3719)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3721 : MoveTable := (.node moves1_part_3717 moves1_part_3720)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3722 : MoveTable := (.node moves1_part_3714 moves1_part_3721)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3724 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3725 : MoveTable := (.node moves1_part_3723 moves1_part_3724)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3726 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3728 : MoveTable := (.node moves1_part_3726 moves1_part_3727)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3729 : MoveTable := (.node moves1_part_3725 moves1_part_3728)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3732 : MoveTable := (.node moves1_part_3730 moves1_part_3731)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3735 : MoveTable := (.node moves1_part_3733 moves1_part_3734)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3736 : MoveTable := (.node moves1_part_3732 moves1_part_3735)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3737 : MoveTable := (.node moves1_part_3729 moves1_part_3736)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3738 : MoveTable := (.node moves1_part_3722 moves1_part_3737)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3741 : MoveTable := (.node moves1_part_3739 moves1_part_3740)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3742 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3743 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3744 : MoveTable := (.node moves1_part_3742 moves1_part_3743)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3745 : MoveTable := (.node moves1_part_3741 moves1_part_3744)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3746 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3748 : MoveTable := (.node moves1_part_3746 moves1_part_3747)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3751 : MoveTable := (.node moves1_part_3749 moves1_part_3750)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3752 : MoveTable := (.node moves1_part_3748 moves1_part_3751)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3753 : MoveTable := (.node moves1_part_3745 moves1_part_3752)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3756 : MoveTable := (.node moves1_part_3754 moves1_part_3755)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3759 : MoveTable := (.node moves1_part_3757 moves1_part_3758)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3760 : MoveTable := (.node moves1_part_3756 moves1_part_3759)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3761 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3763 : MoveTable := (.node moves1_part_3761 moves1_part_3762)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3766 : MoveTable := (.node moves1_part_3764 moves1_part_3765)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3767 : MoveTable := (.node moves1_part_3763 moves1_part_3766)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3768 : MoveTable := (.node moves1_part_3760 moves1_part_3767)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3769 : MoveTable := (.node moves1_part_3753 moves1_part_3768)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3770 : MoveTable := (.node moves1_part_3738 moves1_part_3769)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3773 : MoveTable := (.node moves1_part_3771 moves1_part_3772)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3776 : MoveTable := (.node moves1_part_3774 moves1_part_3775)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3777 : MoveTable := (.node moves1_part_3773 moves1_part_3776)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3779 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3780 : MoveTable := (.node moves1_part_3778 moves1_part_3779)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3783 : MoveTable := (.node moves1_part_3781 moves1_part_3782)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3784 : MoveTable := (.node moves1_part_3780 moves1_part_3783)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3785 : MoveTable := (.node moves1_part_3777 moves1_part_3784)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3788 : MoveTable := (.node moves1_part_3786 moves1_part_3787)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3791 : MoveTable := (.node moves1_part_3789 moves1_part_3790)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3792 : MoveTable := (.node moves1_part_3788 moves1_part_3791)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3794 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3795 : MoveTable := (.node moves1_part_3793 moves1_part_3794)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3798 : MoveTable := (.node moves1_part_3796 moves1_part_3797)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3799 : MoveTable := (.node moves1_part_3795 moves1_part_3798)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3800 : MoveTable := (.node moves1_part_3792 moves1_part_3799)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3801 : MoveTable := (.node moves1_part_3785 moves1_part_3800)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3804 : MoveTable := (.node moves1_part_3802 moves1_part_3803)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3807 : MoveTable := (.node moves1_part_3805 moves1_part_3806)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3808 : MoveTable := (.node moves1_part_3804 moves1_part_3807)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3810 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3811 : MoveTable := (.node moves1_part_3809 moves1_part_3810)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3812 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3814 : MoveTable := (.node moves1_part_3812 moves1_part_3813)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3815 : MoveTable := (.node moves1_part_3811 moves1_part_3814)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3816 : MoveTable := (.node moves1_part_3808 moves1_part_3815)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3817 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3819 : MoveTable := (.node moves1_part_3817 moves1_part_3818)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3822 : MoveTable := (.node moves1_part_3820 moves1_part_3821)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3823 : MoveTable := (.node moves1_part_3819 moves1_part_3822)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3825 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3826 : MoveTable := (.node moves1_part_3824 moves1_part_3825)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3827 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3829 : MoveTable := (.node moves1_part_3827 moves1_part_3828)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3830 : MoveTable := (.node moves1_part_3826 moves1_part_3829)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3831 : MoveTable := (.node moves1_part_3823 moves1_part_3830)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3832 : MoveTable := (.node moves1_part_3816 moves1_part_3831)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3833 : MoveTable := (.node moves1_part_3801 moves1_part_3832)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3834 : MoveTable := (.node moves1_part_3770 moves1_part_3833)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3835 : MoveTable := (.node moves1_part_3707 moves1_part_3834)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3837 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3838 : MoveTable := (.node moves1_part_3836 moves1_part_3837)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3841 : MoveTable := (.node moves1_part_3839 moves1_part_3840)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3842 : MoveTable := (.node moves1_part_3838 moves1_part_3841)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3845 : MoveTable := (.node moves1_part_3843 moves1_part_3844)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3848 : MoveTable := (.node moves1_part_3846 moves1_part_3847)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3849 : MoveTable := (.node moves1_part_3845 moves1_part_3848)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3850 : MoveTable := (.node moves1_part_3842 moves1_part_3849)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3852 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3853 : MoveTable := (.node moves1_part_3851 moves1_part_3852)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3856 : MoveTable := (.node moves1_part_3854 moves1_part_3855)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3857 : MoveTable := (.node moves1_part_3853 moves1_part_3856)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3860 : MoveTable := (.node moves1_part_3858 moves1_part_3859)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3863 : MoveTable := (.node moves1_part_3861 moves1_part_3862)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3864 : MoveTable := (.node moves1_part_3860 moves1_part_3863)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3865 : MoveTable := (.node moves1_part_3857 moves1_part_3864)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3866 : MoveTable := (.node moves1_part_3850 moves1_part_3865)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3868 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3869 : MoveTable := (.node moves1_part_3867 moves1_part_3868)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3870 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3872 : MoveTable := (.node moves1_part_3870 moves1_part_3871)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3873 : MoveTable := (.node moves1_part_3869 moves1_part_3872)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3876 : MoveTable := (.node moves1_part_3874 moves1_part_3875)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3879 : MoveTable := (.node moves1_part_3877 moves1_part_3878)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3880 : MoveTable := (.node moves1_part_3876 moves1_part_3879)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3881 : MoveTable := (.node moves1_part_3873 moves1_part_3880)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3883 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3884 : MoveTable := (.node moves1_part_3882 moves1_part_3883)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3885 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3887 : MoveTable := (.node moves1_part_3885 moves1_part_3886)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3888 : MoveTable := (.node moves1_part_3884 moves1_part_3887)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3889 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3891 : MoveTable := (.node moves1_part_3889 moves1_part_3890)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3894 : MoveTable := (.node moves1_part_3892 moves1_part_3893)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3895 : MoveTable := (.node moves1_part_3891 moves1_part_3894)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3896 : MoveTable := (.node moves1_part_3888 moves1_part_3895)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3897 : MoveTable := (.node moves1_part_3881 moves1_part_3896)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3898 : MoveTable := (.node moves1_part_3866 moves1_part_3897)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3901 : MoveTable := (.node moves1_part_3899 moves1_part_3900)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3904 : MoveTable := (.node moves1_part_3902 moves1_part_3903)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3905 : MoveTable := (.node moves1_part_3901 moves1_part_3904)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3908 : MoveTable := (.node moves1_part_3906 moves1_part_3907)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3911 : MoveTable := (.node moves1_part_3909 moves1_part_3910)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3912 : MoveTable := (.node moves1_part_3908 moves1_part_3911)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3913 : MoveTable := (.node moves1_part_3905 moves1_part_3912)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3916 : MoveTable := (.node moves1_part_3914 moves1_part_3915)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3918 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3919 : MoveTable := (.node moves1_part_3917 moves1_part_3918)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3920 : MoveTable := (.node moves1_part_3916 moves1_part_3919)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3921 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3923 : MoveTable := (.node moves1_part_3921 moves1_part_3922)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3924 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3926 : MoveTable := (.node moves1_part_3924 moves1_part_3925)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3927 : MoveTable := (.node moves1_part_3923 moves1_part_3926)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3928 : MoveTable := (.node moves1_part_3920 moves1_part_3927)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3929 : MoveTable := (.node moves1_part_3913 moves1_part_3928)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3932 : MoveTable := (.node moves1_part_3930 moves1_part_3931)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3934 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3935 : MoveTable := (.node moves1_part_3933 moves1_part_3934)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3936 : MoveTable := (.node moves1_part_3932 moves1_part_3935)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3937 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3939 : MoveTable := (.node moves1_part_3937 moves1_part_3938)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3942 : MoveTable := (.node moves1_part_3940 moves1_part_3941)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3943 : MoveTable := (.node moves1_part_3939 moves1_part_3942)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3944 : MoveTable := (.node moves1_part_3936 moves1_part_3943)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3945 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3947 : MoveTable := (.node moves1_part_3945 moves1_part_3946)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3949 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3950 : MoveTable := (.node moves1_part_3948 moves1_part_3949)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3951 : MoveTable := (.node moves1_part_3947 moves1_part_3950)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3952 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3954 : MoveTable := (.node moves1_part_3952 moves1_part_3953)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3957 : MoveTable := (.node moves1_part_3955 moves1_part_3956)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3958 : MoveTable := (.node moves1_part_3954 moves1_part_3957)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3959 : MoveTable := (.node moves1_part_3951 moves1_part_3958)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3960 : MoveTable := (.node moves1_part_3944 moves1_part_3959)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3961 : MoveTable := (.node moves1_part_3929 moves1_part_3960)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3962 : MoveTable := (.node moves1_part_3898 moves1_part_3961)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3964 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3965 : MoveTable := (.node moves1_part_3963 moves1_part_3964)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3968 : MoveTable := (.node moves1_part_3966 moves1_part_3967)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3969 : MoveTable := (.node moves1_part_3965 moves1_part_3968)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3971 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3972 : MoveTable := (.node moves1_part_3970 moves1_part_3971)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3973 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3975 : MoveTable := (.node moves1_part_3973 moves1_part_3974)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3976 : MoveTable := (.node moves1_part_3972 moves1_part_3975)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3977 : MoveTable := (.node moves1_part_3969 moves1_part_3976)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3980 : MoveTable := (.node moves1_part_3978 moves1_part_3979)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3983 : MoveTable := (.node moves1_part_3981 moves1_part_3982)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3984 : MoveTable := (.node moves1_part_3980 moves1_part_3983)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3986 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3987 : MoveTable := (.node moves1_part_3985 moves1_part_3986)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3988 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3990 : MoveTable := (.node moves1_part_3988 moves1_part_3989)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3991 : MoveTable := (.node moves1_part_3987 moves1_part_3990)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3992 : MoveTable := (.node moves1_part_3984 moves1_part_3991)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3993 : MoveTable := (.node moves1_part_3977 moves1_part_3992)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3996 : MoveTable := (.node moves1_part_3994 moves1_part_3995)
/-- Generated certificate helper. -/
noncomputable def moves1_part_3997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_3999 : MoveTable := (.node moves1_part_3997 moves1_part_3998)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4000 : MoveTable := (.node moves1_part_3996 moves1_part_3999)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4003 : MoveTable := (.node moves1_part_4001 moves1_part_4002)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4006 : MoveTable := (.node moves1_part_4004 moves1_part_4005)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4007 : MoveTable := (.node moves1_part_4003 moves1_part_4006)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4008 : MoveTable := (.node moves1_part_4000 moves1_part_4007)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4009 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4011 : MoveTable := (.node moves1_part_4009 moves1_part_4010)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4014 : MoveTable := (.node moves1_part_4012 moves1_part_4013)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4015 : MoveTable := (.node moves1_part_4011 moves1_part_4014)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4018 : MoveTable := (.node moves1_part_4016 moves1_part_4017)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4021 : MoveTable := (.node moves1_part_4019 moves1_part_4020)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4022 : MoveTable := (.node moves1_part_4018 moves1_part_4021)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4023 : MoveTable := (.node moves1_part_4015 moves1_part_4022)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4024 : MoveTable := (.node moves1_part_4008 moves1_part_4023)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4025 : MoveTable := (.node moves1_part_3993 moves1_part_4024)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4027 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4028 : MoveTable := (.node moves1_part_4026 moves1_part_4027)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4031 : MoveTable := (.node moves1_part_4029 moves1_part_4030)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4032 : MoveTable := (.node moves1_part_4028 moves1_part_4031)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4035 : MoveTable := (.node moves1_part_4033 moves1_part_4034)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4038 : MoveTable := (.node moves1_part_4036 moves1_part_4037)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4039 : MoveTable := (.node moves1_part_4035 moves1_part_4038)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4040 : MoveTable := (.node moves1_part_4032 moves1_part_4039)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4042 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4043 : MoveTable := (.node moves1_part_4041 moves1_part_4042)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4046 : MoveTable := (.node moves1_part_4044 moves1_part_4045)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4047 : MoveTable := (.node moves1_part_4043 moves1_part_4046)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4050 : MoveTable := (.node moves1_part_4048 moves1_part_4049)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4053 : MoveTable := (.node moves1_part_4051 moves1_part_4052)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4054 : MoveTable := (.node moves1_part_4050 moves1_part_4053)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4055 : MoveTable := (.node moves1_part_4047 moves1_part_4054)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4056 : MoveTable := (.node moves1_part_4040 moves1_part_4055)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4059 : MoveTable := (.node moves1_part_4057 moves1_part_4058)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4060 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4062 : MoveTable := (.node moves1_part_4060 moves1_part_4061)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4063 : MoveTable := (.node moves1_part_4059 moves1_part_4062)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4066 : MoveTable := (.node moves1_part_4064 moves1_part_4065)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4067 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4069 : MoveTable := (.node moves1_part_4067 moves1_part_4068)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4070 : MoveTable := (.node moves1_part_4066 moves1_part_4069)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4071 : MoveTable := (.node moves1_part_4063 moves1_part_4070)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4074 : MoveTable := (.node moves1_part_4072 moves1_part_4073)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4075 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4077 : MoveTable := (.node moves1_part_4075 moves1_part_4076)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4078 : MoveTable := (.node moves1_part_4074 moves1_part_4077)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4081 : MoveTable := (.node moves1_part_4079 moves1_part_4080)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4082 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves1_part_4084 : MoveTable := (.node moves1_part_4082 moves1_part_4083)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4085 : MoveTable := (.node moves1_part_4081 moves1_part_4084)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4086 : MoveTable := (.node moves1_part_4078 moves1_part_4085)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4087 : MoveTable := (.node moves1_part_4071 moves1_part_4086)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4088 : MoveTable := (.node moves1_part_4056 moves1_part_4087)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4089 : MoveTable := (.node moves1_part_4025 moves1_part_4088)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4090 : MoveTable := (.node moves1_part_3962 moves1_part_4089)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4091 : MoveTable := (.node moves1_part_3835 moves1_part_4090)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4092 : MoveTable := (.node moves1_part_3580 moves1_part_4091)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4093 : MoveTable := (.node moves1_part_3069 moves1_part_4092)
/-- Generated certificate helper. -/
noncomputable def moves1_part_4094 : MoveTable := (.node moves1_part_2046 moves1_part_4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves1_part_4094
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
