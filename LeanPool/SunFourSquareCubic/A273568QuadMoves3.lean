/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568Field17
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Quad Moves3 -/

@[expose] public section

namespace Sun273568.Quad.Prune3
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Field



/-- The moves data for the quad moves3 construction. -/
noncomputable def moves3_part_0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0002 : MoveTable := (.node moves3_part_0000 moves3_part_0001)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1a88292f1c42b018a2238ec,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2, -2), (2, 1,
    -2), (2, -2, 1)), 0, 0x1b1a, 0x1897416a8890338404315af,
    0x31537090ebdb276999b8b63b26815940851e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0005 : MoveTable := (.node moves3_part_0003 moves3_part_0004)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0006 : MoveTable := (.node moves3_part_0002 moves3_part_0005)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0009 : MoveTable := (.node moves3_part_0007 moves3_part_0008)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0012 : MoveTable := (.node moves3_part_0010 moves3_part_0011)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0013 : MoveTable := (.node moves3_part_0009 moves3_part_0012)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0014 : MoveTable := (.node moves3_part_0006 moves3_part_0013)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0017 : MoveTable := (.node moves3_part_0015 moves3_part_0016)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0020 : MoveTable := (.node moves3_part_0018 moves3_part_0019)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0021 : MoveTable := (.node moves3_part_0017 moves3_part_0020)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0024 : MoveTable := (.node moves3_part_0022 moves3_part_0023)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0027 : MoveTable := (.node moves3_part_0025 moves3_part_0026)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0028 : MoveTable := (.node moves3_part_0024 moves3_part_0027)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0029 : MoveTable := (.node moves3_part_0021 moves3_part_0028)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0030 : MoveTable := (.node moves3_part_0014 moves3_part_0029)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0033 : MoveTable := (.node moves3_part_0031 moves3_part_0032)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0035 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0036 : MoveTable := (.node moves3_part_0034 moves3_part_0035)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0037 : MoveTable := (.node moves3_part_0033 moves3_part_0036)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0038 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0040 : MoveTable := (.node moves3_part_0038 moves3_part_0039)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0043 : MoveTable := (.node moves3_part_0041 moves3_part_0042)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0044 : MoveTable := (.node moves3_part_0040 moves3_part_0043)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0045 : MoveTable := (.node moves3_part_0037 moves3_part_0044)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0048 : MoveTable := (.node moves3_part_0046 moves3_part_0047)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0050 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0051 : MoveTable := (.node moves3_part_0049 moves3_part_0050)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0052 : MoveTable := (.node moves3_part_0048 moves3_part_0051)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0053 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0055 : MoveTable := (.node moves3_part_0053 moves3_part_0054)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0058 : MoveTable := (.node moves3_part_0056 moves3_part_0057)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0059 : MoveTable := (.node moves3_part_0055 moves3_part_0058)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0060 : MoveTable := (.node moves3_part_0052 moves3_part_0059)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0061 : MoveTable := (.node moves3_part_0045 moves3_part_0060)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0062 : MoveTable := (.node moves3_part_0030 moves3_part_0061)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b, 0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0065 : MoveTable := (.node moves3_part_0063 moves3_part_0064)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4, 0, 3)), 0x39, 0,
    0xc43b1e048caa83a285882d, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0067 : MoveTable := (.leaf (⟨7, 2, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (4, 3, 0)), 0xd2, 0, 0xe5438865b4608452f0b142,
    0x106a6927be71600c8a74192dd4ab6cf9d0be22⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0068 : MoveTable := (.node moves3_part_0066 moves3_part_0067)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0069 : MoveTable := (.node moves3_part_0065 moves3_part_0068)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0,
    0), (0, -4, 3), (0, 3, 4)), 0x4e, 0, 0x2110188111ca35392d42d8f,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0072 : MoveTable := (.node moves3_part_0070 moves3_part_0071)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0075 : MoveTable := (.node moves3_part_0073 moves3_part_0074)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0076 : MoveTable := (.node moves3_part_0072 moves3_part_0075)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0077 : MoveTable := (.node moves3_part_0069 moves3_part_0076)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0080 : MoveTable := (.node moves3_part_0078 moves3_part_0079)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0083 : MoveTable := (.node moves3_part_0081 moves3_part_0082)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0084 : MoveTable := (.node moves3_part_0080 moves3_part_0083)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0087 : MoveTable := (.node moves3_part_0085 moves3_part_0086)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0090 : MoveTable := (.node moves3_part_0088 moves3_part_0089)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0091 : MoveTable := (.node moves3_part_0087 moves3_part_0090)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0092 : MoveTable := (.node moves3_part_0084 moves3_part_0091)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0093 : MoveTable := (.node moves3_part_0077 moves3_part_0092)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0096 : MoveTable := (.node moves3_part_0094 moves3_part_0095)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0099 : MoveTable := (.node moves3_part_0097 moves3_part_0098)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0100 : MoveTable := (.node moves3_part_0096 moves3_part_0099)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0102 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0103 : MoveTable := (.node moves3_part_0101 moves3_part_0102)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0106 : MoveTable := (.node moves3_part_0104 moves3_part_0105)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0107 : MoveTable := (.node moves3_part_0103 moves3_part_0106)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0108 : MoveTable := (.node moves3_part_0100 moves3_part_0107)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0111 : MoveTable := (.node moves3_part_0109 moves3_part_0110)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0114 : MoveTable := (.node moves3_part_0112 moves3_part_0113)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0115 : MoveTable := (.node moves3_part_0111 moves3_part_0114)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0117 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0118 : MoveTable := (.node moves3_part_0116 moves3_part_0117)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0121 : MoveTable := (.node moves3_part_0119 moves3_part_0120)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0122 : MoveTable := (.node moves3_part_0118 moves3_part_0121)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0123 : MoveTable := (.node moves3_part_0115 moves3_part_0122)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0124 : MoveTable := (.node moves3_part_0108 moves3_part_0123)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0125 : MoveTable := (.node moves3_part_0093 moves3_part_0124)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0126 : MoveTable := (.node moves3_part_0062 moves3_part_0125)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0127 : MoveTable := (.leaf (⟨11, 1, (8,
    0, 0), ((15, 8, 0), (0, 0, 17), (8, -15, 0)), 0x78, 0x3362, 0,
    0x26d6488a1822fc5b9dbe4e974106aed650ea82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0128 : MoveTable := (.leaf (⟨9, 2, (8, 0, 0), ((15, 0, 8), (0, 17, 0),
    (-8, 0, 15)), 0x39, 0x1888d, 0, 0x19228db09b960edb26ba3984d1ea890fad8835⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0129 : MoveTable := (.node moves3_part_0127 moves3_part_0128)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0130 : MoveTable := (.leaf (⟨9, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8, 0, 15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0131 : MoveTable := (.leaf (⟨11, 1, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x26d7c4035124c49f37ef2d82af753220e15341⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0132 : MoveTable := (.node moves3_part_0130 moves3_part_0131)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0133 : MoveTable := (.node moves3_part_0129 moves3_part_0132)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0134 : MoveTable := (.leaf (⟨7, 4, (16, 0, 0), ((-1, -12, -12), (-12,
    9, -8), (-12, -8, 9)), 0x27, 0x1ab01,
    0, 0x1cc76598903bb34673c923a5555c30da5b9d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0135 : MoveTable := (.leaf (⟨8, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (12, 8, 9)), 0x72, 0x8ae2, 0, 0x43759540b0079e135845ab3234579257df33d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0136 : MoveTable := (.node moves3_part_0134 moves3_part_0135)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0137 : MoveTable := (.leaf (⟨8, 7, (1, 0, 0), ((1, -12, 12), (-12, -9,
    -8), (-12, 8, 9)), 0x8d, 0x851d, 0,
    0x4338181a2ace5b630aa713bc88f2e906ee79b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0138 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0139 : MoveTable := (.node moves3_part_0137 moves3_part_0138)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0140 : MoveTable := (.node moves3_part_0136 moves3_part_0139)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0141 : MoveTable := (.node moves3_part_0133 moves3_part_0140)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0142 : MoveTable := (.leaf (⟨11, 12, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (-12, -1, -12)), 0x63,
    0x1a868, 0, 0x24323f05d5235cd9cb4f5a643373b860700b8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0143 : MoveTable := (.leaf (⟨4, 12, (2, 0, 0), ((9, -12,
    8), (8, 12, 9), (-12, -1, 12)), 0x9c, 0x13948, 0, 0x72790b8a6ab1b656eea4cd6227b0dcf00704a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0144 : MoveTable := (.node moves3_part_0142 moves3_part_0143)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0145 : MoveTable := (.leaf (⟨0, 13, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12), (-12, -12, -1)), 0x1e, 0xb544,
    0, 0x73cecb0750957a30cb9d5cd593169a420817d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0146 : MoveTable := (.leaf (⟨3, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x180a59eadc74b3c27746385cd5c64c82d1107d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0147 : MoveTable := (.node moves3_part_0145 moves3_part_0146)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0148 : MoveTable := (.node moves3_part_0144 moves3_part_0147)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0149 : MoveTable := (.leaf (⟨3, 10, (15, 0, 0), ((-9, -8, 12), (8, 9,
    12), (12, -12, 1)), 0x1e, 0x2959, 0,
    0x1805ea3b53ed42f308bce076864933ab9e8c82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0150 : MoveTable := (.leaf (⟨0, 10, (15, 0, 0), ((-9, -8, -12), (8, 9,
    -12), (12, -12, -1)), 0x4b, 0x108e9, 0, 0xcd2f717aa96e15189dcf00b53271b35e9062⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0151 : MoveTable := (.node moves3_part_0149 moves3_part_0150)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0152 : MoveTable := (.leaf (⟨4, 12, (15, 0, 0), ((-9, -12, 8), (-8,
    12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x728d754c148f6993d72f3681ee1dcd0c50b80⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0153 : MoveTable := (.leaf (⟨11, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0154 : MoveTable := (.node moves3_part_0152 moves3_part_0153)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0155 : MoveTable := (.node moves3_part_0151 moves3_part_0154)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0156 : MoveTable := (.node moves3_part_0148 moves3_part_0155)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0157 : MoveTable := (.node moves3_part_0141 moves3_part_0156)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0158 : MoveTable := (.leaf (⟨0, 16, (0, 8, 0), ((-17, 0, 0), (0, 15,
    8), (0, 8, -15)),
    0x27, 0x254c1, 0, 0x39d6e74e8d6d2452eb26367808736002f4a8a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0159 : MoveTable := (.leaf (⟨1, 16, (0, 2, 0),
    ((-17, 0, 0), (0, -8, -15), (0, 15, -8)), 0xe4, 0x2c053, 0,
    0x3bcaba59b363ac2cf4da09704de20c1832992a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0160 : MoveTable := (.node moves3_part_0158 moves3_part_0159)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0161 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0162 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0163 : MoveTable := (.node moves3_part_0161 moves3_part_0162)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0164 : MoveTable := (.node moves3_part_0160 moves3_part_0163)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0167 : MoveTable := (.node moves3_part_0165 moves3_part_0166)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0169 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0170 : MoveTable := (.node moves3_part_0168 moves3_part_0169)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0171 : MoveTable := (.node moves3_part_0167 moves3_part_0170)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0172 : MoveTable := (.node moves3_part_0164 moves3_part_0171)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0173 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0175 : MoveTable := (.node moves3_part_0173 moves3_part_0174)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0178 : MoveTable := (.node moves3_part_0176 moves3_part_0177)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0179 : MoveTable := (.node moves3_part_0175 moves3_part_0178)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0182 : MoveTable := (.node moves3_part_0180 moves3_part_0181)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0184 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0185 : MoveTable := (.node moves3_part_0183 moves3_part_0184)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0186 : MoveTable := (.node moves3_part_0182 moves3_part_0185)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0187 : MoveTable := (.node moves3_part_0179 moves3_part_0186)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0188 : MoveTable := (.node moves3_part_0172 moves3_part_0187)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0189 : MoveTable := (.node moves3_part_0157 moves3_part_0188)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0190 : MoveTable := (.leaf (⟨11, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29), (-20, 21, 0)), 0xd2, 0x2c2c2,
    0x14c4bd6d31230181c809ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0191 : MoveTable := (.leaf (⟨9, 2, (11, 0, 0), ((-21, 0, -20), (0, 29,
    0), (20, 0,
    -21)), 0x93, 0x2c688, 0x1ab51d10745851bc0930824, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0192 : MoveTable := (.node moves3_part_0190 moves3_part_0191)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0193 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((21,
    0, -20), (0, 29, 0), (-20, 0, -21)), 0xc6, 0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0194 : MoveTable := (.leaf (⟨11, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (20, 21, 0)), 0x87, 0x2c419,
    0x14c844866ade943803114e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0195 : MoveTable := (.node moves3_part_0193 moves3_part_0194)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0196 : MoveTable := (.node moves3_part_0192 moves3_part_0195)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0197 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d, 0x1cd64064144cb395ea40520, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0198 : MoveTable := (.leaf (⟨10, 4, (19,
    0, 0), ((-3, -24, 16), (-24, 11, 12), (-16, -12, -21)), 0x93, 0x10665,
    0x1ca820a188de43992c5b402, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0199 : MoveTable := (.node moves3_part_0197 moves3_part_0198)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0200 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63, 0x18f185a78a8b03388b12408, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0201 : MoveTable := (.leaf (⟨7, 11, (10, 0,
    0), ((3, 16, -24), (-24, -12, -11), (-16, 21, 12)), 0x2d, 0x19942, 0x1a9008ef44226595c41858a,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0202 : MoveTable := (.node moves3_part_0200 moves3_part_0201)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0203 : MoveTable := (.node moves3_part_0199 moves3_part_0202)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0204 : MoveTable := (.node moves3_part_0196 moves3_part_0203)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0205 : MoveTable := (.leaf (⟨7, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16,
    21, 12)), 0x78, 0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0206 : MoveTable := (.leaf (⟨0, 6, (10, 0, 0), ((3, -16,
    -24), (16, 21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x168819b12284061d2578dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0207 : MoveTable := (.node moves3_part_0205 moves3_part_0206)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0208 : MoveTable := (.leaf (⟨10, 4, (10, 0, 0), ((3, -24, 16), (24,
    11, 12), (16, -12, -21)), 0xc6, 0x10b0b,
    0x1ca23c7109510624c7101ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0209 : MoveTable := (.leaf (⟨9, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21), (-24,
    -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0210 : MoveTable := (.node moves3_part_0208 moves3_part_0209)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0211 : MoveTable := (.node moves3_part_0207 moves3_part_0210)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0212 : MoveTable := (.leaf (⟨9, 18, (8,
    0, 0), ((11, -24, -12), (24, 3, 16), (-12, -16, 21)), 0x72, 0xd423, 0xa425f118967099c4830ad,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0213 : MoveTable := (.leaf (⟨7, 12, (21, 0, 0), ((-11, 24, -12), (24,
    3, -16), (12, 16, 21)), 0x72, 0x21558,
    0x1837ba09100ad204c889d4b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0214 : MoveTable := (.node moves3_part_0212 moves3_part_0213)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0215 : MoveTable := (.leaf (⟨3, 13, (21, 0, 0), ((-11, 12, 24), (24,
    16,
    3), (-12, 21, -16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0216 : MoveTable := (.leaf (⟨9, 13, (21, 0,
    0), ((-11, 12, -24), (24, 16, -3), (-12, 21, 16)), 0xe4, 0x1560c, 0x6d0218f23831488e55aa06,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0217 : MoveTable := (.node moves3_part_0215 moves3_part_0216)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0218 : MoveTable := (.node moves3_part_0214 moves3_part_0217)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0219 : MoveTable := (.node moves3_part_0211 moves3_part_0218)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0220 : MoveTable := (.node moves3_part_0204 moves3_part_0219)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0221 : MoveTable := (.leaf (⟨9, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3),
    (12, 21, 16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0222 : MoveTable := (.leaf (⟨3, 13, (8, 0, 0), ((11,
    12, 24), (-24, 16, 3), (12, 21, -16)), 0x4e, 0x2a80b, 0x1a30c48e63c083952232a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0223 : MoveTable := (.node moves3_part_0221 moves3_part_0222)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0224 : MoveTable := (.leaf (⟨7, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d, 0x210ea,
    0x183694024c1cf418245a8f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0225 : MoveTable := (.leaf (⟨9, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (12, -16, 21)), 0x8d, 0xd702, 0xa3ac438bd28238c169590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0226 : MoveTable := (.node moves3_part_0224 moves3_part_0225)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0227 : MoveTable := (.node moves3_part_0223 moves3_part_0226)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0228 : MoveTable := (.leaf (⟨5, 24,
    (18, 0, 0), ((21, -16, -12), (12, 24, -11), (-16, -3, -24)), 0xd2, 0x2b460,
    0xa12298e03da9889633a0d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0229 : MoveTable := (.leaf (⟨10, 26, (11, 0, 0), ((-21, 16, -12),
    (-16, -3, 24),
    (12, 24, 11)), 0x4b, 0xc15a, 0x6579d8e5096804029219b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0230 : MoveTable := (.node moves3_part_0228 moves3_part_0229)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0231 : MoveTable := (.leaf (⟨8, 27, (18, 0,
    0), ((21, -12, -16), (16, 24, 3), (12, -11, 24)), 0x63, 0x1560c, 0x64784c9729ab8a00261607,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0232 : MoveTable := (.leaf (⟨4, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3), (-12, 11, 24)), 0x63, 0x2909c,
    0xe0121c56a58a7c4235c0c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0233 : MoveTable := (.node moves3_part_0231 moves3_part_0232)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0234 : MoveTable := (.node moves3_part_0230 moves3_part_0233)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0235 : MoveTable := (.node moves3_part_0227 moves3_part_0234)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0236 : MoveTable := (.leaf (⟨4, 20, (11, 0, 0), ((-21, -12,
    16), (16, -24, 3), (12, 11, 24)), 0xc9, 0x298d0, 0xe05312d2b9021862f21a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0237 : MoveTable := (.leaf (⟨8,
    27, (11, 0, 0), ((-21, -12, -16), (-16, 24, 3), (-12, -11, 24)), 0xc9, 0x15843,
    0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0238 : MoveTable := (.node moves3_part_0236 moves3_part_0237)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0239 : MoveTable := (.leaf (⟨10, 26, (18, 0, 0), ((21, 16, -12), (16,
    -3,
    24), (-12, 24, 11)), 0xe1, 0xc4e8, 0x6542c4a730ef486008b4c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0240 : MoveTable := (.leaf (⟨5, 24, (11, 0, 0),
    ((-21, -16, -12), (-12, 24, -11), (16, -3, -24)), 0x87, 0x2b10a, 0xa14b5e0731441ac5181907,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0241 : MoveTable := (.node moves3_part_0239 moves3_part_0240)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0242 : MoveTable := (.node moves3_part_0238 moves3_part_0241)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0243 : MoveTable := (.leaf (⟨0, 28, (0, 11, 0), ((-29, 0, 0), (0, -21,
    -20), (0, -20, 21)),
    0xd8, 0x2508b, 0x21120c26288074316f729a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0244 : MoveTable := (.leaf (⟨1, 28, (0, 16, 0), ((-29, 0, 0), (0,
    20, 21), (0, -21, 20)), 0x1b, 0x2c2c2, 0x230118e3010a17b1686a5ca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0245 : MoveTable := (.node moves3_part_0243 moves3_part_0244)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0246 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0248 : MoveTable := (.node moves3_part_0246 moves3_part_0247)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0249 : MoveTable := (.node moves3_part_0245 moves3_part_0248)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0250 : MoveTable := (.node moves3_part_0242 moves3_part_0249)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0251 : MoveTable := (.node moves3_part_0235 moves3_part_0250)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0252 : MoveTable := (.node moves3_part_0220 moves3_part_0251)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0253 : MoveTable := (.node moves3_part_0189 moves3_part_0252)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0254 : MoveTable := (.node moves3_part_0126 moves3_part_0253)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x1cb0b4107a62c38864520a6, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0256 : MoveTable := (.leaf (⟨1, 1, (2, 0,
    0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0257 : MoveTable := (.node moves3_part_0255 moves3_part_0256)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0260 : MoveTable := (.node moves3_part_0258 moves3_part_0259)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0261 : MoveTable := (.node moves3_part_0257 moves3_part_0260)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0264 : MoveTable := (.node moves3_part_0262 moves3_part_0263)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0267 : MoveTable := (.node moves3_part_0265 moves3_part_0266)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0268 : MoveTable := (.node moves3_part_0264 moves3_part_0267)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0269 : MoveTable := (.node moves3_part_0261 moves3_part_0268)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0272 : MoveTable := (.node moves3_part_0270 moves3_part_0271)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0275 : MoveTable := (.node moves3_part_0273 moves3_part_0274)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0276 : MoveTable := (.node moves3_part_0272 moves3_part_0275)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0279 : MoveTable := (.node moves3_part_0277 moves3_part_0278)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0282 : MoveTable := (.node moves3_part_0280 moves3_part_0281)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0283 : MoveTable := (.node moves3_part_0279 moves3_part_0282)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0284 : MoveTable := (.node moves3_part_0276 moves3_part_0283)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0285 : MoveTable := (.node moves3_part_0269 moves3_part_0284)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0288 : MoveTable := (.node moves3_part_0286 moves3_part_0287)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0290 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0291 : MoveTable := (.node moves3_part_0289 moves3_part_0290)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0292 : MoveTable := (.node moves3_part_0288 moves3_part_0291)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0295 : MoveTable := (.node moves3_part_0293 moves3_part_0294)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0298 : MoveTable := (.node moves3_part_0296 moves3_part_0297)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0299 : MoveTable := (.node moves3_part_0295 moves3_part_0298)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0300 : MoveTable := (.node moves3_part_0292 moves3_part_0299)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0303 : MoveTable := (.node moves3_part_0301 moves3_part_0302)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0305 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0306 : MoveTable := (.node moves3_part_0304 moves3_part_0305)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0307 : MoveTable := (.node moves3_part_0303 moves3_part_0306)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0308 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0310 : MoveTable := (.node moves3_part_0308 moves3_part_0309)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0313 : MoveTable := (.node moves3_part_0311 moves3_part_0312)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0314 : MoveTable := (.node moves3_part_0310 moves3_part_0313)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0315 : MoveTable := (.node moves3_part_0307 moves3_part_0314)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0316 : MoveTable := (.node moves3_part_0300 moves3_part_0315)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0317 : MoveTable := (.node moves3_part_0285 moves3_part_0316)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0320 : MoveTable := (.node moves3_part_0318 moves3_part_0319)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0,
    0x8532182684e982a2b78c0e, 0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0322 : MoveTable := (.leaf (⟨3, 0, (3, 0,
    0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0323 : MoveTable := (.node moves3_part_0321 moves3_part_0322)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0324 : MoveTable := (.node moves3_part_0320 moves3_part_0323)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0,
    0), (0, -3, -4), (0, 4, -3)), 0x72, 0, 0x230118e3010a17b1686a5ca,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0327 : MoveTable := (.node moves3_part_0325 moves3_part_0326)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0330 : MoveTable := (.node moves3_part_0328 moves3_part_0329)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0331 : MoveTable := (.node moves3_part_0327 moves3_part_0330)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0332 : MoveTable := (.node moves3_part_0324 moves3_part_0331)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0335 : MoveTable := (.node moves3_part_0333 moves3_part_0334)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0338 : MoveTable := (.node moves3_part_0336 moves3_part_0337)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0339 : MoveTable := (.node moves3_part_0335 moves3_part_0338)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0342 : MoveTable := (.node moves3_part_0340 moves3_part_0341)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0345 : MoveTable := (.node moves3_part_0343 moves3_part_0344)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0346 : MoveTable := (.node moves3_part_0342 moves3_part_0345)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0347 : MoveTable := (.node moves3_part_0339 moves3_part_0346)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0348 : MoveTable := (.node moves3_part_0332 moves3_part_0347)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0351 : MoveTable := (.node moves3_part_0349 moves3_part_0350)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0354 : MoveTable := (.node moves3_part_0352 moves3_part_0353)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0355 : MoveTable := (.node moves3_part_0351 moves3_part_0354)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0358 : MoveTable := (.node moves3_part_0356 moves3_part_0357)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0361 : MoveTable := (.node moves3_part_0359 moves3_part_0360)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0362 : MoveTable := (.node moves3_part_0358 moves3_part_0361)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0363 : MoveTable := (.node moves3_part_0355 moves3_part_0362)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0366 : MoveTable := (.node moves3_part_0364 moves3_part_0365)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0369 : MoveTable := (.node moves3_part_0367 moves3_part_0368)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0370 : MoveTable := (.node moves3_part_0366 moves3_part_0369)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0373 : MoveTable := (.node moves3_part_0371 moves3_part_0372)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0376 : MoveTable := (.node moves3_part_0374 moves3_part_0375)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0377 : MoveTable := (.node moves3_part_0373 moves3_part_0376)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0378 : MoveTable := (.node moves3_part_0370 moves3_part_0377)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0379 : MoveTable := (.node moves3_part_0363 moves3_part_0378)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0380 : MoveTable := (.node moves3_part_0348 moves3_part_0379)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0381 : MoveTable := (.node moves3_part_0317 moves3_part_0380)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0382 : MoveTable := (.leaf (⟨4, 3, (9,
    0, 0), ((-15, -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0383 : MoveTable := (.leaf (⟨4, 3, (9, 0, 0), ((-15, 0, -8), (8, 0,
    -15), (0, 17, 0)), 0x63, 0xa8c5, 0, 0x1ee4862c83502ed745d939455e6691d76c0c19⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0384 : MoveTable := (.node moves3_part_0382 moves3_part_0383)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0385 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x1ee121b064429a709b2eabdb2cf234eeac8078⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0386 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, -8, 0), (-8, -15,
    0), (0, 0, 17)), 0xe1, 0x11163, 0, 0x1cf6b0414261121695e777a39ad75aa5306703⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0387 : MoveTable := (.node moves3_part_0385 moves3_part_0386)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0388 : MoveTable := (.node moves3_part_0384 moves3_part_0387)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0389 : MoveTable := (.leaf (⟨11, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x20dcf2888ca2d3ae4648cf52cf84b6b0b53bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0390 : MoveTable := (.leaf (⟨1, 5, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (-12, 9, 8)), 0x1b, 0x19aa0, 0, 0x2969381c0247ecb69b5c752f2662234bf2bd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0391 : MoveTable := (.node moves3_part_0389 moves3_part_0390)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0392 : MoveTable := (.leaf (⟨1, 6, (1, 0, 0), ((1, -12, 12), (-12, 8,
    9), (12, 9, 8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0393 : MoveTable := (.leaf (⟨11, 4, (16, 0, 0), ((-1, 12, 12), (-12,
    8,
    -9), (-12, -9, 8)), 0xe4, 0x1306c, 0, 0x20114714667b79a4c25dda855a9c1d6ae7696⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0394 : MoveTable := (.node moves3_part_0392 moves3_part_0393)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0395 : MoveTable := (.node moves3_part_0391 moves3_part_0394)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0396 : MoveTable := (.node moves3_part_0388 moves3_part_0395)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0397 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (12, 1, 12)), 0x36,
    0x19aa0, 0, 0x2632bb24dd614c5dea471874b752b0a26007ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0398 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, -12,
    8), (12, 1, -12), (8, 12, 9)), 0xc6, 0x2959, 0, 0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0399 : MoveTable := (.node moves3_part_0397 moves3_part_0398)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0400 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -8, -12), (8, -9,
    12), (12, 12, 1)), 0x1e, 0xb544, 0,
    0x73cecb0750957a30cb9d5cd593169a420817d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0401 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0, 0x222ceda8b33062c9d556ba7a5e6b2406f0243c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0402 : MoveTable := (.node moves3_part_0400 moves3_part_0401)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0403 : MoveTable := (.node moves3_part_0399 moves3_part_0402)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0404 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2, 0x10b0b, 0,
    0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0405 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -8, -12), (-8,
    -9, 12), (-12, 12, 1)), 0xb4, 0xb82a, 0, 0x73a928e81779e28f76610f148cd8a6daeac01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0406 : MoveTable := (.node moves3_part_0404 moves3_part_0405)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0407 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (-8, 12, 9)), 0x93, 0x22ec, 0,
    0x516db38d990c728bd91eba99283bbd7048381⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0408 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (-12, 1, 12)), 0x9c, 0x19115, 0, 0x263a42bb265c53b38853ef834456969a95f420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0409 : MoveTable := (.node moves3_part_0407 moves3_part_0408)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0410 : MoveTable := (.node moves3_part_0406 moves3_part_0409)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0411 : MoveTable := (.node moves3_part_0403 moves3_part_0410)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0412 : MoveTable := (.node moves3_part_0396 moves3_part_0411)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0413 : MoveTable := (.leaf (⟨0, 17, (0, 2, 0), ((-17, 0, 0), (0, -8,
    15), (0, -15,
    -8)), 0xe4, 0x2c053, 0, 0x3bc7d31365f70566a64eac59002e8886d220eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0414 : MoveTable := (.leaf (⟨0, 17, (0, 8, 0),
    ((-17, 0, 0), (0, 15, -8), (0, -8, -15)), 0xd8, 0x2521a, 0,
    0x39dc31fba4277aa556c94da0c643035c241167⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0415 : MoveTable := (.node moves3_part_0413 moves3_part_0414)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0416 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0417 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0418 : MoveTable := (.node moves3_part_0416 moves3_part_0417)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0419 : MoveTable := (.node moves3_part_0415 moves3_part_0418)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0422 : MoveTable := (.node moves3_part_0420 moves3_part_0421)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0424 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0425 : MoveTable := (.node moves3_part_0423 moves3_part_0424)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0426 : MoveTable := (.node moves3_part_0422 moves3_part_0425)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0427 : MoveTable := (.node moves3_part_0419 moves3_part_0426)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0428 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0430 : MoveTable := (.node moves3_part_0428 moves3_part_0429)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0433 : MoveTable := (.node moves3_part_0431 moves3_part_0432)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0434 : MoveTable := (.node moves3_part_0430 moves3_part_0433)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0437 : MoveTable := (.node moves3_part_0435 moves3_part_0436)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0439 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0440 : MoveTable := (.node moves3_part_0438 moves3_part_0439)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0441 : MoveTable := (.node moves3_part_0437 moves3_part_0440)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0442 : MoveTable := (.node moves3_part_0434 moves3_part_0441)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0443 : MoveTable := (.node moves3_part_0427 moves3_part_0442)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0444 : MoveTable := (.node moves3_part_0412 moves3_part_0443)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0445 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0446 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 0, 20), (-20, 0,
    21), (0, 29,
    0)), 0x36, 0x2c2c2, 0x1cf49970545070b04d20c05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0447 : MoveTable := (.node moves3_part_0445 moves3_part_0446)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0448 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21,
    0, 20), (20, 0, 21), (0, 29, 0)), 0x9c, 0x2c419, 0x1cf3a22a82cc96898128064, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0449 : MoveTable := (.leaf (⟨4,
    3, (11, 0, 0), ((-21, 20, 0), (20, 21, 0), (0, 0, 29)), 0xb4, 0x2508b,
    0x1ee8c0e64254b6b04101483, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0450 : MoveTable := (.node moves3_part_0448 moves3_part_0449)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0451 : MoveTable := (.node moves3_part_0447 moves3_part_0450)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0452 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 24, 16),
    (-24, 11, -12), (-16, -12, 21)), 0x93, 0x19115, 0x1a97c046044e82916e60d41, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0453 : MoveTable := (.leaf (⟨6, 8,
    (10, 0, 0), ((3, 24, -16), (-16, -12, -21), (24, -11, -12)), 0xc9, 0x14e5,
    0x1ae830838896629d4f42420, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0454 : MoveTable := (.node moves3_part_0452 moves3_part_0453)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0455 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 16, 24), (-24,
    -12,
    11), (-16, 21, -12)), 0x87, 0xb82a, 0x12d101e7820d12ac8e1b02a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0456 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0),
    ((-3, -16, 24), (16, -21, -12), (-24, -12, -11)), 0x4b, 0x8953, 0x1cd10ccc5c22479d4508109,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0457 : MoveTable := (.node moves3_part_0455 moves3_part_0456)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0458 : MoveTable := (.node moves3_part_0454 moves3_part_0457)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0459 : MoveTable := (.node moves3_part_0451 moves3_part_0458)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0460 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, -16, 24), (-16,
    -21, -12), (24,
    -12, -11)), 0xe1, 0x86ac, 0x1cd2460b618622a8ef4a001, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0461 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3,
    16, 24), (24, -12, 11), (16, 21, -12)), 0xd2, 0xb544, 0x12d899103bc027116550583, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0462 : MoveTable := (.node moves3_part_0460 moves3_part_0461)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0463 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (-24, -11, -12)), 0x63, 0x1b1a,
    0x1ae32c51191907a8e500528, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0464 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 24, 16), (24,
    11, -12), (16,
    -12, 21)), 0xc6, 0x19aa0, 0x1a941e2030a0f72c850a86c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0465 : MoveTable := (.node moves3_part_0463 moves3_part_0464)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0466 : MoveTable := (.node moves3_part_0462 moves3_part_0465)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0467 : MoveTable := (.leaf (⟨7, 19, (8,
    0, 0), ((11, -24, -12), (24, 3, 16), (12, 16, -21)), 0x27, 0x1422b, 0xb4a1d01854611de58b48c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0468 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, -24, 12), (24, 3,
    -16), (-12, -16, -21)), 0xd8, 0x29503,
    0x1404a22f10ceb3048e8158d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0469 : MoveTable := (.node moves3_part_0467 moves3_part_0468)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0470 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((11, -12, -24), (24,
    16,
    3), (12, -21, 16)), 0x1b, 0x2205d, 0x16070d2a41a0113ce56c584, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0471 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0),
    ((-11, 12, -24), (-24, -16, 3), (12, -21, -16)), 0x1b, 0xd0d4, 0xa1bd683a4517048663605,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0472 : MoveTable := (.node moves3_part_0470 moves3_part_0471)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0473 : MoveTable := (.node moves3_part_0469 moves3_part_0472)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0474 : MoveTable := (.node moves3_part_0466 moves3_part_0473)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0475 : MoveTable := (.node moves3_part_0459 moves3_part_0474)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0476 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, 12, -24), (24,
    -16, 3),
    (-12, -21, -16)), 0xe4, 0xd898, 0xa8892742de33102e2c1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0477 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0),
    ((-11, -12, -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x1600c0c85246e29de22322d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0478 : MoveTable := (.node moves3_part_0476 moves3_part_0477)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0479 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (12, -16, -21)),
    0x27, 0x29622, 0x14059c627c509710266b0b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0480 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (-12, 16, -21)), 0xd8, 0x14741, 0xb32823839092bce2611b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0481 : MoveTable := (.node moves3_part_0479 moves3_part_0480)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0482 : MoveTable := (.node moves3_part_0478 moves3_part_0481)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0483 : MoveTable := (.leaf (⟨10, 25, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (-16, -3, -24)), 0x87, 0x232a8,
    0x822adaf0398880543324f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0484 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, -16, 12), (-16,
    -3, 24),
    (-12, -24, -11)), 0xe1, 0xd702, 0x749548609ae1c42f31170, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0485 : MoveTable := (.node moves3_part_0483 moves3_part_0484)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0486 : MoveTable := (.leaf (⟨10, 25, (11, 0,
    0), ((-21, 12, 16), (-12, 11, -24), (-16, -24, -3)), 0x93, 0x1c445, 0x44680ac5a1ee8282349a27,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0487 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, 12, -16), (16,
    24, -3), (12, -11, -24)), 0x63,
    0x2909c, 0xe0121c56a58a7c4235c0c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0488 : MoveTable := (.node moves3_part_0486 moves3_part_0487)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0489 : MoveTable := (.node moves3_part_0485 moves3_part_0488)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0490 : MoveTable := (.node moves3_part_0482 moves3_part_0489)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0491 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0),
    ((21, 12, -16), (-16, 24, -3), (-12, -11, -24)), 0xc9, 0x298d0, 0xe05312d2b9021862f21a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0492 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 12, 16), (12,
    11, -24), (16, -24, -3)), 0xc6, 0x1ca0a,
    0x4473d0b6140d185503c4c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0493 : MoveTable := (.node moves3_part_0491 moves3_part_0492)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0494 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, -16, 12), (16,
    -3,
    24), (12, -24, -11)), 0x4b, 0xd423, 0x77344c428a97862382c86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0495 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0),
    ((21, 16, 12), (12, -24, 11), (16, -3, -24)), 0xd2, 0x23151, 0x82431c07b5651a83089d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0496 : MoveTable := (.node moves3_part_0494 moves3_part_0495)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0497 : MoveTable := (.node moves3_part_0493 moves3_part_0496)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0498 : MoveTable := (.leaf (⟨0, 29, (0, 16, 0), ((-29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0x1b,
    0x2c419, 0x23038466280446b92a63d0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0499 : MoveTable := (.leaf (⟨0, 29, (0, 11, 0), ((-29, 0, 0), (0, -21,
    20), (0, 20, 21)), 0x27, 0x2508b, 0x211194e2090c06a5ca7b168, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0500 : MoveTable := (.node moves3_part_0498 moves3_part_0499)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0501 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0503 : MoveTable := (.node moves3_part_0501 moves3_part_0502)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0504 : MoveTable := (.node moves3_part_0500 moves3_part_0503)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0505 : MoveTable := (.node moves3_part_0497 moves3_part_0504)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0506 : MoveTable := (.node moves3_part_0490 moves3_part_0505)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0507 : MoveTable := (.node moves3_part_0475 moves3_part_0506)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0508 : MoveTable := (.node moves3_part_0444 moves3_part_0507)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0509 : MoveTable := (.node moves3_part_0381 moves3_part_0508)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0510 : MoveTable := (.node moves3_part_0254 moves3_part_0509)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0512 : MoveTable := (.leaf (⟨10, 3, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x16e686004bd9111c8351506,
    0x2fa7c38d4c97db06a08d278128c7c8f6471588⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0513 : MoveTable := (.node moves3_part_0511 moves3_part_0512)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2),
    (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af,
    0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0515 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0516 : MoveTable := (.node moves3_part_0514 moves3_part_0515)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0517 : MoveTable := (.node moves3_part_0513 moves3_part_0516)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0520 : MoveTable := (.node moves3_part_0518 moves3_part_0519)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0523 : MoveTable := (.node moves3_part_0521 moves3_part_0522)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0524 : MoveTable := (.node moves3_part_0520 moves3_part_0523)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0525 : MoveTable := (.node moves3_part_0517 moves3_part_0524)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0528 : MoveTable := (.node moves3_part_0526 moves3_part_0527)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0531 : MoveTable := (.node moves3_part_0529 moves3_part_0530)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0532 : MoveTable := (.node moves3_part_0528 moves3_part_0531)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0535 : MoveTable := (.node moves3_part_0533 moves3_part_0534)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0538 : MoveTable := (.node moves3_part_0536 moves3_part_0537)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0539 : MoveTable := (.node moves3_part_0535 moves3_part_0538)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0540 : MoveTable := (.node moves3_part_0532 moves3_part_0539)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0541 : MoveTable := (.node moves3_part_0525 moves3_part_0540)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0544 : MoveTable := (.node moves3_part_0542 moves3_part_0543)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0546 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0547 : MoveTable := (.node moves3_part_0545 moves3_part_0546)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0548 : MoveTable := (.node moves3_part_0544 moves3_part_0547)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0549 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0551 : MoveTable := (.node moves3_part_0549 moves3_part_0550)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0554 : MoveTable := (.node moves3_part_0552 moves3_part_0553)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0555 : MoveTable := (.node moves3_part_0551 moves3_part_0554)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0556 : MoveTable := (.node moves3_part_0548 moves3_part_0555)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0559 : MoveTable := (.node moves3_part_0557 moves3_part_0558)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0561 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0562 : MoveTable := (.node moves3_part_0560 moves3_part_0561)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0563 : MoveTable := (.node moves3_part_0559 moves3_part_0562)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0564 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0566 : MoveTable := (.node moves3_part_0564 moves3_part_0565)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0569 : MoveTable := (.node moves3_part_0567 moves3_part_0568)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0570 : MoveTable := (.node moves3_part_0566 moves3_part_0569)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0571 : MoveTable := (.node moves3_part_0563 moves3_part_0570)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0572 : MoveTable := (.node moves3_part_0556 moves3_part_0571)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0573 : MoveTable := (.node moves3_part_0541 moves3_part_0572)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0, 3)), 0x39, 0, 0xe559068039a64c1f16082a, 0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0576 : MoveTable := (.node moves3_part_0574 moves3_part_0575)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0,
    0xc43b1e048caa83a285882d, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0578 : MoveTable := (.leaf (⟨11, 1, (2, 0,
    0), ((3, -4, 0), (0, 0, 5), (4, 3, 0)), 0x2d, 0, 0x867a4e562803845c812da1,
    0xe9dd4c8c5af9181658be6da69449339d141c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0579 : MoveTable := (.node moves3_part_0577 moves3_part_0578)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0580 : MoveTable := (.node moves3_part_0576 moves3_part_0579)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b, 0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0583 : MoveTable := (.node moves3_part_0581 moves3_part_0582)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0585 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0586 : MoveTable := (.node moves3_part_0584 moves3_part_0585)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0587 : MoveTable := (.node moves3_part_0583 moves3_part_0586)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0588 : MoveTable := (.node moves3_part_0580 moves3_part_0587)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0591 : MoveTable := (.node moves3_part_0589 moves3_part_0590)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0594 : MoveTable := (.node moves3_part_0592 moves3_part_0593)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0595 : MoveTable := (.node moves3_part_0591 moves3_part_0594)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0598 : MoveTable := (.node moves3_part_0596 moves3_part_0597)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0600 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0601 : MoveTable := (.node moves3_part_0599 moves3_part_0600)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0602 : MoveTable := (.node moves3_part_0598 moves3_part_0601)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0603 : MoveTable := (.node moves3_part_0595 moves3_part_0602)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0604 : MoveTable := (.node moves3_part_0588 moves3_part_0603)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0606 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0607 : MoveTable := (.node moves3_part_0605 moves3_part_0606)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0610 : MoveTable := (.node moves3_part_0608 moves3_part_0609)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0611 : MoveTable := (.node moves3_part_0607 moves3_part_0610)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0614 : MoveTable := (.node moves3_part_0612 moves3_part_0613)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0617 : MoveTable := (.node moves3_part_0615 moves3_part_0616)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0618 : MoveTable := (.node moves3_part_0614 moves3_part_0617)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0619 : MoveTable := (.node moves3_part_0611 moves3_part_0618)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0621 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0622 : MoveTable := (.node moves3_part_0620 moves3_part_0621)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0625 : MoveTable := (.node moves3_part_0623 moves3_part_0624)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0626 : MoveTable := (.node moves3_part_0622 moves3_part_0625)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0629 : MoveTable := (.node moves3_part_0627 moves3_part_0628)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0632 : MoveTable := (.node moves3_part_0630 moves3_part_0631)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0633 : MoveTable := (.node moves3_part_0629 moves3_part_0632)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0634 : MoveTable := (.node moves3_part_0626 moves3_part_0633)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0635 : MoveTable := (.node moves3_part_0619 moves3_part_0634)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0636 : MoveTable := (.node moves3_part_0604 moves3_part_0635)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0637 : MoveTable := (.node moves3_part_0573 moves3_part_0636)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0638 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15, -8, 0), (0, 0,
    17), (8, -15, 0)), 0x87,
    0x18561, 0, 0x1929b56500dd0be79dc59068bce9d508a15761⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0639 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((15, 0, 8),
    (0, -17, 0), (8, 0, -15)), 0xc6, 0x3855, 0, 0x26d5024f64483ee6c9c1f9736e0572d15a045a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0640 : MoveTable := (.node moves3_part_0638 moves3_part_0639)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0641 : MoveTable := (.leaf (⟨8, 2, (8, 0, 0), ((15, 0, -8), (0, -17,
    0), (-8, 0, -15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0642 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (8, 15, 0)), 0x78, 0x3362, 0, 0x24c740035966d41b16e76f922b543a62f0d762⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0643 : MoveTable := (.node moves3_part_0641 moves3_part_0642)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0644 : MoveTable := (.node moves3_part_0640 moves3_part_0643)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0645 : MoveTable := (.leaf (⟨7, 6, (16, 0, 0), ((-1, -12, -12), (12,
    8, -9), (-12, 9, -8)), 0xb1, 0x10b0b, 0,
    0x23ab6e678162a432a93111215363cf6ec6b9d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0646 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x616d4d703c4b8515964a28292c999ddbc735d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0647 : MoveTable := (.node moves3_part_0645 moves3_part_0646)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0648 : MoveTable := (.leaf (⟨7, 6, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0649 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (-12, -9, 8)), 0x4e, 0x10665, 0, 0x2312c0f35db58a1925661476e67b24a4ef358⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0650 : MoveTable := (.node moves3_part_0648 moves3_part_0649)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0651 : MoveTable := (.node moves3_part_0647 moves3_part_0650)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0652 : MoveTable := (.node moves3_part_0644 moves3_part_0651)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0653 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, -12, -8), (-12, -1,
    -12), (-8, -12, 9)), 0xc6,
    0xb82a, 0, 0x1c13ce89b5e59d55a85762523f10d818b10f86⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0654 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, 12,
    -8), (8, 12, 9), (-12, -1, 12)), 0x63, 0x8953, 0, 0xd82d57dd74ecd891e993299d941610f1f025⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0655 : MoveTable := (.node moves3_part_0653 moves3_part_0654)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0656 : MoveTable := (.leaf (⟨2, 12, (2, 0, 0), ((9, -8, -12), (8, -9,
    12), (-12, -12, -1)), 0x4b, 0x13305,
    0, 0x72c68917d4b47272db197dddd1061e611015c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0657 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x180a59eadc74b3c27746385cd5c64c82d1107d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0658 : MoveTable := (.node moves3_part_0656 moves3_part_0657)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0659 : MoveTable := (.node moves3_part_0655 moves3_part_0658)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0660 : MoveTable := (.leaf (⟨2, 10, (2, 0, 0), ((9, 8, -12), (-8, -9,
    -12), (-12, 12, -1)), 0x1e, 0x2959,
    0, 0x1805ea3b53ed42f308bce076864933ab9e8c82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0661 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, 8, 12), (-8,
    -9, 12), (-12, 12, 1)), 0x4b, 0x108e9, 0, 0xcd2f717aa96e15189dcf00b53271b35e9062⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0662 : MoveTable := (.node moves3_part_0660 moves3_part_0661)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0663 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x2e966d7a24f38955d6a35562f60c408f30f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0664 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12, 9), (-12, 1, 12)), 0x36, 0x1754, 0, 0x1a0d3b7555e0b4cba62473643c58652672f023⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0665 : MoveTable := (.node moves3_part_0663 moves3_part_0664)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0666 : MoveTable := (.node moves3_part_0662 moves3_part_0665)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0667 : MoveTable := (.node moves3_part_0659 moves3_part_0666)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0668 : MoveTable := (.node moves3_part_0652 moves3_part_0667)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0669 : MoveTable := (.leaf (⟨3, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)),
    0x4e, 0x25650, 0, 0x39d8eacd966ae25f683d30b60c307881351925⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0670 : MoveTable := (.leaf (⟨3, 16, (0, 15, 0),
    ((17, 0, 0), (0, 8, 15), (0, -15, 8)), 0xe4, 0x2c053, 0,
    0x3bcaba59b363ac2cf4da09704de20c1832992a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0671 : MoveTable := (.node moves3_part_0669 moves3_part_0670)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0672 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0673 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0674 : MoveTable := (.node moves3_part_0672 moves3_part_0673)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0675 : MoveTable := (.node moves3_part_0671 moves3_part_0674)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0678 : MoveTable := (.node moves3_part_0676 moves3_part_0677)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0680 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0681 : MoveTable := (.node moves3_part_0679 moves3_part_0680)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0682 : MoveTable := (.node moves3_part_0678 moves3_part_0681)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0683 : MoveTable := (.node moves3_part_0675 moves3_part_0682)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0684 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0686 : MoveTable := (.node moves3_part_0684 moves3_part_0685)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0689 : MoveTable := (.node moves3_part_0687 moves3_part_0688)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0690 : MoveTable := (.node moves3_part_0686 moves3_part_0689)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0693 : MoveTable := (.node moves3_part_0691 moves3_part_0692)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0695 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0696 : MoveTable := (.node moves3_part_0694 moves3_part_0695)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0697 : MoveTable := (.node moves3_part_0693 moves3_part_0696)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0698 : MoveTable := (.node moves3_part_0690 moves3_part_0697)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0699 : MoveTable := (.node moves3_part_0683 moves3_part_0698)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0700 : MoveTable := (.node moves3_part_0668 moves3_part_0699)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0701 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, 20, 0), (0, 0,
    29), (-20, 21, 0)), 0x2d, 0x2c419,
    0x1ab7218a29e3000d2f110c1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0702 : MoveTable := (.leaf (⟨2, 1, (11, 0, 0), ((-21, 0, -20), (0,
    -29, 0), (-20,
    0, 21)), 0x6c, 0x2c053, 0x14c691f04c5660206e28447, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0703 : MoveTable := (.node moves3_part_0701 moves3_part_0702)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0704 : MoveTable := (.leaf (⟨8, 2, (11, 0, 0),
    ((-21, 0, 20), (0, -29, 0), (20, 0, 21)), 0xc6, 0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0705 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (-20, -21, 0)), 0xd2, 0x2521a,
    0x16d8c0a7629c84bc03090c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0706 : MoveTable := (.node moves3_part_0704 moves3_part_0705)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0707 : MoveTable := (.node moves3_part_0703 moves3_part_0706)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0708 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c, 0x1ec6c4650c0ea311cb48900, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0709 : MoveTable := (.leaf (⟨7, 4, (10,
    0, 0), ((3, 24, -16), (24, -11, -12), (16, 12, 21)), 0x93, 0x10665, 0x1ca820a188de43992c5b402,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0710 : MoveTable := (.node moves3_part_0708 moves3_part_0709)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0711 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, -16, -24), (-16,
    21, -12), (24, 12, -11)),
    0xe1, 0x1a868, 0x14900565830f1220cd13c6e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0712 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, -16, 24),
    (24, 12, 11), (16, -21, -12)), 0x2d, 0x19942, 0x1a9008ef44226595c41858a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0713 : MoveTable := (.node moves3_part_0711 moves3_part_0712)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0714 : MoveTable := (.node moves3_part_0710 moves3_part_0713)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0715 : MoveTable := (.node moves3_part_0707 moves3_part_0714)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0716 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, 16, -24), (-16,
    -21, -12), (24, -12, -11)), 0x1e,
    0x1306c, 0x12a3c60c594013348873c62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0717 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, 16, 24), (24,
    -12,
    11), (16, 21, -12)), 0xd2, 0xb544, 0x12d899103bc027116550583, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0718 : MoveTable := (.node moves3_part_0716 moves3_part_0717)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0719 : MoveTable := (.leaf (⟨3, 9, (10,
    0, 0), ((3, -24, 16), (-16, 12, 21), (-24, -11, -12)), 0x36, 0x2959,
    0x18f3a830195b172cc400909, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0720 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, -24, -16), (24,
    11, -12), (16,
    -12, 21)), 0x39, 0x2a63, 0x14e79223286084b0e61340b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0721 : MoveTable := (.node moves3_part_0719 moves3_part_0720)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0722 : MoveTable := (.node moves3_part_0718 moves3_part_0721)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0723 : MoveTable := (.leaf (⟨4, 16, (21,
    0, 0), ((-11, 24, 12), (-12, -16, 21), (24, 3, 16)), 0x4e, 0x1c0a9, 0x4f6ad5008124199878b8a8,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0724 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16, -21), (-24, -3, 16)), 0xb1,
    0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0725 : MoveTable := (.node moves3_part_0723 moves3_part_0724)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0726 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, 12, 24),
    (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0727 : MoveTable := (.leaf (⟨9, 12,
    (8, 0, 0), ((11, -12, 24), (-24, -16, 3), (-12, 21, 16)), 0xb1, 0xc615,
    0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0728 : MoveTable := (.node moves3_part_0726 moves3_part_0727)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0729 : MoveTable := (.node moves3_part_0725 moves3_part_0728)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0730 : MoveTable := (.node moves3_part_0722 moves3_part_0729)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0731 : MoveTable := (.node moves3_part_0715 moves3_part_0730)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0732 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0),
    ((-11, -12, 24), (24, -16, 3), (-12, -21, -16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0733 : MoveTable := (.leaf (⟨9, 12, (8, 0, 0), ((11, 12, 24), (-24,
    16, 3), (-12, -21, 16)), 0x1b, 0x21a13,
    0x183140af6b809311013ae2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0734 : MoveTable := (.node moves3_part_0732 moves3_part_0733)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0735 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16,
    21), (24, -3, 16)), 0xe4, 0x232a8, 0x1e249020541ab61c66438b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0736 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0),
    ((11, 24, 12), (-12, 16, -21), (-24, 3, 16)), 0x1b, 0x5313, 0x4933c618b1ab2a88071d10, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0737 : MoveTable := (.node moves3_part_0735 moves3_part_0736)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0738 : MoveTable := (.node moves3_part_0734 moves3_part_0737)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0739 : MoveTable := (.leaf (⟨2, 26, (18, 0, 0), ((21, -16, -12), (16,
    3, 24), (-12, -24, 11)), 0x1e,
    0x210ea, 0xa33bdcc1290b80121234d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0740 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, -16, 12), (-12,
    -24, -11), (16, 3, -24)), 0x87, 0x5313, 0x4669d2b40dca0c40c215f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0741 : MoveTable := (.node moves3_part_0739 moves3_part_0740)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0742 : MoveTable := (.leaf (⟨9, 25,
    (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x44680ac5a1ee8282349a27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0743 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, -12, 16), (16,
    24, -3), (12,
    -11, -24)), 0x9c, 0x2a644, 0x830bd265396d44440640a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0744 : MoveTable := (.node moves3_part_0742 moves3_part_0743)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0745 : MoveTable := (.node moves3_part_0741 moves3_part_0744)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0746 : MoveTable := (.node moves3_part_0738 moves3_part_0745)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0747 : MoveTable := (.leaf (⟨9,
    25, (18, 0, 0), ((21, 12, -16), (12, 11, 24), (16, -24, 3)), 0x39, 0x23a42,
    0x827b9682b1a008e0a39a29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0748 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12,
    11, -24)), 0xc9, 0x15843, 0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0749 : MoveTable := (.node moves3_part_0747 moves3_part_0748)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0750 : MoveTable := (.leaf (⟨2, 20, (18, 0, 0),
    ((21, 16, -12), (-16, 3, -24), (-12, 24, 11)), 0x4b, 0xd423, 0x77344c428a97862382c86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0751 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11), (16, -3, -24)), 0x78, 0x28711,
    0xc2729034ada703031815e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0752 : MoveTable := (.node moves3_part_0750 moves3_part_0751)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0753 : MoveTable := (.node moves3_part_0749 moves3_part_0752)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0754 : MoveTable := (.leaf (⟨3, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x2112840438c465a1ec525cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0755 : MoveTable := (.leaf (⟨3, 28, (0,
    13, 0), ((29, 0, 0), (0, -20, -21), (0, 21, -20)), 0x1b, 0x2c2c2, 0x230118e3010a17b1686a5ca,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0756 : MoveTable := (.node moves3_part_0754 moves3_part_0755)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0759 : MoveTable := (.node moves3_part_0757 moves3_part_0758)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0760 : MoveTable := (.node moves3_part_0756 moves3_part_0759)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0761 : MoveTable := (.node moves3_part_0753 moves3_part_0760)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0762 : MoveTable := (.node moves3_part_0746 moves3_part_0761)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0763 : MoveTable := (.node moves3_part_0731 moves3_part_0762)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0764 : MoveTable := (.node moves3_part_0700 moves3_part_0763)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0765 : MoveTable := (.node moves3_part_0637 moves3_part_0764)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2,
    -2, 1)), 0, 0x1a225, 0x16e03c316b20938c44428c5, 0x2fa6ca1d7af8905038b4eb138d4416cd963905⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2, -1)), 0, 0x1035c,
    0x10d48e0152df1014c271187, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0768 : MoveTable := (.node moves3_part_0766 moves3_part_0767)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0769 : MoveTable := (.leaf (⟨3, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0770 : MoveTable := (.leaf (⟨7, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0771 : MoveTable := (.node moves3_part_0769 moves3_part_0770)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0772 : MoveTable := (.node moves3_part_0768 moves3_part_0771)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0775 : MoveTable := (.node moves3_part_0773 moves3_part_0774)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0778 : MoveTable := (.node moves3_part_0776 moves3_part_0777)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0779 : MoveTable := (.node moves3_part_0775 moves3_part_0778)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0780 : MoveTable := (.node moves3_part_0772 moves3_part_0779)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0783 : MoveTable := (.node moves3_part_0781 moves3_part_0782)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0786 : MoveTable := (.node moves3_part_0784 moves3_part_0785)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0787 : MoveTable := (.node moves3_part_0783 moves3_part_0786)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0790 : MoveTable := (.node moves3_part_0788 moves3_part_0789)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0793 : MoveTable := (.node moves3_part_0791 moves3_part_0792)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0794 : MoveTable := (.node moves3_part_0790 moves3_part_0793)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0795 : MoveTable := (.node moves3_part_0787 moves3_part_0794)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0796 : MoveTable := (.node moves3_part_0780 moves3_part_0795)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0799 : MoveTable := (.node moves3_part_0797 moves3_part_0798)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0801 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0802 : MoveTable := (.node moves3_part_0800 moves3_part_0801)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0803 : MoveTable := (.node moves3_part_0799 moves3_part_0802)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0804 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0806 : MoveTable := (.node moves3_part_0804 moves3_part_0805)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0809 : MoveTable := (.node moves3_part_0807 moves3_part_0808)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0810 : MoveTable := (.node moves3_part_0806 moves3_part_0809)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0811 : MoveTable := (.node moves3_part_0803 moves3_part_0810)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0814 : MoveTable := (.node moves3_part_0812 moves3_part_0813)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0816 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0817 : MoveTable := (.node moves3_part_0815 moves3_part_0816)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0818 : MoveTable := (.node moves3_part_0814 moves3_part_0817)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0819 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0821 : MoveTable := (.node moves3_part_0819 moves3_part_0820)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0824 : MoveTable := (.node moves3_part_0822 moves3_part_0823)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0825 : MoveTable := (.node moves3_part_0821 moves3_part_0824)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0826 : MoveTable := (.node moves3_part_0818 moves3_part_0825)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0827 : MoveTable := (.node moves3_part_0811 moves3_part_0826)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0828 : MoveTable := (.node moves3_part_0796 moves3_part_0827)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0, -3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0831 : MoveTable := (.node moves3_part_0829 moves3_part_0830)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503, 0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0834 : MoveTable := (.node moves3_part_0832 moves3_part_0833)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0835 : MoveTable := (.node moves3_part_0831 moves3_part_0834)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x230118e3010a17b1686a5ca, 0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0837 : MoveTable := (.leaf (⟨3, 5, (0, 3,
    0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0838 : MoveTable := (.node moves3_part_0836 moves3_part_0837)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0841 : MoveTable := (.node moves3_part_0839 moves3_part_0840)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0842 : MoveTable := (.node moves3_part_0838 moves3_part_0841)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0843 : MoveTable := (.node moves3_part_0835 moves3_part_0842)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0846 : MoveTable := (.node moves3_part_0844 moves3_part_0845)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0849 : MoveTable := (.node moves3_part_0847 moves3_part_0848)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0850 : MoveTable := (.node moves3_part_0846 moves3_part_0849)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0853 : MoveTable := (.node moves3_part_0851 moves3_part_0852)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0856 : MoveTable := (.node moves3_part_0854 moves3_part_0855)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0857 : MoveTable := (.node moves3_part_0853 moves3_part_0856)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0858 : MoveTable := (.node moves3_part_0850 moves3_part_0857)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0859 : MoveTable := (.node moves3_part_0843 moves3_part_0858)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0862 : MoveTable := (.node moves3_part_0860 moves3_part_0861)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0865 : MoveTable := (.node moves3_part_0863 moves3_part_0864)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0866 : MoveTable := (.node moves3_part_0862 moves3_part_0865)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0869 : MoveTable := (.node moves3_part_0867 moves3_part_0868)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0872 : MoveTable := (.node moves3_part_0870 moves3_part_0871)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0873 : MoveTable := (.node moves3_part_0869 moves3_part_0872)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0874 : MoveTable := (.node moves3_part_0866 moves3_part_0873)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0877 : MoveTable := (.node moves3_part_0875 moves3_part_0876)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0880 : MoveTable := (.node moves3_part_0878 moves3_part_0879)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0881 : MoveTable := (.node moves3_part_0877 moves3_part_0880)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0884 : MoveTable := (.node moves3_part_0882 moves3_part_0883)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0887 : MoveTable := (.node moves3_part_0885 moves3_part_0886)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0888 : MoveTable := (.node moves3_part_0884 moves3_part_0887)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0889 : MoveTable := (.node moves3_part_0881 moves3_part_0888)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0890 : MoveTable := (.node moves3_part_0874 moves3_part_0889)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0891 : MoveTable := (.node moves3_part_0859 moves3_part_0890)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0892 : MoveTable := (.node moves3_part_0828 moves3_part_0891)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0893 : MoveTable := (.leaf (⟨8, 3, (9,
    0, 0), ((-15, -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0894 : MoveTable := (.leaf (⟨10, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8, 0, 15)), 0xc6, 0x3855, 0, 0x26d5024f64483ee6c9c1f9736e0572d15a045a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0895 : MoveTable := (.node moves3_part_0893 moves3_part_0894)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0896 : MoveTable := (.leaf (⟨3, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8, 0, 15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0897 : MoveTable := (.leaf (⟨4, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x23094c22399ee5ab7ae769542738215ac1dae0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0898 : MoveTable := (.node moves3_part_0896 moves3_part_0897)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0899 : MoveTable := (.node moves3_part_0895 moves3_part_0898)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0900 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x62b3a8a604e0c4ea98c16d418ba23ef2de79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0901 : MoveTable := (.leaf (⟨4, 6, (16, 0, 0), ((-1, -12, 12), (12,
    -9,
    -8), (-12, -8, -9)), 0x27, 0x108e9, 0, 0x237dd7513406965148c18a3a76471676d771c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0902 : MoveTable := (.node moves3_part_0900 moves3_part_0901)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0903 : MoveTable := (.leaf (⟨11, 5, (16, 0, 0), ((-1, 12, -12), (-12,
    8, 9), (12, 9, 8)), 0xe4, 0x19115, 0,
    0x220603c27523b9b3b176fa450c3656aed797⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0904 : MoveTable := (.leaf (⟨3, 7, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9), (-12, -9, 8)), 0x1b, 0x86ac, 0, 0x430a80e3d994825b35e2357ea46ba085e7779⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0905 : MoveTable := (.node moves3_part_0903 moves3_part_0904)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0906 : MoveTable := (.node moves3_part_0902 moves3_part_0905)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0907 : MoveTable := (.node moves3_part_0899 moves3_part_0906)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0908 : MoveTable := (.leaf (⟨11, 13, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (12, 1, 12)), 0x36,
    0x19aa0, 0, 0x2632bb24dd614c5dea471874b752b0a26007ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0909 : MoveTable := (.leaf (⟨3, 9, (2, 0, 0), ((9, -12,
    8), (-12, -1, 12), (8, 12, 9)), 0x6c, 0x1ab01, 0, 0x4f91915b5f13a6d2ce2c90716390694d0f467⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0910 : MoveTable := (.node moves3_part_0908 moves3_part_0909)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0911 : MoveTable := (.leaf (⟨0, 12, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12), (12, 12, 1)), 0x4b, 0x13305, 0,
    0x72c68917d4b47272db197dddd1061e611015c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0912 : MoveTable := (.leaf (⟨10, 9, (2, 0, 0), ((9, -8, 12), (-12,
    -12,
    1), (8, -9, -12)), 0x2d, 0x1306c, 0, 0x1e2bd666c4ac85b21b25389d65a55381119c3d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0913 : MoveTable := (.node moves3_part_0911 moves3_part_0912)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0914 : MoveTable := (.node moves3_part_0910 moves3_part_0913)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0915 : MoveTable := (.leaf (⟨5, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87, 0x8953, 0,
    0x2013e5b74b3583736ba3e6470e2554ad5e8900⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0916 : MoveTable := (.leaf (⟨6, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12, -12, -1)), 0x1e, 0x8ae2, 0, 0xddab5072eb7e9139958d11311379f14e1461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0917 : MoveTable := (.node moves3_part_0915 moves3_part_0916)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0918 : MoveTable := (.leaf (⟨5, 10, (2, 0, 0), ((9, 12, -8), (-8, 12,
    9), (-12, 1, -12)), 0x9c, 0x10665, 0,
    0xc7ee9ab2d519a0fc816f872721ab4d220ba3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0919 : MoveTable := (.leaf (⟨4, 9, (15, 0, 0), ((-9, -12, -8), (12,
    -1,
    -12), (-8, 12, -9)), 0xc6, 0x13305, 0, 0x1e2c4ed7456462438b4b29b5341a8e5c53f461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0920 : MoveTable := (.node moves3_part_0918 moves3_part_0919)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0921 : MoveTable := (.node moves3_part_0917 moves3_part_0920)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0922 : MoveTable := (.node moves3_part_0914 moves3_part_0921)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0923 : MoveTable := (.node moves3_part_0907 moves3_part_0922)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0924 : MoveTable := (.leaf (⟨2, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4,
    0x2c053, 0, 0x3bc7d31365f70566a64eac59002e8886d220eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0925 : MoveTable := (.leaf (⟨3, 17, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0, 0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0926 : MoveTable := (.node moves3_part_0924 moves3_part_0925)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0927 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0928 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0929 : MoveTable := (.node moves3_part_0927 moves3_part_0928)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0930 : MoveTable := (.node moves3_part_0926 moves3_part_0929)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0931 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0933 : MoveTable := (.node moves3_part_0931 moves3_part_0932)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0936 : MoveTable := (.node moves3_part_0934 moves3_part_0935)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0937 : MoveTable := (.node moves3_part_0933 moves3_part_0936)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0938 : MoveTable := (.node moves3_part_0930 moves3_part_0937)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0941 : MoveTable := (.node moves3_part_0939 moves3_part_0940)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0943 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0944 : MoveTable := (.node moves3_part_0942 moves3_part_0943)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0945 : MoveTable := (.node moves3_part_0941 moves3_part_0944)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0946 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0948 : MoveTable := (.node moves3_part_0946 moves3_part_0947)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0951 : MoveTable := (.node moves3_part_0949 moves3_part_0950)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0952 : MoveTable := (.node moves3_part_0948 moves3_part_0951)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0953 : MoveTable := (.node moves3_part_0945 moves3_part_0952)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0954 : MoveTable := (.node moves3_part_0938 moves3_part_0953)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0955 : MoveTable := (.node moves3_part_0923 moves3_part_0954)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0956 : MoveTable := (.leaf (⟨8, 0, (18, 0, 0), ((21, 20, 0),
    (20, -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x1286b1ee216300894b018e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0957 : MoveTable := (.leaf (⟨10, 1, (18,
    0, 0), ((21, 0, 20), (0, 29, 0), (20, 0, -21)), 0x6c, 0x2c053, 0x14c691f04c5660206e28447,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0958 : MoveTable := (.node moves3_part_0956 moves3_part_0957)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0959 : MoveTable := (.leaf (⟨3, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0960 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650, 0x1098c0857b9ac52c22198e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0961 : MoveTable := (.node moves3_part_0959 moves3_part_0960)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0962 : MoveTable := (.node moves3_part_0958 moves3_part_0961)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0963 : MoveTable := (.leaf (⟨8, 9,
    (19, 0, 0), ((-3, -24, -16), (16, 12, -21), (24, -11, 12)), 0x63, 0x1035c,
    0x1ec6c4650c0ea311cb48900, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0964 : MoveTable := (.leaf (⟨10, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12, 21),
    (-24, 11, 12)), 0xc9, 0x14e5, 0x1ae830838896629d4f42420, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0965 : MoveTable := (.node moves3_part_0963 moves3_part_0964)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0966 : MoveTable := (.leaf (⟨6, 7, (10, 0,
    0), ((3, 16, 24), (16, -21, 12), (-24, -12, 11)), 0xe1, 0x1a868, 0x14900565830f1220cd13c6e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0967 : MoveTable := (.leaf (⟨9, 5, (19, 0, 0), ((-3, -16, 24), (-24,
    -12, -11), (16, -21, -12)), 0x87,
    0x1b1a, 0x16f188a97460469d060054c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0968 : MoveTable := (.node moves3_part_0966 moves3_part_0967)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0969 : MoveTable := (.node moves3_part_0965 moves3_part_0968)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0970 : MoveTable := (.node moves3_part_0962 moves3_part_0969)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0971 : MoveTable := (.leaf (⟨6, 11, (19, 0, 0),
    ((-3, 16, -24), (24, -12, -11), (16, 21, 12)), 0x78, 0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0972 : MoveTable := (.leaf (⟨2, 10, (10, 0, 0), ((3, -16, -24), (-24,
    12, -11), (16, 21, -12)), 0x87, 0x13305,
    0x10c81d313380179544589a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0973 : MoveTable := (.node moves3_part_0971 moves3_part_0972)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0974 : MoveTable := (.leaf (⟨4, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12,
    -21), (24, 11, 12)), 0x36, 0x2959, 0x18f3a830195b172cc400909, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0975 : MoveTable := (.leaf (⟨7, 8, (19, 0, 0),
    ((-3, 24, 16), (16, -12, 21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0976 : MoveTable := (.node moves3_part_0974 moves3_part_0975)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0977 : MoveTable := (.node moves3_part_0973 moves3_part_0976)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0978 : MoveTable := (.leaf (⟨4, 15, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (24, 3, 16)), 0xb1,
    0x466a, 0x28531b010dc7015648a4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0979 : MoveTable := (.leaf (⟨0, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (24, 3, -16)), 0xb1, 0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0980 : MoveTable := (.node moves3_part_0978 moves3_part_0979)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0981 : MoveTable := (.leaf (⟨7, 16,
    (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (24, 16, 3)), 0x72, 0x2340d,
    0x1e2505a9592001b0c774505, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0982 : MoveTable := (.leaf (⟨8, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16, 3),
    (-12, 21, 16)), 0xb1, 0xc615, 0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0983 : MoveTable := (.node moves3_part_0981 moves3_part_0982)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0984 : MoveTable := (.node moves3_part_0980 moves3_part_0983)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0985 : MoveTable := (.node moves3_part_0977 moves3_part_0984)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0986 : MoveTable := (.node moves3_part_0970 moves3_part_0985)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0987 : MoveTable := (.leaf (⟨9, 19, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (-12, -21, -16)), 0xb1, 0x14a58,
    0xb805064a9c33944f2458d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0988 : MoveTable := (.leaf (⟨7, 15, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16), (24,
    -16, -3)), 0x72, 0x20a99, 0x1011c0ec7284d2156033e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0989 : MoveTable := (.node moves3_part_0987 moves3_part_0988)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0990 : MoveTable := (.leaf (⟨1, 15, (21, 0, 0),
    ((-11, -24, 12), (12, -16, -21), (-24, 3, -16)), 0x1b, 0x2046b, 0x10171c436c14c590057a4d1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0991 : MoveTable := (.leaf (⟨5, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16, -21), (-24, 3, 16)), 0xe4,
    0x1d508, 0x2e2a0028ad4c334e3491f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0992 : MoveTable := (.node moves3_part_0990 moves3_part_0991)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0993 : MoveTable := (.node moves3_part_0989 moves3_part_0992)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0994 : MoveTable := (.leaf (⟨3, 20, (18, 0, 0), ((21, -16,
    -12), (-16, -3, -24), (-12, -24, 11)), 0xb4, 0x29622, 0xe02a50a131cd88de132c90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0995 : MoveTable := (.leaf (⟨3, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3, -24), (-12, -24, -11)), 0xb4, 0x14741,
    0x6411696858f1c04e39551, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0996 : MoveTable := (.node moves3_part_0994 moves3_part_0995)
/-- Generated certificate helper. -/
noncomputable def moves3_part_0997 : MoveTable := (.leaf (⟨7, 26, (18, 0, 0), ((21, -12, -16), (16,
    24,
    3), (-12, 11, -24)), 0x36, 0xc615, 0x65708e87ad8a8240169226, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0998 : MoveTable := (.leaf (⟨9, 22, (18, 0, 0),
    ((21, -12, 16), (-12, 11, 24), (-16, -24, 3)), 0x93, 0x202d5, 0xe11a9667b1286c002744a4,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_0999 : MoveTable := (.node moves3_part_0997 moves3_part_0998)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1000 : MoveTable := (.node moves3_part_0996 moves3_part_0999)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1001 : MoveTable := (.node moves3_part_0993 moves3_part_1000)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1002 : MoveTable := (.leaf (⟨5, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12,
    -11, -24)), 0x63, 0x21a13, 0xa3629eb3a1c2006093122d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1003 : MoveTable := (.leaf (⟨6, 20, (18, 0, 0), ((21,
    12, 16), (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x7629a97144808df1240cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1004 : MoveTable := (.node moves3_part_1002 moves3_part_1003)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1005 : MoveTable := (.leaf (⟨9, 21, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x67b02d4ac8870a038a8a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1006 : MoveTable := (.leaf (⟨10, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11), (16,
    -3, -24)), 0x78, 0x28711, 0xc2729034ada703031815e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1007 : MoveTable := (.node moves3_part_1005 moves3_part_1006)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1008 : MoveTable := (.node moves3_part_1004 moves3_part_1007)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1009 : MoveTable := (.leaf (⟨2, 28, (0,
    16, 0), ((29, 0, 0), (0, 20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x2112840438c465a1ec525cd,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1010 : MoveTable := (.leaf (⟨3, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21), (0, 21, -20)), 0xb1, 0x2521a,
    0x211110a0198e14a9ae5bd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1011 : MoveTable := (.node moves3_part_1009 moves3_part_1010)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1014 : MoveTable := (.node moves3_part_1012 moves3_part_1013)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1015 : MoveTable := (.node moves3_part_1011 moves3_part_1014)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1016 : MoveTable := (.node moves3_part_1008 moves3_part_1015)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1017 : MoveTable := (.node moves3_part_1001 moves3_part_1016)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1018 : MoveTable := (.node moves3_part_0986 moves3_part_1017)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1019 : MoveTable := (.node moves3_part_0955 moves3_part_1018)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1020 : MoveTable := (.node moves3_part_0892 moves3_part_1019)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1021 : MoveTable := (.node moves3_part_0765 moves3_part_1020)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1022 : MoveTable := (.node moves3_part_0510 moves3_part_1021)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1023 : MoveTable := (.leaf (⟨2, 2,
    (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1025 : MoveTable := (.node moves3_part_1023 moves3_part_1024)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1a88292f1c42b018a2238ec,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1028 : MoveTable := (.node moves3_part_1026 moves3_part_1027)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1029 : MoveTable := (.node moves3_part_1025 moves3_part_1028)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1032 : MoveTable := (.node moves3_part_1030 moves3_part_1031)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1035 : MoveTable := (.node moves3_part_1033 moves3_part_1034)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1036 : MoveTable := (.node moves3_part_1032 moves3_part_1035)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1037 : MoveTable := (.node moves3_part_1029 moves3_part_1036)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1040 : MoveTable := (.node moves3_part_1038 moves3_part_1039)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1043 : MoveTable := (.node moves3_part_1041 moves3_part_1042)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1044 : MoveTable := (.node moves3_part_1040 moves3_part_1043)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1047 : MoveTable := (.node moves3_part_1045 moves3_part_1046)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1050 : MoveTable := (.node moves3_part_1048 moves3_part_1049)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1051 : MoveTable := (.node moves3_part_1047 moves3_part_1050)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1052 : MoveTable := (.node moves3_part_1044 moves3_part_1051)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1053 : MoveTable := (.node moves3_part_1037 moves3_part_1052)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1056 : MoveTable := (.node moves3_part_1054 moves3_part_1055)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1059 : MoveTable := (.node moves3_part_1057 moves3_part_1058)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1060 : MoveTable := (.node moves3_part_1056 moves3_part_1059)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1061 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1063 : MoveTable := (.node moves3_part_1061 moves3_part_1062)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1066 : MoveTable := (.node moves3_part_1064 moves3_part_1065)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1067 : MoveTable := (.node moves3_part_1063 moves3_part_1066)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1068 : MoveTable := (.node moves3_part_1060 moves3_part_1067)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1071 : MoveTable := (.node moves3_part_1069 moves3_part_1070)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1074 : MoveTable := (.node moves3_part_1072 moves3_part_1073)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1075 : MoveTable := (.node moves3_part_1071 moves3_part_1074)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1076 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1078 : MoveTable := (.node moves3_part_1076 moves3_part_1077)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1081 : MoveTable := (.node moves3_part_1079 moves3_part_1080)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1082 : MoveTable := (.node moves3_part_1078 moves3_part_1081)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1083 : MoveTable := (.node moves3_part_1075 moves3_part_1082)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1084 : MoveTable := (.node moves3_part_1068 moves3_part_1083)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1085 : MoveTable := (.node moves3_part_1053 moves3_part_1084)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1088 : MoveTable := (.node moves3_part_1086 moves3_part_1087)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4, 0, 3)), 0xc6, 0,
    0xa722d03700cd8262f6044a, 0xc84de98d58f92380c1c9502b77caf57378451⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1090 : MoveTable := (.leaf (⟨8, 0, (3, 0, 0),
    ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1091 : MoveTable := (.node moves3_part_1089 moves3_part_1090)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1092 : MoveTable := (.node moves3_part_1088 moves3_part_1091)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0x21138045304647ad884b54e, 0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1095 : MoveTable := (.node moves3_part_1093 moves3_part_1094)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1098 : MoveTable := (.node moves3_part_1096 moves3_part_1097)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1099 : MoveTable := (.node moves3_part_1095 moves3_part_1098)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1100 : MoveTable := (.node moves3_part_1092 moves3_part_1099)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1103 : MoveTable := (.node moves3_part_1101 moves3_part_1102)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1106 : MoveTable := (.node moves3_part_1104 moves3_part_1105)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1107 : MoveTable := (.node moves3_part_1103 moves3_part_1106)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1110 : MoveTable := (.node moves3_part_1108 moves3_part_1109)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1112 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1113 : MoveTable := (.node moves3_part_1111 moves3_part_1112)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1114 : MoveTable := (.node moves3_part_1110 moves3_part_1113)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1115 : MoveTable := (.node moves3_part_1107 moves3_part_1114)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1116 : MoveTable := (.node moves3_part_1100 moves3_part_1115)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1118 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1119 : MoveTable := (.node moves3_part_1117 moves3_part_1118)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1122 : MoveTable := (.node moves3_part_1120 moves3_part_1121)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1123 : MoveTable := (.node moves3_part_1119 moves3_part_1122)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1126 : MoveTable := (.node moves3_part_1124 moves3_part_1125)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1129 : MoveTable := (.node moves3_part_1127 moves3_part_1128)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1130 : MoveTable := (.node moves3_part_1126 moves3_part_1129)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1131 : MoveTable := (.node moves3_part_1123 moves3_part_1130)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1133 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1134 : MoveTable := (.node moves3_part_1132 moves3_part_1133)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1137 : MoveTable := (.node moves3_part_1135 moves3_part_1136)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1138 : MoveTable := (.node moves3_part_1134 moves3_part_1137)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1141 : MoveTable := (.node moves3_part_1139 moves3_part_1140)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1144 : MoveTable := (.node moves3_part_1142 moves3_part_1143)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1145 : MoveTable := (.node moves3_part_1141 moves3_part_1144)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1146 : MoveTable := (.node moves3_part_1138 moves3_part_1145)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1147 : MoveTable := (.node moves3_part_1131 moves3_part_1146)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1148 : MoveTable := (.node moves3_part_1116 moves3_part_1147)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1149 : MoveTable := (.node moves3_part_1085 moves3_part_1148)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1150 : MoveTable := (.leaf (⟨3, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b,
    0x11728, 0, 0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1151 : MoveTable := (.leaf (⟨6, 0, (8, 0, 0), ((15, 0, 8),
    (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0, 0x211309d37c8e1eeaaaa2f9b2e1896a099b8076⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1152 : MoveTable := (.node moves3_part_1150 moves3_part_1151)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1153 : MoveTable := (.leaf (⟨9, 1, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (-8, 0, -15)), 0x39, 0x1888d, 0,
    0x1b3029f28b064cf5363e2fcd98b05baa8a083a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1154 : MoveTable := (.leaf (⟨1, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0x192838602adb3322d8ef3375129a49df10eea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1155 : MoveTable := (.node moves3_part_1153 moves3_part_1154)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1156 : MoveTable := (.node moves3_part_1152 moves3_part_1155)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1157 : MoveTable := (.leaf (⟨7, 5, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (-12, 9, -8)), 0x4e, 0xbb10, 0,
    0x40d4b0980c81dbec56ccee5a8d943291bd79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1158 : MoveTable := (.leaf (⟨4, 5, (16, 0, 0), ((-1, -12, 12), (-12,
    9,
    8), (12, 8, 9)), 0xd8, 0xb82a, 0, 0x408609a0c8696d8fb73e6541a8b8a999af6fc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1159 : MoveTable := (.node moves3_part_1157 moves3_part_1158)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1160 : MoveTable := (.leaf (⟨3, 5, (16, 0, 0), ((-1, 12, -12), (-12,
    -9, -8), (12, -8, -9)), 0x27, 0xb544, 0,
    0x4048e41d13102cdeed9ecdcb1515d0c8e5fb5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1161 : MoveTable := (.leaf (⟨10, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1162 : MoveTable := (.node moves3_part_1160 moves3_part_1161)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1163 : MoveTable := (.node moves3_part_1159 moves3_part_1162)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1164 : MoveTable := (.node moves3_part_1156 moves3_part_1163)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1165 : MoveTable := (.leaf (⟨7, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c,
    0x8ae2, 0, 0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1166 : MoveTable := (.leaf (⟨3, 15, (15, 0, 0), ((-9, 12,
    -8), (-12, -1, 12), (-8, -12, -9)), 0xc6, 0x2959, 0,
    0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1167 : MoveTable := (.node moves3_part_1165 moves3_part_1166)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1168 : MoveTable := (.leaf (⟨2, 13, (2, 0, 0), ((9, -8, -12),
    (8, -9, 12), (12, 12, 1)), 0x1e, 0xb544, 0, 0x73cecb0750957a30cb9d5cd593169a420817d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1169 : MoveTable := (.leaf (⟨10, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0,
    0x222ceda8b33062c9d556ba7a5e6b2406f0243c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1170 : MoveTable := (.node moves3_part_1168 moves3_part_1169)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1171 : MoveTable := (.node moves3_part_1167 moves3_part_1170)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1172 : MoveTable := (.leaf (⟨0, 14, (15, 0, 0), ((-9,
    -8, 12), (-12, 12, -1), (8, 9, 12)), 0x87, 0x8953, 0,
    0x2013e5b74b3583736ba3e6470e2554ad5e8900⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1173 : MoveTable := (.leaf (⟨10, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12, -12, -1)), 0x1e, 0x8ae2, 0, 0xddab5072eb7e9139958d11311379f14e1461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1174 : MoveTable := (.node moves3_part_1172 moves3_part_1173)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1175 : MoveTable := (.leaf (⟨9, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (8, -12, -9)), 0xc6, 0x14e5, 0,
    0x3065f19d1d2d7ac9c99a9b916a3b3951403a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1176 : MoveTable := (.leaf (⟨7, 13, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (12, -1, -12)), 0x9c, 0x19115, 0, 0x263a42bb265c53b38853ef834456969a95f420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1177 : MoveTable := (.node moves3_part_1175 moves3_part_1176)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1178 : MoveTable := (.node moves3_part_1174 moves3_part_1177)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1179 : MoveTable := (.node moves3_part_1171 moves3_part_1178)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1180 : MoveTable := (.node moves3_part_1164 moves3_part_1179)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1181 : MoveTable := (.leaf (⟨5, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, -15, -8)), 0x1b,
    0x2c688, 0, 0x3bc86eec9e28f2db493572a68c517041259d04⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1182 : MoveTable := (.leaf (⟨4, 17, (0, 9, 0), ((17, 0,
    0), (0, -15, 8), (0, 8, 15)), 0xd8, 0x2521a, 0, 0x39dc31fba4277aa556c94da0c643035c241167⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1183 : MoveTable := (.node moves3_part_1181 moves3_part_1182)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1185 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1186 : MoveTable := (.node moves3_part_1184 moves3_part_1185)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1187 : MoveTable := (.node moves3_part_1183 moves3_part_1186)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1188 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1190 : MoveTable := (.node moves3_part_1188 moves3_part_1189)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1193 : MoveTable := (.node moves3_part_1191 moves3_part_1192)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1194 : MoveTable := (.node moves3_part_1190 moves3_part_1193)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1195 : MoveTable := (.node moves3_part_1187 moves3_part_1194)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1198 : MoveTable := (.node moves3_part_1196 moves3_part_1197)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1200 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1201 : MoveTable := (.node moves3_part_1199 moves3_part_1200)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1202 : MoveTable := (.node moves3_part_1198 moves3_part_1201)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1203 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1205 : MoveTable := (.node moves3_part_1203 moves3_part_1204)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1208 : MoveTable := (.node moves3_part_1206 moves3_part_1207)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1209 : MoveTable := (.node moves3_part_1205 moves3_part_1208)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1210 : MoveTable := (.node moves3_part_1202 moves3_part_1209)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1211 : MoveTable := (.node moves3_part_1195 moves3_part_1210)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1212 : MoveTable := (.node moves3_part_1180 moves3_part_1211)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1213 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((21, 20, 0),
    (-20, 21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1214 : MoveTable := (.leaf (⟨6, 3, (11,
    0, 0), ((-21, 0, -20), (20, 0, -21), (0, 29, 0)), 0x63, 0x254c1, 0x1ee41d515c1261342c28c04,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1215 : MoveTable := (.node moves3_part_1213 moves3_part_1214)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1216 : MoveTable := (.leaf (⟨9, 1, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (20, 0, 21)), 0x93,
    0x2508b, 0x18a2360f8a4cb401c328827, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1217 : MoveTable := (.leaf (⟨1, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29),
    (20, 21, 0)), 0x87, 0x2c419, 0x14c844866ade943803114e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1218 : MoveTable := (.node moves3_part_1216 moves3_part_1217)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1219 : MoveTable := (.node moves3_part_1215 moves3_part_1218)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1220 : MoveTable := (.leaf (⟨9, 9,
    (10, 0, 0), ((3, 24, 16), (-16, -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0x1ec6c4650c0ea311cb48900, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1221 : MoveTable := (.leaf (⟨6, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11, -12), (16,
    12, 21)), 0x93, 0x10665, 0x1ca820a188de43992c5b402, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1222 : MoveTable := (.node moves3_part_1220 moves3_part_1221)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1223 : MoveTable := (.leaf (⟨4, 6, (19, 0, 0),
    ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0, 0x168009448b4d02a4ec0b86f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1224 : MoveTable := (.leaf (⟨4, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (-24, -12, -11)), 0xb4,
    0x13948, 0x12a080ab64227411a610dee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1225 : MoveTable := (.node moves3_part_1223 moves3_part_1224)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1226 : MoveTable := (.node moves3_part_1222 moves3_part_1225)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1227 : MoveTable := (.node moves3_part_1219 moves3_part_1226)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1228 : MoveTable := (.leaf (⟨10, 11, (19, 0, 0),
    ((-3, 16, -24), (24, -12, -11), (16, 21, 12)), 0x78, 0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1229 : MoveTable := (.leaf (⟨3, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11), (-16, -21, 12)), 0x87, 0x13305,
    0x10c81d313380179544589a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1230 : MoveTable := (.node moves3_part_1228 moves3_part_1229)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1231 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11,
    -12), (16, -12, -21)), 0x6c, 0x13948, 0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1232 : MoveTable := (.leaf (⟨8, 11, (10, 0,
    0), ((3, -24, -16), (-24, -11, 12), (-16, 12, -21)), 0xc6, 0x19aa0, 0x1a941e2030a0f72c850a86c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1233 : MoveTable := (.node moves3_part_1231 moves3_part_1232)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1234 : MoveTable := (.node moves3_part_1230 moves3_part_1233)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1235 : MoveTable := (.leaf (⟨8, 15, (21, 0, 0), ((-11, 24, 12), (12,
    16, -21), (-24, -3,
    -16)), 0xb1, 0x466a, 0x28531b010dc7015648a4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1236 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((11, -24,
    12), (12, 16, 21), (-24, -3, 16)), 0x1b, 0x23151, 0x1e25b60a0048930cec895c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1237 : MoveTable := (.node moves3_part_1235 moves3_part_1236)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1238 : MoveTable := (.leaf (⟨11, 18, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (-12, 21, -16)), 0x4e, 0x2909c,
    0x14078d0b49e220b8c4641a5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1239 : MoveTable := (.leaf (⟨3, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16, 3),
    (-12, 21, 16)), 0xb1, 0xc615, 0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1240 : MoveTable := (.node moves3_part_1238 moves3_part_1239)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1241 : MoveTable := (.node moves3_part_1237 moves3_part_1240)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1242 : MoveTable := (.node moves3_part_1234 moves3_part_1241)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1243 : MoveTable := (.node moves3_part_1227 moves3_part_1242)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1244 : MoveTable := (.leaf (⟨2, 12, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (12, 21, 16)), 0x4e, 0xca83,
    0x6c809e573520218283c56a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1245 : MoveTable := (.leaf (⟨10, 15, (21, 0, 0), ((-11, -12, -24),
    (12, 21, -16),
    (-24, 16, 3)), 0x72, 0x20a99, 0x1011c0ec7284d2156033e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1246 : MoveTable := (.node moves3_part_1244 moves3_part_1245)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1247 : MoveTable := (.leaf (⟨11, 16, (21, 0,
    0), ((-11, -24, 12), (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8, 0x1e249020541ab61c66438b1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1248 : MoveTable := (.leaf (⟨9, 15, (8, 0, 0), ((11, 24, 12), (-12,
    16, -21), (24, -3, -16)), 0x4e, 0x454b,
    0x283b8628358a22ca079931, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1249 : MoveTable := (.node moves3_part_1247 moves3_part_1248)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1250 : MoveTable := (.node moves3_part_1246 moves3_part_1249)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1251 : MoveTable := (.leaf (⟨0, 24, (11, 0, 0), ((-21, 16, 12),
    (-12, -24, 11), (16, 3, 24)), 0xd2, 0x2b460, 0xa12298e03da9889633a0d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1252 : MoveTable := (.leaf (⟨4, 25,
    (11, 0, 0), ((-21, 16, -12), (-12, -24, -11), (-16, -3, 24)), 0x2d, 0x1c350,
    0x44595ed7010c0c06a31d31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1253 : MoveTable := (.node moves3_part_1251 moves3_part_1252)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1254 : MoveTable := (.leaf (⟨7, 25, (18, 0, 0), ((21, -12, -16), (12,
    -11,
    24), (16, 24, 3)), 0x93, 0x1c445, 0x44680ac5a1ee8282349a27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1255 : MoveTable := (.leaf (⟨8, 20, (18, 0, 0),
    ((21, -12, 16), (-16, -24, 3), (-12, 11, 24)), 0x63, 0x2909c, 0xe0121c56a58a7c4235c0c4,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1256 : MoveTable := (.node moves3_part_1254 moves3_part_1255)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1257 : MoveTable := (.node moves3_part_1253 moves3_part_1256)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1258 : MoveTable := (.node moves3_part_1250 moves3_part_1257)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1259 : MoveTable := (.leaf (⟨7, 23, (11, 0, 0), ((-21, -12, 16), (12,
    11, 24), (-16,
    24, -3)), 0x93, 0x2885a, 0xc24a1ae3a9630822c2920f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1260 : MoveTable := (.leaf (⟨4, 21, (11, 0, 0), ((-21,
    -12, -16), (16, -24, -3), (-12, -11, 24)), 0x63, 0x14a58, 0x66ad887902910dd02c4ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1261 : MoveTable := (.node moves3_part_1259 moves3_part_1260)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1262 : MoveTable := (.leaf (⟨6, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d,
    0x1d062, 0x256a40f6388a58e22820c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1263 : MoveTable := (.leaf (⟨2, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0xc2729034ada703031815e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1264 : MoveTable := (.node moves3_part_1262 moves3_part_1263)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1265 : MoveTable := (.node moves3_part_1261 moves3_part_1264)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1266 : MoveTable := (.leaf (⟨5, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0x2302080530c27525cd5a1ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1267 : MoveTable := (.leaf (⟨4, 29, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20), (0,
    -20, -21)), 0x27, 0x2508b, 0x211194e2090c06a5ca7b168, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1268 : MoveTable := (.node moves3_part_1266 moves3_part_1267)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1269 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1271 : MoveTable := (.node moves3_part_1269 moves3_part_1270)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1272 : MoveTable := (.node moves3_part_1268 moves3_part_1271)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1273 : MoveTable := (.node moves3_part_1265 moves3_part_1272)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1274 : MoveTable := (.node moves3_part_1258 moves3_part_1273)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1275 : MoveTable := (.node moves3_part_1243 moves3_part_1274)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1276 : MoveTable := (.node moves3_part_1212 moves3_part_1275)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1277 : MoveTable := (.node moves3_part_1149 moves3_part_1276)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x1cb0b4107a62c38864520a6, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1279 : MoveTable := (.leaf (⟨6, 1, (2, 0,
    0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1280 : MoveTable := (.node moves3_part_1278 moves3_part_1279)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1a88292f1c42b018a2238ec,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1283 : MoveTable := (.node moves3_part_1281 moves3_part_1282)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1284 : MoveTable := (.node moves3_part_1280 moves3_part_1283)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1287 : MoveTable := (.node moves3_part_1285 moves3_part_1286)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1290 : MoveTable := (.node moves3_part_1288 moves3_part_1289)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1291 : MoveTable := (.node moves3_part_1287 moves3_part_1290)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1292 : MoveTable := (.node moves3_part_1284 moves3_part_1291)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1295 : MoveTable := (.node moves3_part_1293 moves3_part_1294)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1298 : MoveTable := (.node moves3_part_1296 moves3_part_1297)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1299 : MoveTable := (.node moves3_part_1295 moves3_part_1298)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1302 : MoveTable := (.node moves3_part_1300 moves3_part_1301)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1305 : MoveTable := (.node moves3_part_1303 moves3_part_1304)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1306 : MoveTable := (.node moves3_part_1302 moves3_part_1305)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1307 : MoveTable := (.node moves3_part_1299 moves3_part_1306)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1308 : MoveTable := (.node moves3_part_1292 moves3_part_1307)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1311 : MoveTable := (.node moves3_part_1309 moves3_part_1310)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1313 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1314 : MoveTable := (.node moves3_part_1312 moves3_part_1313)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1315 : MoveTable := (.node moves3_part_1311 moves3_part_1314)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1316 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1318 : MoveTable := (.node moves3_part_1316 moves3_part_1317)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1321 : MoveTable := (.node moves3_part_1319 moves3_part_1320)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1322 : MoveTable := (.node moves3_part_1318 moves3_part_1321)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1323 : MoveTable := (.node moves3_part_1315 moves3_part_1322)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1326 : MoveTable := (.node moves3_part_1324 moves3_part_1325)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1328 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1329 : MoveTable := (.node moves3_part_1327 moves3_part_1328)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1330 : MoveTable := (.node moves3_part_1326 moves3_part_1329)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1331 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1333 : MoveTable := (.node moves3_part_1331 moves3_part_1332)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1336 : MoveTable := (.node moves3_part_1334 moves3_part_1335)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1337 : MoveTable := (.node moves3_part_1333 moves3_part_1336)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1338 : MoveTable := (.node moves3_part_1330 moves3_part_1337)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1339 : MoveTable := (.node moves3_part_1323 moves3_part_1338)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1340 : MoveTable := (.node moves3_part_1308 moves3_part_1339)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1343 : MoveTable := (.node moves3_part_1341 moves3_part_1342)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0,
    0x8532182684e982a2b78c0e, 0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1345 : MoveTable := (.leaf (⟨10, 0, (3, 0,
    0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1346 : MoveTable := (.node moves3_part_1344 moves3_part_1345)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1347 : MoveTable := (.node moves3_part_1343 moves3_part_1346)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec, 0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1350 : MoveTable := (.node moves3_part_1348 moves3_part_1349)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1353 : MoveTable := (.node moves3_part_1351 moves3_part_1352)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1354 : MoveTable := (.node moves3_part_1350 moves3_part_1353)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1355 : MoveTable := (.node moves3_part_1347 moves3_part_1354)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1358 : MoveTable := (.node moves3_part_1356 moves3_part_1357)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1361 : MoveTable := (.node moves3_part_1359 moves3_part_1360)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1362 : MoveTable := (.node moves3_part_1358 moves3_part_1361)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1365 : MoveTable := (.node moves3_part_1363 moves3_part_1364)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1367 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1368 : MoveTable := (.node moves3_part_1366 moves3_part_1367)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1369 : MoveTable := (.node moves3_part_1365 moves3_part_1368)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1370 : MoveTable := (.node moves3_part_1362 moves3_part_1369)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1371 : MoveTable := (.node moves3_part_1355 moves3_part_1370)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1373 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1374 : MoveTable := (.node moves3_part_1372 moves3_part_1373)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1377 : MoveTable := (.node moves3_part_1375 moves3_part_1376)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1378 : MoveTable := (.node moves3_part_1374 moves3_part_1377)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1381 : MoveTable := (.node moves3_part_1379 moves3_part_1380)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1384 : MoveTable := (.node moves3_part_1382 moves3_part_1383)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1385 : MoveTable := (.node moves3_part_1381 moves3_part_1384)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1386 : MoveTable := (.node moves3_part_1378 moves3_part_1385)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1388 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1389 : MoveTable := (.node moves3_part_1387 moves3_part_1388)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1392 : MoveTable := (.node moves3_part_1390 moves3_part_1391)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1393 : MoveTable := (.node moves3_part_1389 moves3_part_1392)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1396 : MoveTable := (.node moves3_part_1394 moves3_part_1395)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1399 : MoveTable := (.node moves3_part_1397 moves3_part_1398)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1400 : MoveTable := (.node moves3_part_1396 moves3_part_1399)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1401 : MoveTable := (.node moves3_part_1393 moves3_part_1400)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1402 : MoveTable := (.node moves3_part_1386 moves3_part_1401)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1403 : MoveTable := (.node moves3_part_1371 moves3_part_1402)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1404 : MoveTable := (.node moves3_part_1340 moves3_part_1403)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1405 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b,
    0x11728, 0, 0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1406 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15, 0,
    -8), (8, 0, -15), (0, 17, 0)), 0x63, 0xa8c5, 0, 0x1ee4862c83502ed745d939455e6691d76c0c19⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1407 : MoveTable := (.node moves3_part_1405 moves3_part_1406)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1408 : MoveTable := (.leaf (⟨5, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x1ee121b064429a709b2eabdb2cf234eeac8078⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1409 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0x192838602adb3322d8ef3375129a49df10eea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1410 : MoveTable := (.node moves3_part_1408 moves3_part_1409)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1411 : MoveTable := (.node moves3_part_1407 moves3_part_1410)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1412 : MoveTable := (.leaf (⟨5, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x20dcf2888ca2d3ae4648cf52cf84b6b0b53bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1413 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (-12, -8, -9)), 0x72, 0x8ae2, 0, 0x43759540b0079e135845ab3234579257df33d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1414 : MoveTable := (.node moves3_part_1412 moves3_part_1413)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1415 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, -12, 12), (-12, 8,
    9), (-12, -9, -8)), 0x4e, 0x1754, 0,
    0x62505c0b1e8c4c26dc2eb1d3cd245ca4e6fb9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1416 : MoveTable := (.leaf (⟨11, 7, (16, 0, 0), ((-1, 12, 12), (12,
    -8,
    9), (12, 9, -8)), 0x1b, 0x86ac, 0, 0x430a80e3d994825b35e2357ea46ba085e7779⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1417 : MoveTable := (.node moves3_part_1415 moves3_part_1416)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1418 : MoveTable := (.node moves3_part_1414 moves3_part_1417)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1419 : MoveTable := (.node moves3_part_1411 moves3_part_1418)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1420 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1421 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, 12, -8), (-8,
    -12, -9), (12, 1, -12)), 0x9c, 0x13948, 0, 0x72790b8a6ab1b656eea4cd6227b0dcf00704a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1422 : MoveTable := (.node moves3_part_1420 moves3_part_1421)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1423 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -8, -12), (12, 12,
    1), (-8, 9, -12)), 0x78, 0x1754, 0,
    0x30d612c6dcf99928fdacdcb5552895c30091d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1424 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0), ((-9, 8, -12), (-8, 9,
    12), (12, 12, -1)), 0x1e, 0x1a225, 0, 0x243d6224abe854b9b935babbee083b0331281c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1425 : MoveTable := (.node moves3_part_1423 moves3_part_1424)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1426 : MoveTable := (.node moves3_part_1422 moves3_part_1425)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1427 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, -8, 12), (-8,
    -9, -12), (12, -12, 1)), 0xb4, 0x1ab01,
    0, 0x2432d1f52471a5f6c6cb5c99858744377e0142⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1428 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (-12, 12, 1)), 0xe1, 0x13a21, 0, 0x72a16af89358eacd66e52e0ccec822fbe2802⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1429 : MoveTable := (.node moves3_part_1427 moves3_part_1428)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1430 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0), ((-9, -12, 8), (-8,
    12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x728d754c148f6993d72f3681ee1dcd0c50b80⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1431 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (-12, 1, 12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1432 : MoveTable := (.node moves3_part_1430 moves3_part_1431)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1433 : MoveTable := (.node moves3_part_1429 moves3_part_1432)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1434 : MoveTable := (.node moves3_part_1426 moves3_part_1433)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1435 : MoveTable := (.node moves3_part_1419 moves3_part_1434)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1436 : MoveTable := (.leaf (⟨4, 16, (0, 9, 0), ((17, 0, 0), (0, -15,
    -8), (0, -8, 15)), 0x27,
    0x254c1, 0, 0x39d6e74e8d6d2452eb26367808736002f4a8a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1437 : MoveTable := (.leaf (⟨4, 16, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, 15, -8)), 0x1b, 0x2c688, 0, 0x3bcd45b6cc9d5b911ba1d781b20113e60524c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1438 : MoveTable := (.node moves3_part_1436 moves3_part_1437)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1440 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1441 : MoveTable := (.node moves3_part_1439 moves3_part_1440)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1442 : MoveTable := (.node moves3_part_1438 moves3_part_1441)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1443 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1445 : MoveTable := (.node moves3_part_1443 moves3_part_1444)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1448 : MoveTable := (.node moves3_part_1446 moves3_part_1447)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1449 : MoveTable := (.node moves3_part_1445 moves3_part_1448)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1450 : MoveTable := (.node moves3_part_1442 moves3_part_1449)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1453 : MoveTable := (.node moves3_part_1451 moves3_part_1452)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1456 : MoveTable := (.node moves3_part_1454 moves3_part_1455)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1457 : MoveTable := (.node moves3_part_1453 moves3_part_1456)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1458 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1460 : MoveTable := (.node moves3_part_1458 moves3_part_1459)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1463 : MoveTable := (.node moves3_part_1461 moves3_part_1462)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1464 : MoveTable := (.node moves3_part_1460 moves3_part_1463)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1465 : MoveTable := (.node moves3_part_1457 moves3_part_1464)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1466 : MoveTable := (.node moves3_part_1450 moves3_part_1465)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1467 : MoveTable := (.node moves3_part_1435 moves3_part_1466)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1468 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((21, 20, 0),
    (-20, 21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1469 : MoveTable := (.leaf (⟨7, 3, (18,
    0, 0), ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x1cf49970545070b04d20c05,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1470 : MoveTable := (.node moves3_part_1468 moves3_part_1469)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1471 : MoveTable := (.leaf (⟨5, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x1cf3a22a82cc96898128064, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1472 : MoveTable := (.leaf (⟨5, 2, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29),
    (20, 21, 0)), 0x78, 0x2c2c2, 0x1ab844e55310e7a46009882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1473 : MoveTable := (.node moves3_part_1471 moves3_part_1472)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1474 : MoveTable := (.node moves3_part_1470 moves3_part_1473)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1475 : MoveTable := (.leaf (⟨5, 6,
    (19, 0, 0), ((-3, -24, -16), (-16, -12, 21), (-24, 11, -12)), 0x9c, 0xb544,
    0x10b544061408d29d2c705e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1476 : MoveTable := (.leaf (⟨11, 6, (10, 0, 0), ((3, 24, -16), (16,
    12, 21), (24,
    -11, -12)), 0x63, 0x1942c, 0x1688a8c0809a43958973c23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1477 : MoveTable := (.node moves3_part_1475 moves3_part_1476)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1478 : MoveTable := (.leaf (⟨5, 4, (19, 0, 0),
    ((-3, -16, -24), (-24, -12, 11), (-16, 21, -12)), 0x78, 0x108e9, 0x1ca08d0483cb1330e902c4d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1479 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (-24, -12, -11)), 0xb4,
    0x13948, 0x12a080ab64227411a610dee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1480 : MoveTable := (.node moves3_part_1478 moves3_part_1479)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1481 : MoveTable := (.node moves3_part_1477 moves3_part_1480)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1482 : MoveTable := (.node moves3_part_1474 moves3_part_1481)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1483 : MoveTable := (.leaf (⟨11, 4, (10, 0, 0),
    ((3, -16, 24), (24, -12, -11), (16, 21, 12)), 0x87, 0x22ec, 0x14e2c60f410233a4cc6ac40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1484 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 16, 24), (-16,
    -21, 12), (24, -12, 11)), 0x4b, 0x1a14c,
    0x14989d902ac206990470de2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1485 : MoveTable := (.node moves3_part_1483 moves3_part_1484)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1486 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, -24, 16), (16,
    -12,
    -21), (-24, -11, -12)), 0x9c, 0x1ab01, 0x1492b03101d7043486189cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1487 : MoveTable := (.leaf (⟨2, 7, (19, 0,
    0), ((-3, 24, 16), (-16, 12, -21), (24, 11, -12)), 0x63, 0x13a21, 0x12a616213820b6a0c41b84f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1488 : MoveTable := (.node moves3_part_1486 moves3_part_1487)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1489 : MoveTable := (.node moves3_part_1485 moves3_part_1488)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1490 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (12, 16, -21)),
    0x27, 0x1422b, 0xb4a1d01854611de58b48c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1491 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16, -21), (-24, -3, 16)), 0xb1, 0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1492 : MoveTable := (.node moves3_part_1490 moves3_part_1491)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1493 : MoveTable := (.leaf (⟨2,
    19, (8, 0, 0), ((11, -12, -24), (24, 16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x16070d2a41a0113ce56c584, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1494 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, 12, -24), (-12,
    21, 16),
    (24, 16, -3)), 0xd8, 0x1c445, 0x4f0a92d22c1060ce672225, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1495 : MoveTable := (.node moves3_part_1493 moves3_part_1494)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1496 : MoveTable := (.node moves3_part_1492 moves3_part_1495)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1497 : MoveTable := (.node moves3_part_1489 moves3_part_1496)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1498 : MoveTable := (.node moves3_part_1482 moves3_part_1497)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1499 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, 12, -24), (-12,
    -21, -16), (-24, 16, -3)), 0x8d, 0x58ca,
    0x4988da65bd812140a3c1c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1500 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -12, -24),
    (-24, 16, 3),
    (-12, -21, 16)), 0xe4, 0x22ac8, 0x1600c0c85246e29de22322d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1501 : MoveTable := (.node moves3_part_1499 moves3_part_1500)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1502 : MoveTable := (.leaf (⟨9, 16, (21,
    0, 0), ((-11, -24, 12), (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8,
    0x1e249020541ab61c66438b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1503 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (-12, 16, -21)), 0xd8, 0x14741, 0xb32823839092bce2611b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1504 : MoveTable := (.node moves3_part_1502 moves3_part_1503)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1505 : MoveTable := (.node moves3_part_1501 moves3_part_1504)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1506 : MoveTable := (.leaf (⟨7, 24,
    (11, 0, 0), ((-21, 16, 12), (-12, -24, 11), (16, 3, 24)), 0xd2, 0x2b460,
    0xa12298e03da9889633a0d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1507 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21, 16, -12), (-16,
    -3, 24),
    (-12, -24, -11)), 0x1e, 0x15119, 0x64719af585490444829d90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1508 : MoveTable := (.node moves3_part_1506 moves3_part_1507)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1509 : MoveTable := (.leaf (⟨7, 24, (11,
    0, 0), ((-21, 12, 16), (-12, 11, -24), (16, 24, 3)), 0xc6, 0x1d284, 0x256008d525cf8ac4341e06,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1510 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, -12, 16), (12,
    -11, -24), (-16, -24, 3)), 0x39,
    0x2b214, 0xa1031a44a9ee5c462440e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1511 : MoveTable := (.node moves3_part_1509 moves3_part_1510)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1512 : MoveTable := (.node moves3_part_1508 moves3_part_1511)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1513 : MoveTable := (.node moves3_part_1505 moves3_part_1512)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1514 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0),
    ((-21, -12, 16), (-16, 24, -3), (-12, -11, -24)), 0x36, 0x2a80b, 0x836adca325e100a283960c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1515 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12, 11, -24)), 0xc9, 0x15843,
    0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1516 : MoveTable := (.node moves3_part_1514 moves3_part_1515)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1517 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24,
    -11), (-16, 3, -24)), 0x2d, 0x1d062, 0x256a40f6388a58e22820c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1518 : MoveTable := (.leaf (⟨9, 27, (18, 0,
    0), ((21, 16, 12), (16, -3, -24), (12, -24, 11)), 0xe1, 0x2a318, 0x83525616bdc61201181d85,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1519 : MoveTable := (.node moves3_part_1517 moves3_part_1518)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1520 : MoveTable := (.node moves3_part_1516 moves3_part_1519)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1521 : MoveTable := (.leaf (⟨4, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    20), (0, 20, -21)),
    0xd8, 0x2508b, 0x21120c26288074316f729a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1522 : MoveTable := (.leaf (⟨4, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, 21), (0, -21, 20)), 0xe4, 0x2c419, 0x2300948019cc242d8f5392d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1523 : MoveTable := (.node moves3_part_1521 moves3_part_1522)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1524 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1526 : MoveTable := (.node moves3_part_1524 moves3_part_1525)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1527 : MoveTable := (.node moves3_part_1523 moves3_part_1526)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1528 : MoveTable := (.node moves3_part_1520 moves3_part_1527)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1529 : MoveTable := (.node moves3_part_1513 moves3_part_1528)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1530 : MoveTable := (.node moves3_part_1498 moves3_part_1529)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1531 : MoveTable := (.node moves3_part_1467 moves3_part_1530)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1532 : MoveTable := (.node moves3_part_1404 moves3_part_1531)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1533 : MoveTable := (.node moves3_part_1277 moves3_part_1532)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1535 : MoveTable := (.leaf (⟨5, 2, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1536 : MoveTable := (.node moves3_part_1534 moves3_part_1535)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2),
    (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af,
    0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1, -2)), 0, 0xbb10, 0x1ea6c10e8818228c263912b,
    0x37657113eb1d196615a02e2d17033982b491af⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1539 : MoveTable := (.node moves3_part_1537 moves3_part_1538)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1540 : MoveTable := (.node moves3_part_1536 moves3_part_1539)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1543 : MoveTable := (.node moves3_part_1541 moves3_part_1542)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1546 : MoveTable := (.node moves3_part_1544 moves3_part_1545)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1547 : MoveTable := (.node moves3_part_1543 moves3_part_1546)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1548 : MoveTable := (.node moves3_part_1540 moves3_part_1547)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1551 : MoveTable := (.node moves3_part_1549 moves3_part_1550)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1554 : MoveTable := (.node moves3_part_1552 moves3_part_1553)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1555 : MoveTable := (.node moves3_part_1551 moves3_part_1554)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1558 : MoveTable := (.node moves3_part_1556 moves3_part_1557)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1561 : MoveTable := (.node moves3_part_1559 moves3_part_1560)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1562 : MoveTable := (.node moves3_part_1558 moves3_part_1561)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1563 : MoveTable := (.node moves3_part_1555 moves3_part_1562)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1564 : MoveTable := (.node moves3_part_1548 moves3_part_1563)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1567 : MoveTable := (.node moves3_part_1565 moves3_part_1566)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1569 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1570 : MoveTable := (.node moves3_part_1568 moves3_part_1569)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1571 : MoveTable := (.node moves3_part_1567 moves3_part_1570)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1572 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1574 : MoveTable := (.node moves3_part_1572 moves3_part_1573)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1575 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1577 : MoveTable := (.node moves3_part_1575 moves3_part_1576)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1578 : MoveTable := (.node moves3_part_1574 moves3_part_1577)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1579 : MoveTable := (.node moves3_part_1571 moves3_part_1578)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1582 : MoveTable := (.node moves3_part_1580 moves3_part_1581)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1584 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1585 : MoveTable := (.node moves3_part_1583 moves3_part_1584)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1586 : MoveTable := (.node moves3_part_1582 moves3_part_1585)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1587 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1589 : MoveTable := (.node moves3_part_1587 moves3_part_1588)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1592 : MoveTable := (.node moves3_part_1590 moves3_part_1591)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1593 : MoveTable := (.node moves3_part_1589 moves3_part_1592)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1594 : MoveTable := (.node moves3_part_1586 moves3_part_1593)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1595 : MoveTable := (.node moves3_part_1579 moves3_part_1594)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1596 : MoveTable := (.node moves3_part_1564 moves3_part_1595)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1597 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0, -3)), 0x93, 0, 0xa76980e1a1647c5305082c,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1599 : MoveTable := (.node moves3_part_1597 moves3_part_1598)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0,
    -5, 0), (4, 0, 3)), 0x93, 0, 0x862a923780ec8a20e6882b,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0xa7720c46ac038c1e90a982, 0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1602 : MoveTable := (.node moves3_part_1600 moves3_part_1601)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1603 : MoveTable := (.node moves3_part_1599 moves3_part_1602)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x230118e3010a17b1686a5ca, 0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1605 : MoveTable := (.leaf (⟨7, 5, (0, 3,
    0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1606 : MoveTable := (.node moves3_part_1604 moves3_part_1605)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1609 : MoveTable := (.node moves3_part_1607 moves3_part_1608)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1610 : MoveTable := (.node moves3_part_1606 moves3_part_1609)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1611 : MoveTable := (.node moves3_part_1603 moves3_part_1610)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1614 : MoveTable := (.node moves3_part_1612 moves3_part_1613)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1617 : MoveTable := (.node moves3_part_1615 moves3_part_1616)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1618 : MoveTable := (.node moves3_part_1614 moves3_part_1617)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1621 : MoveTable := (.node moves3_part_1619 moves3_part_1620)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1624 : MoveTable := (.node moves3_part_1622 moves3_part_1623)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1625 : MoveTable := (.node moves3_part_1621 moves3_part_1624)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1626 : MoveTable := (.node moves3_part_1618 moves3_part_1625)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1627 : MoveTable := (.node moves3_part_1611 moves3_part_1626)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1630 : MoveTable := (.node moves3_part_1628 moves3_part_1629)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1633 : MoveTable := (.node moves3_part_1631 moves3_part_1632)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1634 : MoveTable := (.node moves3_part_1630 moves3_part_1633)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1636 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1637 : MoveTable := (.node moves3_part_1635 moves3_part_1636)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1640 : MoveTable := (.node moves3_part_1638 moves3_part_1639)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1641 : MoveTable := (.node moves3_part_1637 moves3_part_1640)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1642 : MoveTable := (.node moves3_part_1634 moves3_part_1641)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1645 : MoveTable := (.node moves3_part_1643 moves3_part_1644)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1648 : MoveTable := (.node moves3_part_1646 moves3_part_1647)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1649 : MoveTable := (.node moves3_part_1645 moves3_part_1648)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1651 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1652 : MoveTable := (.node moves3_part_1650 moves3_part_1651)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1655 : MoveTable := (.node moves3_part_1653 moves3_part_1654)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1656 : MoveTable := (.node moves3_part_1652 moves3_part_1655)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1657 : MoveTable := (.node moves3_part_1649 moves3_part_1656)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1658 : MoveTable := (.node moves3_part_1642 moves3_part_1657)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1659 : MoveTable := (.node moves3_part_1627 moves3_part_1658)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1660 : MoveTable := (.node moves3_part_1596 moves3_part_1659)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1661 : MoveTable := (.leaf (⟨4, 1, (8,
    0, 0), ((15, 8, 0), (0, 0, 17), (8, -15, 0)), 0x78, 0x3362, 0,
    0x26d6488a1822fc5b9dbe4e974106aed650ea82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1662 : MoveTable := (.leaf (⟨8, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8, 0, 15)), 0x6c, 0x18a54, 0, 0x1b320d9193d40e5f07b27b9455cb814dbd0454⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1663 : MoveTable := (.node moves3_part_1661 moves3_part_1662)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1664 : MoveTable := (.leaf (⟨6, 2, (9, 0, 0), ((-15, 0, 8), (0, -17,
    0), (8, 0, 15)), 0xc6, 0x3855, 0,
    0x24c1960d74c0bb74d945f1ca254f24747d8455⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1665 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8, 15, 0)), 0x87, 0x18561, 0, 0x1b38bc60229923a6f9e7716596bb419d016a81⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1666 : MoveTable := (.node moves3_part_1664 moves3_part_1665)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1667 : MoveTable := (.node moves3_part_1663 moves3_part_1666)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1668 : MoveTable := (.leaf (⟨6, 6, (16, 0, 0), ((-1, -12, -12), (12,
    -9, 8), (-12, -8, 9)), 0x8d, 0x2959,
    0, 0x61bbeab688c0cca888454c49c9b2bad3d63bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1669 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, 12, -12), (12,
    -9, -8), (12, 8, 9)), 0x8d, 0x13a21, 0, 0x208e4bb14c6865cda7ba4449eaa82db8a72dd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1670 : MoveTable := (.node moves3_part_1668 moves3_part_1669)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1671 : MoveTable := (.leaf (⟨6, 4, (16, 0, 0), ((-1, 12, -12), (-12,
    -9, -8), (-12, 8, 9)), 0x72, 0x13305, 0,
    0x2040e62d9731249cfd1aecc3570554e9edb94⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1672 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1673 : MoveTable := (.node moves3_part_1671 moves3_part_1672)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1674 : MoveTable := (.node moves3_part_1670 moves3_part_1673)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1675 : MoveTable := (.node moves3_part_1667 moves3_part_1674)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1676 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (-12, -1, -12)), 0xc9,
    0x2a63, 0, 0x180546cba69fbbe2053f26834aadc85c918ba4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1677 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, -12,
    8), (-8, -12, -9), (12, 1, -12)), 0x63, 0x8953, 0, 0xd82d57dd74ecd891e993299d941610f1f025⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1678 : MoveTable := (.node moves3_part_1676 moves3_part_1677)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1679 : MoveTable := (.leaf (⟨7, 15, (15, 0, 0), ((-9, 8, 12), (-12,
    -12, -1), (-8, 9, -12)), 0x2d, 0x270d,
    0, 0x51de50d658d8916aed28fdbd173811e30053c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1680 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12, 12, -1)), 0x4b, 0x1942c, 0, 0x263de605a3aa443d983df8ab6a29334520ac1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1681 : MoveTable := (.node moves3_part_1679 moves3_part_1680)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1682 : MoveTable := (.node moves3_part_1678 moves3_part_1681)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1683 : MoveTable := (.leaf (⟨7, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2,
    0x10b0b, 0, 0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1684 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, 8,
    12), (8, 9, -12), (12, -12, -1)), 0xb4, 0xb82a, 0, 0x73a928e81779e28f76610f148cd8a6daeac01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1685 : MoveTable := (.node moves3_part_1683 moves3_part_1684)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1686 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, 12, -8), (-8, 12,
    9), (-12, 1, -12)), 0x9c, 0x10665,
    0, 0xc7ee9ab2d519a0fc816f872721ab4d220ba3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1687 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, 12, 8), (-8, 12,
    -9), (12, -1, -12)), 0x36, 0x1754, 0, 0x1a0d3b7555e0b4cba62473643c58652672f023⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1688 : MoveTable := (.node moves3_part_1686 moves3_part_1687)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1689 : MoveTable := (.node moves3_part_1685 moves3_part_1688)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1690 : MoveTable := (.node moves3_part_1682 moves3_part_1689)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1691 : MoveTable := (.node moves3_part_1675 moves3_part_1690)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1692 : MoveTable := (.leaf (⟨7, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4,
    0x2c053, 0, 0x3bc7d31365f70566a64eac59002e8886d220eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1693 : MoveTable := (.leaf (⟨7, 17, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0, 0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1694 : MoveTable := (.node moves3_part_1692 moves3_part_1693)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1696 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1697 : MoveTable := (.node moves3_part_1695 moves3_part_1696)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1698 : MoveTable := (.node moves3_part_1694 moves3_part_1697)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1699 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1701 : MoveTable := (.node moves3_part_1699 moves3_part_1700)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1702 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1704 : MoveTable := (.node moves3_part_1702 moves3_part_1703)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1705 : MoveTable := (.node moves3_part_1701 moves3_part_1704)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1706 : MoveTable := (.node moves3_part_1698 moves3_part_1705)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1709 : MoveTable := (.node moves3_part_1707 moves3_part_1708)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1712 : MoveTable := (.node moves3_part_1710 moves3_part_1711)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1713 : MoveTable := (.node moves3_part_1709 moves3_part_1712)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1714 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1716 : MoveTable := (.node moves3_part_1714 moves3_part_1715)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1719 : MoveTable := (.node moves3_part_1717 moves3_part_1718)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1720 : MoveTable := (.node moves3_part_1716 moves3_part_1719)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1721 : MoveTable := (.node moves3_part_1713 moves3_part_1720)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1722 : MoveTable := (.node moves3_part_1706 moves3_part_1721)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1723 : MoveTable := (.node moves3_part_1691 moves3_part_1722)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1724 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, -20, 0),
    (0, 0, 29), (-20, 21, 0)), 0xd2, 0x2c2c2, 0x14c4bd6d31230181c809ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1725 : MoveTable := (.leaf (⟨8, 1, (18,
    0, 0), ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x18a599317c1a41b80838445,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1726 : MoveTable := (.node moves3_part_1724 moves3_part_1725)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1727 : MoveTable := (.leaf (⟨6, 2, (18, 0, 0), ((21, 0, -20), (0, -29,
    0), (-20, 0, -21)), 0x6c,
    0x25650, 0x16d3aa088b8ac78d2030444, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1728 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29),
    (-20, -21, 0)), 0x2d, 0x254c1, 0x18a8c0c45b52f7206011ca1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1729 : MoveTable := (.node moves3_part_1727 moves3_part_1728)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1730 : MoveTable := (.node moves3_part_1726 moves3_part_1729)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1731 : MoveTable := (.leaf (⟨4, 5,
    (10, 0, 0), ((3, 24, 16), (24, -11, 12), (-16, -12, 21)), 0x39, 0x1754,
    0x16f4c4441c0ae399a850181, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1732 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12, 21), (-24,
    11, 12)), 0xc9, 0x14e5, 0x1ae830838896629d4f42420, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1733 : MoveTable := (.node moves3_part_1731 moves3_part_1732)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1734 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0),
    ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2, 0x1eb10d258b8903b4c80282c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1735 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (24, 12, 11)), 0xe1, 0xbb10,
    0x10b1008a6c6064958708dcf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1736 : MoveTable := (.node moves3_part_1734 moves3_part_1735)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1737 : MoveTable := (.node moves3_part_1733 moves3_part_1736)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1738 : MoveTable := (.node moves3_part_1730 moves3_part_1737)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1739 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0), ((3, -16,
    24), (24, -12, -11), (-16, -21, -12)), 0xd2, 0x14e5, 0x16f2422e49443320ed62820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1740 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12), (24, -12, 11)), 0x1e, 0x19115,
    0x168819b12284061d2578dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1741 : MoveTable := (.node moves3_part_1739 moves3_part_1740)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1742 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, -24, 16), (24, 11,
    12), (-16, 12, 21)), 0x93, 0x8953, 0x1eb2b870111316a0e60818a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1743 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0),
    ((-3, 24, 16), (16, -12, 21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1744 : MoveTable := (.node moves3_part_1742 moves3_part_1743)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1745 : MoveTable := (.node moves3_part_1741 moves3_part_1744)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1746 : MoveTable := (.leaf (⟨6, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)), 0x72,
    0xd423, 0xa425f118967099c4830ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1747 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, 24, -12), (-24,
    -3,
    16), (12, 16, 21)), 0xd8, 0x29503, 0x1404a22f10ceb3048e8158d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1748 : MoveTable := (.node moves3_part_1746 moves3_part_1747)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1749 : MoveTable := (.leaf (⟨10, 17,
    (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (-24, -16, -3)), 0x27, 0x2b214,
    0x1c158988516201b4e67c124, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1750 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, -12, 24), (24,
    16, -3),
    (-12, 21, 16)), 0x1b, 0xd0d4, 0xa1bd683a4517048663605, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1751 : MoveTable := (.node moves3_part_1749 moves3_part_1750)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1752 : MoveTable := (.node moves3_part_1748 moves3_part_1751)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1753 : MoveTable := (.node moves3_part_1745 moves3_part_1752)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1754 : MoveTable := (.node moves3_part_1738 moves3_part_1753)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1755 : MoveTable := (.leaf (⟨10, 17, (21, 0, 0), ((-11, -12, 24),
    (-12, -21, -16), (-24, 16, -3)), 0x72, 0x1d811,
    0x2e88145621623986d2412f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1756 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, 12, 24), (24,
    -16, -3), (-12,
    -21, 16)), 0xb1, 0x298d0, 0x140144e95a06f219c12b60c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1757 : MoveTable := (.node moves3_part_1755 moves3_part_1756)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1758 : MoveTable := (.leaf (⟨6, 12, (8, 0, 0),
    ((11, 24, -12), (-24, 3, -16), (-12, 16, 21)), 0x8d, 0x210ea, 0x183694024c1cf418245a8f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1759 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (12, -16, 21)), 0x8d, 0xd702,
    0xa3ac438bd28238c169590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1760 : MoveTable := (.node moves3_part_1758 moves3_part_1759)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1761 : MoveTable := (.node moves3_part_1757 moves3_part_1760)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1762 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, -16, -12),
    (12, 24, -11), (16, 3, 24)), 0x87, 0x232a8, 0x822adaf0398880543324f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1763 : MoveTable := (.leaf (⟨10, 22,
    (11, 0, 0), ((-21, 16, -12), (12, 24, 11), (16, 3, -24)), 0xd2, 0x454b,
    0x276190a48deb1400d291d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1764 : MoveTable := (.node moves3_part_1762 moves3_part_1763)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1765 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, -12, -16), (16,
    24,
    3), (-12, 11, -24)), 0x36, 0xc615, 0x65708e87ad8a8240169226, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1766 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0),
    ((21, -12, 16), (-16, -24, 3), (-12, 11, 24)), 0x63, 0x2909c, 0xe0121c56a58a7c4235c0c4,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1767 : MoveTable := (.node moves3_part_1765 moves3_part_1766)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1768 : MoveTable := (.node moves3_part_1764 moves3_part_1767)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1769 : MoveTable := (.node moves3_part_1761 moves3_part_1768)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1770 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12,
    -11, -24)), 0x63, 0x21a13, 0xa3629eb3a1c2006093122d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1771 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21,
    12, 16), (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x7629a97144808df1240cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1772 : MoveTable := (.node moves3_part_1770 moves3_part_1771)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1773 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (16, -3, 24)), 0x78, 0x1c0a9,
    0x446200e6bcab50e018a4e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1774 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, -16, -12),
    (12, -24, 11),
    (16, -3, -24)), 0x2d, 0x2074a, 0xe17ad234298603450891c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1775 : MoveTable := (.node moves3_part_1773 moves3_part_1774)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1776 : MoveTable := (.node moves3_part_1772 moves3_part_1775)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1777 : MoveTable := (.leaf (⟨7, 29,
    (0, 13, 0), ((29, 0, 0), (0, -20, 21), (0, -21, -20)), 0x1b, 0x2c419,
    0x23038466280446b92a63d0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1778 : MoveTable := (.leaf (⟨7, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21), (0, 21,
    -20)), 0xb1, 0x2521a, 0x211110a0198e14a9ae5bd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1779 : MoveTable := (.node moves3_part_1777 moves3_part_1778)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1780 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1782 : MoveTable := (.node moves3_part_1780 moves3_part_1781)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1783 : MoveTable := (.node moves3_part_1779 moves3_part_1782)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1784 : MoveTable := (.node moves3_part_1776 moves3_part_1783)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1785 : MoveTable := (.node moves3_part_1769 moves3_part_1784)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1786 : MoveTable := (.node moves3_part_1754 moves3_part_1785)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1787 : MoveTable := (.node moves3_part_1723 moves3_part_1786)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1788 : MoveTable := (.node moves3_part_1660 moves3_part_1787)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1789 : MoveTable := (.leaf (⟨7,
    0, (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0), ((-1, 2, -2), (2, 2,
    1), (2, -1, -2)), 0, 0x1754, 0x18950a0372171090e0699e5,
    0x31583f923349dc8b4376d9709528b028b8aa67⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1791 : MoveTable := (.node moves3_part_1789 moves3_part_1790)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1794 : MoveTable := (.node moves3_part_1792 moves3_part_1793)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1795 : MoveTable := (.node moves3_part_1791 moves3_part_1794)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1798 : MoveTable := (.node moves3_part_1796 moves3_part_1797)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1801 : MoveTable := (.node moves3_part_1799 moves3_part_1800)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1802 : MoveTable := (.node moves3_part_1798 moves3_part_1801)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1803 : MoveTable := (.node moves3_part_1795 moves3_part_1802)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1806 : MoveTable := (.node moves3_part_1804 moves3_part_1805)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1809 : MoveTable := (.node moves3_part_1807 moves3_part_1808)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1810 : MoveTable := (.node moves3_part_1806 moves3_part_1809)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1813 : MoveTable := (.node moves3_part_1811 moves3_part_1812)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1816 : MoveTable := (.node moves3_part_1814 moves3_part_1815)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1817 : MoveTable := (.node moves3_part_1813 moves3_part_1816)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1818 : MoveTable := (.node moves3_part_1810 moves3_part_1817)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1819 : MoveTable := (.node moves3_part_1803 moves3_part_1818)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1822 : MoveTable := (.node moves3_part_1820 moves3_part_1821)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1824 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1825 : MoveTable := (.node moves3_part_1823 moves3_part_1824)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1826 : MoveTable := (.node moves3_part_1822 moves3_part_1825)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1827 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1829 : MoveTable := (.node moves3_part_1827 moves3_part_1828)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1832 : MoveTable := (.node moves3_part_1830 moves3_part_1831)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1833 : MoveTable := (.node moves3_part_1829 moves3_part_1832)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1834 : MoveTable := (.node moves3_part_1826 moves3_part_1833)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1837 : MoveTable := (.node moves3_part_1835 moves3_part_1836)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1840 : MoveTable := (.node moves3_part_1838 moves3_part_1839)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1841 : MoveTable := (.node moves3_part_1837 moves3_part_1840)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1842 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1844 : MoveTable := (.node moves3_part_1842 moves3_part_1843)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1847 : MoveTable := (.node moves3_part_1845 moves3_part_1846)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1848 : MoveTable := (.node moves3_part_1844 moves3_part_1847)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1849 : MoveTable := (.node moves3_part_1841 moves3_part_1848)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1850 : MoveTable := (.node moves3_part_1834 moves3_part_1849)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1851 : MoveTable := (.node moves3_part_1819 moves3_part_1850)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b, 0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1854 : MoveTable := (.node moves3_part_1852 moves3_part_1853)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0,
    0xa43a5a1608c88ae0a70c0f, 0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1856 : MoveTable := (.leaf (⟨10, 3, (3, 0,
    0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1857 : MoveTable := (.node moves3_part_1855 moves3_part_1856)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1858 : MoveTable := (.node moves3_part_1854 moves3_part_1857)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b, 0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1861 : MoveTable := (.node moves3_part_1859 moves3_part_1860)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1864 : MoveTable := (.node moves3_part_1862 moves3_part_1863)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1865 : MoveTable := (.node moves3_part_1861 moves3_part_1864)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1866 : MoveTable := (.node moves3_part_1858 moves3_part_1865)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1869 : MoveTable := (.node moves3_part_1867 moves3_part_1868)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1872 : MoveTable := (.node moves3_part_1870 moves3_part_1871)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1873 : MoveTable := (.node moves3_part_1869 moves3_part_1872)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1876 : MoveTable := (.node moves3_part_1874 moves3_part_1875)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1878 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1879 : MoveTable := (.node moves3_part_1877 moves3_part_1878)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1880 : MoveTable := (.node moves3_part_1876 moves3_part_1879)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1881 : MoveTable := (.node moves3_part_1873 moves3_part_1880)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1882 : MoveTable := (.node moves3_part_1866 moves3_part_1881)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1884 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1885 : MoveTable := (.node moves3_part_1883 moves3_part_1884)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1888 : MoveTable := (.node moves3_part_1886 moves3_part_1887)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1889 : MoveTable := (.node moves3_part_1885 moves3_part_1888)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1892 : MoveTable := (.node moves3_part_1890 moves3_part_1891)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1895 : MoveTable := (.node moves3_part_1893 moves3_part_1894)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1896 : MoveTable := (.node moves3_part_1892 moves3_part_1895)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1897 : MoveTable := (.node moves3_part_1889 moves3_part_1896)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1899 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1900 : MoveTable := (.node moves3_part_1898 moves3_part_1899)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1903 : MoveTable := (.node moves3_part_1901 moves3_part_1902)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1904 : MoveTable := (.node moves3_part_1900 moves3_part_1903)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1907 : MoveTable := (.node moves3_part_1905 moves3_part_1906)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1910 : MoveTable := (.node moves3_part_1908 moves3_part_1909)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1911 : MoveTable := (.node moves3_part_1907 moves3_part_1910)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1912 : MoveTable := (.node moves3_part_1904 moves3_part_1911)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1913 : MoveTable := (.node moves3_part_1897 moves3_part_1912)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1914 : MoveTable := (.node moves3_part_1882 moves3_part_1913)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1915 : MoveTable := (.node moves3_part_1851 moves3_part_1914)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1916 : MoveTable := (.leaf (⟨10, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b,
    0x11728, 0, 0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1917 : MoveTable := (.leaf (⟨11, 3, (8, 0, 0), ((15, 0,
    8), (-8, 0, 15), (0, 17, 0)), 0x36, 0x11ac4, 0, 0x1cf40a0d8b121e5364d17b55da4799957c8c18⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1918 : MoveTable := (.node moves3_part_1916 moves3_part_1917)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1919 : MoveTable := (.leaf (⟨2, 0, (9, 0, 0), ((-15, 0, 8), (-8, 0,
    -15), (0, 17, 0)), 0x36, 0x11ac4, 0,
    0x21109e4f9b846df1745575dc910d4b305b0c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1920 : MoveTable := (.leaf (⟨5, 1, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x26d7c4035124c49f37ef2d82af753220e15341⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1921 : MoveTable := (.node moves3_part_1919 moves3_part_1920)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1922 : MoveTable := (.node moves3_part_1918 moves3_part_1921)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1923 : MoveTable := (.leaf (⟨0, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x62b3a8a604e0c4ea98c16d418ba23ef2de79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1924 : MoveTable := (.leaf (⟨4, 4, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (12, -9, -8)), 0x4e, 0x1a868, 0, 0x19ed191c44576897931e65ab076a615b769c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1925 : MoveTable := (.node moves3_part_1923 moves3_part_1924)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1926 : MoveTable := (.leaf (⟨2, 6, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1927 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1928 : MoveTable := (.node moves3_part_1926 moves3_part_1927)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1929 : MoveTable := (.node moves3_part_1925 moves3_part_1928)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1930 : MoveTable := (.node moves3_part_1922 moves3_part_1929)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1931 : MoveTable := (.leaf (⟨2, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c,
    0x8ae2, 0, 0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1932 : MoveTable := (.leaf (⟨9, 10, (15, 0, 0), ((-9, 12,
    -8), (8, 12, 9), (12, 1, -12)), 0x36, 0x10b0b, 0, 0xc8a976d536fc5cb0e1d13919b50e52e1f444⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1933 : MoveTable := (.node moves3_part_1931 moves3_part_1932)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1934 : MoveTable := (.leaf (⟨8, 8, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (8, -9, 12)), 0xd2, 0x19115, 0,
    0x2ea58f29e5376ab51a951dc6c8c7ae00188dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1935 : MoveTable := (.leaf (⟨10, 14, (2, 0, 0), ((9, -8, 12), (12, 12,
    -1), (-8, 9, 12)), 0xd2, 0x86ac, 0, 0x201c6989bb72724df45ef86ada4a2c46e0205d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1936 : MoveTable := (.node moves3_part_1934 moves3_part_1935)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1937 : MoveTable := (.node moves3_part_1933 moves3_part_1936)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1938 : MoveTable := (.leaf (⟨9, 9, (2, 0, 0), ((9, 8, -12), (-12, 12,
    -1), (8, 9, 12)), 0x78, 0x13948, 0,
    0x1e245a5834eb74f284dc18b881ca2b73ae84e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1939 : MoveTable := (.leaf (⟨4, 15, (2, 0, 0), ((9, 8, 12), (12, -12,
    -1), (8, 9, -12)), 0x78, 0x2a63, 0, 0x51c1acc6a33be9d5a754b21bc909ae97e2420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1940 : MoveTable := (.node moves3_part_1938 moves3_part_1939)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1941 : MoveTable := (.leaf (⟨4, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x2e966d7a24f38955d6a35562f60c408f30f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1942 : MoveTable := (.leaf (⟨6, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1943 : MoveTable := (.node moves3_part_1941 moves3_part_1942)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1944 : MoveTable := (.node moves3_part_1940 moves3_part_1943)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1945 : MoveTable := (.node moves3_part_1937 moves3_part_1944)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1946 : MoveTable := (.node moves3_part_1930 moves3_part_1945)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1947 : MoveTable := (.leaf (⟨7, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)),
    0x4e, 0x25650, 0, 0x39d8eacd966ae25f683d30b60c307881351925⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1948 : MoveTable := (.leaf (⟨6, 17, (0, 2, 0), ((17,
    0, 0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0,
    0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1949 : MoveTable := (.node moves3_part_1947 moves3_part_1948)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1951 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1952 : MoveTable := (.node moves3_part_1950 moves3_part_1951)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1953 : MoveTable := (.node moves3_part_1949 moves3_part_1952)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1956 : MoveTable := (.node moves3_part_1954 moves3_part_1955)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1958 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1959 : MoveTable := (.node moves3_part_1957 moves3_part_1958)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1960 : MoveTable := (.node moves3_part_1956 moves3_part_1959)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1961 : MoveTable := (.node moves3_part_1953 moves3_part_1960)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1962 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1964 : MoveTable := (.node moves3_part_1962 moves3_part_1963)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1967 : MoveTable := (.node moves3_part_1965 moves3_part_1966)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1968 : MoveTable := (.node moves3_part_1964 moves3_part_1967)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1971 : MoveTable := (.node moves3_part_1969 moves3_part_1970)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1973 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1974 : MoveTable := (.node moves3_part_1972 moves3_part_1973)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1975 : MoveTable := (.node moves3_part_1971 moves3_part_1974)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1976 : MoveTable := (.node moves3_part_1968 moves3_part_1975)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1977 : MoveTable := (.node moves3_part_1961 moves3_part_1976)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1978 : MoveTable := (.node moves3_part_1946 moves3_part_1977)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1979 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0, 0, 29)), 0x1e, 0x25650,
    0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1980 : MoveTable := (.leaf (⟨11, 3, (11, 0, 0), ((-21, 0, -20), (20,
    0, -21), (0,
    29, 0)), 0x63, 0x254c1, 0x1ee41d515c1261342c28c04, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1981 : MoveTable := (.node moves3_part_1979 moves3_part_1980)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1982 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0),
    ((21, 0, -20), (-20, 0, -21), (0, 29, 0)), 0xc9, 0x2521a, 0x1ee3260b8a8e8605a220065, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1983 : MoveTable := (.leaf (⟨5, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (20, 21, 0)), 0x87, 0x2c419,
    0x14c844866ade943803114e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1984 : MoveTable := (.node moves3_part_1982 moves3_part_1983)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1985 : MoveTable := (.node moves3_part_1981 moves3_part_1984)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1986 : MoveTable := (.leaf (⟨2, 5, (10, 0, 0), ((3, 24, 16), (24,
    -11, 12), (-16, -12, 21)), 0x39, 0x1754, 0x16f4c4441c0ae399a850181, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1987 : MoveTable := (.leaf (⟨7, 5, (19,
    0, 0), ((-3, -24, 16), (-24, 11, 12), (16, 12, 21)), 0xc6, 0x86ac, 0x1eb8a48280dc531d0d53001,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1988 : MoveTable := (.node moves3_part_1986 moves3_part_1987)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1989 : MoveTable := (.leaf (⟨7, 6, (19, 0, 0), ((-3, -16, -24), (-16,
    21, -12), (-24, -12, 11)),
    0xb4, 0x19aa0, 0x168009448b4d02a4ec0b86f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1990 : MoveTable := (.leaf (⟨5, 10, (10, 0, 0), ((3, 16, -24),
    (-24, -12, -11), (16, -21, -12)), 0x78, 0x1ab01, 0x188004ce4c607511e5189ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1991 : MoveTable := (.node moves3_part_1989 moves3_part_1990)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1992 : MoveTable := (.node moves3_part_1988 moves3_part_1991)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1993 : MoveTable := (.node moves3_part_1985 moves3_part_1992)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1994 : MoveTable := (.leaf (⟨3, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1995 : MoveTable := (.leaf (⟨9, 6, (10, 0, 0), ((3, -16, -24), (16,
    21,
    -12), (24, -12, 11)), 0x1e, 0x19115, 0x168819b12284061d2578dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1996 : MoveTable := (.node moves3_part_1994 moves3_part_1995)
/-- Generated certificate helper. -/
noncomputable def moves3_part_1997 : MoveTable := (.leaf (⟨8, 10,
    (10, 0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1998 : MoveTable := (.leaf (⟨0, 7, (10, 0, 0), ((3, -24, -16), (16,
    -12, 21),
    (-24, -11, 12)), 0x63, 0x13a21, 0x12a616213820b6a0c41b84f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_1999 : MoveTable := (.node moves3_part_1997 moves3_part_1998)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2000 : MoveTable := (.node moves3_part_1996 moves3_part_1999)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2001 : MoveTable := (.leaf (⟨0,
    13, (21, 0, 0), ((-11, 24, 12), (24, 3, 16), (-12, -16, 21)), 0x8d, 0x152e0,
    0x6d7b911005841152782cca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2002 : MoveTable := (.leaf (⟨7, 13, (8, 0, 0), ((11, -24, 12), (-24,
    -3, 16), (12,
    16, 21)), 0x27, 0x2a318, 0x1a373e280808c288e98196a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2003 : MoveTable := (.node moves3_part_2001 moves3_part_2002)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2004 : MoveTable := (.leaf (⟨10, 13, (21, 0, 0),
    ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2005 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((11, -12, 24), (12,
    -21, -16), (24, 16, -3)), 0x8d, 0x1d284,
    0x2e12d0c2a81168cc77a604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2006 : MoveTable := (.node moves3_part_2004 moves3_part_2005)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2007 : MoveTable := (.node moves3_part_2003 moves3_part_2006)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2008 : MoveTable := (.node moves3_part_2000 moves3_part_2007)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2009 : MoveTable := (.node moves3_part_1993 moves3_part_2008)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2010 : MoveTable := (.leaf (⟨3, 14, (21, 0, 0),
    ((-11, -12, 24), (12, 21, 16), (24, -16, 3)), 0x8d, 0x58ca, 0x4988da65bd812140a3c1c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2011 : MoveTable := (.leaf (⟨10, 14, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16), (-24, 16, 3)), 0x27, 0x2885a,
    0x1221c4cd7ac2c291403ba08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2012 : MoveTable := (.node moves3_part_2010 moves3_part_2011)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2013 : MoveTable := (.leaf (⟨6, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3,
    -16), (-12, 16, 21)), 0x72, 0x22629, 0x16051861741287944763491, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2014 : MoveTable := (.leaf (⟨1, 17, (21, 0,
    0), ((-11, -24, -12), (-12, 16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x2e2a0028ad4c334e3491f0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2015 : MoveTable := (.node moves3_part_2013 moves3_part_2014)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2016 : MoveTable := (.node moves3_part_2012 moves3_part_2015)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2017 : MoveTable := (.leaf (⟨7, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24,
    11)), 0xb4, 0x29622, 0xe02a50a131cd88de132c90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2018 : MoveTable := (.leaf (⟨10, 21, (11, 0, 0), ((-21, 16,
    -12), (16, 3, -24), (-12, -24, -11)), 0xb4, 0x14741, 0x6411696858f1c04e39551, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2019 : MoveTable := (.node moves3_part_2017 moves3_part_2018)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2020 : MoveTable := (.leaf (⟨10, 27, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x64784c9729ab8a00261607, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2021 : MoveTable := (.leaf (⟨4, 24, (11, 0, 0), ((-21, 12, -16), (-12,
    11, 24),
    (16, 24, -3)), 0x39, 0x2b214, 0xa1031a44a9ee5c462440e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2022 : MoveTable := (.node moves3_part_2020 moves3_part_2021)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2023 : MoveTable := (.node moves3_part_2019 moves3_part_2022)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2024 : MoveTable := (.node moves3_part_2016 moves3_part_2023)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2025 : MoveTable := (.leaf (⟨5, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9, 0x298d0,
    0xe05312d2b9021862f21a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2026 : MoveTable := (.leaf (⟨4, 22, (18, 0, 0), ((21, 12, 16), (-12,
    -11, 24),
    (-16, 24, 3)), 0x39, 0x4ad1, 0x274a1ec5986a009b0244ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2027 : MoveTable := (.node moves3_part_2025 moves3_part_2026)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2028 : MoveTable := (.leaf (⟨3, 22, (18, 0,
    0), ((21, 16, -12), (-12, 24, 11), (-16, 3, -24)), 0x87, 0x466a, 0x275bc69520cc682028b885,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2029 : MoveTable := (.leaf (⟨9, 26, (18, 0, 0), ((21, 16, 12), (16,
    -3, -24), (-12, 24, -11)), 0xb4, 0x21558,
    0xa35a142639e70a410899a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2030 : MoveTable := (.node moves3_part_2028 moves3_part_2029)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2031 : MoveTable := (.node moves3_part_2027 moves3_part_2030)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2032 : MoveTable := (.leaf (⟨7, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x2112840438c465a1ec525cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2033 : MoveTable := (.leaf (⟨6, 28, (0,
    13, 0), ((29, 0, 0), (0, -20, -21), (0, 21, -20)), 0x1b, 0x2c2c2, 0x230118e3010a17b1686a5ca,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2034 : MoveTable := (.node moves3_part_2032 moves3_part_2033)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2037 : MoveTable := (.node moves3_part_2035 moves3_part_2036)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2038 : MoveTable := (.node moves3_part_2034 moves3_part_2037)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2039 : MoveTable := (.node moves3_part_2031 moves3_part_2038)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2040 : MoveTable := (.node moves3_part_2024 moves3_part_2039)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2041 : MoveTable := (.node moves3_part_2009 moves3_part_2040)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2042 : MoveTable := (.node moves3_part_1978 moves3_part_2041)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2043 : MoveTable := (.node moves3_part_1915 moves3_part_2042)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2044 : MoveTable := (.node moves3_part_1788 moves3_part_2043)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2045 : MoveTable := (.node moves3_part_1533 moves3_part_2044)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2046 : MoveTable := (.node moves3_part_1022 moves3_part_2045)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2,
    2), (-2, 1, -2), (2, 2, -1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305, 0x1cb782216353019c8241945,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2049 : MoveTable := (.node moves3_part_2047 moves3_part_2048)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2052 : MoveTable := (.node moves3_part_2050 moves3_part_2051)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2053 : MoveTable := (.node moves3_part_2049 moves3_part_2052)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2056 : MoveTable := (.node moves3_part_2054 moves3_part_2055)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2059 : MoveTable := (.node moves3_part_2057 moves3_part_2058)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2060 : MoveTable := (.node moves3_part_2056 moves3_part_2059)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2061 : MoveTable := (.node moves3_part_2053 moves3_part_2060)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2064 : MoveTable := (.node moves3_part_2062 moves3_part_2063)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2067 : MoveTable := (.node moves3_part_2065 moves3_part_2066)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2068 : MoveTable := (.node moves3_part_2064 moves3_part_2067)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2071 : MoveTable := (.node moves3_part_2069 moves3_part_2070)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2074 : MoveTable := (.node moves3_part_2072 moves3_part_2073)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2075 : MoveTable := (.node moves3_part_2071 moves3_part_2074)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2076 : MoveTable := (.node moves3_part_2068 moves3_part_2075)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2077 : MoveTable := (.node moves3_part_2061 moves3_part_2076)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2080 : MoveTable := (.node moves3_part_2078 moves3_part_2079)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2083 : MoveTable := (.node moves3_part_2081 moves3_part_2082)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2084 : MoveTable := (.node moves3_part_2080 moves3_part_2083)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2087 : MoveTable := (.node moves3_part_2085 moves3_part_2086)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2090 : MoveTable := (.node moves3_part_2088 moves3_part_2089)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2091 : MoveTable := (.node moves3_part_2087 moves3_part_2090)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2092 : MoveTable := (.node moves3_part_2084 moves3_part_2091)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2095 : MoveTable := (.node moves3_part_2093 moves3_part_2094)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2098 : MoveTable := (.node moves3_part_2096 moves3_part_2097)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2099 : MoveTable := (.node moves3_part_2095 moves3_part_2098)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2100 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2102 : MoveTable := (.node moves3_part_2100 moves3_part_2101)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2105 : MoveTable := (.node moves3_part_2103 moves3_part_2104)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2106 : MoveTable := (.node moves3_part_2102 moves3_part_2105)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2107 : MoveTable := (.node moves3_part_2099 moves3_part_2106)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2108 : MoveTable := (.node moves3_part_2092 moves3_part_2107)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2109 : MoveTable := (.node moves3_part_2077 moves3_part_2108)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, -4, 0), (4,
    -3, 0), (0, 0, 5)), 0x1e, 0, 0xc7105cf2154b636301a500,
    0x85ad35b5aad773d8d31c22ef211427381ca60⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0),
    (4, 0, -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2112 : MoveTable := (.node moves3_part_2110 moves3_part_2111)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0,
    0xc43b1e048caa83a285882d, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2114 : MoveTable := (.leaf (⟨4, 3, (3, 0,
    0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2115 : MoveTable := (.node moves3_part_2113 moves3_part_2114)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2116 : MoveTable := (.node moves3_part_2112 moves3_part_2115)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec, 0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2119 : MoveTable := (.node moves3_part_2117 moves3_part_2118)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2121 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2122 : MoveTable := (.node moves3_part_2120 moves3_part_2121)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2123 : MoveTable := (.node moves3_part_2119 moves3_part_2122)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2124 : MoveTable := (.node moves3_part_2116 moves3_part_2123)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2127 : MoveTable := (.node moves3_part_2125 moves3_part_2126)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2129 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2130 : MoveTable := (.node moves3_part_2128 moves3_part_2129)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2131 : MoveTable := (.node moves3_part_2127 moves3_part_2130)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2134 : MoveTable := (.node moves3_part_2132 moves3_part_2133)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2137 : MoveTable := (.node moves3_part_2135 moves3_part_2136)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2138 : MoveTable := (.node moves3_part_2134 moves3_part_2137)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2139 : MoveTable := (.node moves3_part_2131 moves3_part_2138)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2140 : MoveTable := (.node moves3_part_2124 moves3_part_2139)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2142 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2143 : MoveTable := (.node moves3_part_2141 moves3_part_2142)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2146 : MoveTable := (.node moves3_part_2144 moves3_part_2145)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2147 : MoveTable := (.node moves3_part_2143 moves3_part_2146)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2150 : MoveTable := (.node moves3_part_2148 moves3_part_2149)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2153 : MoveTable := (.node moves3_part_2151 moves3_part_2152)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2154 : MoveTable := (.node moves3_part_2150 moves3_part_2153)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2155 : MoveTable := (.node moves3_part_2147 moves3_part_2154)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2157 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2158 : MoveTable := (.node moves3_part_2156 moves3_part_2157)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2161 : MoveTable := (.node moves3_part_2159 moves3_part_2160)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2162 : MoveTable := (.node moves3_part_2158 moves3_part_2161)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2165 : MoveTable := (.node moves3_part_2163 moves3_part_2164)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2168 : MoveTable := (.node moves3_part_2166 moves3_part_2167)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2169 : MoveTable := (.node moves3_part_2165 moves3_part_2168)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2170 : MoveTable := (.node moves3_part_2162 moves3_part_2169)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2171 : MoveTable := (.node moves3_part_2155 moves3_part_2170)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2172 : MoveTable := (.node moves3_part_2140 moves3_part_2171)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2173 : MoveTable := (.node moves3_part_2109 moves3_part_2172)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2174 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, -8, 0), (-8, 15,
    0), (0, 0, 17)), 0xe1,
    0x11163, 0, 0x2117b8e608a53a579dde96a6b085ce10905ae3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2175 : MoveTable := (.leaf (⟨6, 1, (9, 0, 0), ((-15, 0,
    -8), (0, -17, 0), (-8, 0, 15)), 0x6c, 0x18a54, 0, 0x1b320d9193d40e5f07b27b9455cb814dbd0454⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2176 : MoveTable := (.node moves3_part_2174 moves3_part_2175)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2177 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((15, 0, -8), (0, -17,
    0), (-8, 0, -15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2178 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x23094c22399ee5ab7ae769542738215ac1dae0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2179 : MoveTable := (.node moves3_part_2177 moves3_part_2178)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2180 : MoveTable := (.node moves3_part_2176 moves3_part_2179)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2181 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (-12, 9, -8)), 0x4e, 0xbb10, 0,
    0x40d4b0980c81dbec56ccee5a8d943291bd79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2182 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (12, 8, 9)), 0x27, 0x108e9, 0, 0x237dd7513406965148c18a3a76471676d771c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2183 : MoveTable := (.node moves3_part_2181 moves3_part_2182)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2184 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, -12, 12), (12, -8,
    -9), (-12, -9, -8)), 0xe4, 0x19115, 0,
    0x220603c27523b9b3b176fa450c3656aed797⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2185 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, -12, -12), (-12,
    -9,
    8), (12, -8, 9)), 0x72, 0x22ec, 0, 0x610184d5d5f762a30452599d9c5d90e9e771a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2186 : MoveTable := (.node moves3_part_2184 moves3_part_2185)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2187 : MoveTable := (.node moves3_part_2183 moves3_part_2186)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2188 : MoveTable := (.node moves3_part_2180 moves3_part_2187)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2189 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, 12, 8), (8, 12,
    -9), (12, 1, 12)), 0xc9, 0x2a63, 0,
    0x180546cba69fbbe2053f26834aadc85c918ba4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2190 : MoveTable := (.leaf (⟨8, 15, (2, 0, 0), ((9, -12, 8), (12, 1,
    -12), (8, 12, 9)), 0xc6, 0x2959, 0, 0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2191 : MoveTable := (.node moves3_part_2189 moves3_part_2190)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2192 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (-8, 9, -12)), 0x87, 0x1a14c, 0,
    0x4fadcd39611662f70a113cce8ad72a20184fd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2193 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (8, -9, -12)), 0x2d, 0x1306c, 0, 0x1e2bd666c4ac85b21b25389d65a55381119c3d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2194 : MoveTable := (.node moves3_part_2192 moves3_part_2193)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2195 : MoveTable := (.node moves3_part_2191 moves3_part_2194)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2196 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9, -8, 12), (12,
    -12, 1), (-8, -9, -12)), 0x78, 0x13948,
    0, 0x1e245a5834eb74f284dc18b881ca2b73ae84e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2197 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, 8, 12), (-12,
    12, 1), (8, 9, -12)), 0xd2, 0x1a868, 0, 0x4fb231299af5e249486d6c0454e69759e9c23⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2198 : MoveTable := (.node moves3_part_2196 moves3_part_2197)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2199 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, -12, 8), (8,
    -12, -9), (12, -1, 12)), 0x9c, 0x10665, 0,
    0xc7ee9ab2d519a0fc816f872721ab4d220ba3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2200 : MoveTable := (.leaf (⟨8, 9, (2, 0, 0), ((9, 12, 8), (-12, 1,
    12),
    (8, -12, 9)), 0xc6, 0x13305, 0, 0x1e2c4ed7456462438b4b29b5341a8e5c53f461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2201 : MoveTable := (.node moves3_part_2199 moves3_part_2200)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2202 : MoveTable := (.node moves3_part_2198 moves3_part_2201)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2203 : MoveTable := (.node moves3_part_2195 moves3_part_2202)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2204 : MoveTable := (.node moves3_part_2188 moves3_part_2203)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2205 : MoveTable := (.leaf (⟨9, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1,
    0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2206 : MoveTable := (.leaf (⟨9, 16, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, 15, -8)), 0x1b, 0x2c688, 0, 0x3bcd45b6cc9d5b911ba1d781b20113e60524c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2207 : MoveTable := (.node moves3_part_2205 moves3_part_2206)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2209 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2210 : MoveTable := (.node moves3_part_2208 moves3_part_2209)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2211 : MoveTable := (.node moves3_part_2207 moves3_part_2210)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2212 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2214 : MoveTable := (.node moves3_part_2212 moves3_part_2213)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2217 : MoveTable := (.node moves3_part_2215 moves3_part_2216)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2218 : MoveTable := (.node moves3_part_2214 moves3_part_2217)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2219 : MoveTable := (.node moves3_part_2211 moves3_part_2218)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2222 : MoveTable := (.node moves3_part_2220 moves3_part_2221)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2224 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2225 : MoveTable := (.node moves3_part_2223 moves3_part_2224)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2226 : MoveTable := (.node moves3_part_2222 moves3_part_2225)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2227 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2229 : MoveTable := (.node moves3_part_2227 moves3_part_2228)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2232 : MoveTable := (.node moves3_part_2230 moves3_part_2231)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2233 : MoveTable := (.node moves3_part_2229 moves3_part_2232)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2234 : MoveTable := (.node moves3_part_2226 moves3_part_2233)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2235 : MoveTable := (.node moves3_part_2219 moves3_part_2234)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2236 : MoveTable := (.node moves3_part_2204 moves3_part_2235)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2237 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, 20, 0),
    (20, -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x1286b1ee216300894b018e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2238 : MoveTable := (.leaf (⟨6, 1, (18,
    0, 0), ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x18a599317c1a41b80838445,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2239 : MoveTable := (.node moves3_part_2237 moves3_part_2238)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2240 : MoveTable := (.leaf (⟨2, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2241 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650, 0x1098c0857b9ac52c22198e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2242 : MoveTable := (.node moves3_part_2240 moves3_part_2241)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2243 : MoveTable := (.node moves3_part_2239 moves3_part_2242)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2244 : MoveTable := (.leaf (⟨7,
    10, (10, 0, 0), ((3, 24, 16), (-24, 11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x18874427040c92154f68d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2245 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, 24, -16), (-24,
    11, 12),
    (-16, -12, -21)), 0x6c, 0xb0a5, 0x12d83cc288107215cb62861, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2246 : MoveTable := (.node moves3_part_2244 moves3_part_2245)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2247 : MoveTable := (.leaf (⟨10, 5, (19,
    0, 0), ((-3, -16, -24), (-24, -12, 11), (16, -21, 12)), 0x2d, 0x8ae2,
    0x1eb10d258b8903b4c80282c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2248 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, -16, 24), (-24,
    -12, -11),
    (-16, 21, 12)), 0xd2, 0x2959, 0x14e184887c225619270096d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2249 : MoveTable := (.node moves3_part_2247 moves3_part_2248)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2250 : MoveTable := (.node moves3_part_2246 moves3_part_2249)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2251 : MoveTable := (.node moves3_part_2243 moves3_part_2250)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2252 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0x16f2422e49443320ed62820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2253 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, 16, 24), (-24,
    12, -11),
    (-16, -21, 12)), 0x2d, 0x1035c, 0x1ca895f02206149d8668960, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2254 : MoveTable := (.node moves3_part_2252 moves3_part_2253)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2255 : MoveTable := (.leaf (⟨7, 10, (10,
    0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2256 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11, 12),
    (-16, 12, -21)), 0xc6, 0x19aa0, 0x1a941e2030a0f72c850a86c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2257 : MoveTable := (.node moves3_part_2255 moves3_part_2256)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2258 : MoveTable := (.node moves3_part_2254 moves3_part_2257)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2259 : MoveTable := (.leaf (⟨3,
    15, (8, 0, 0), ((11, -24, -12), (-12, -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x28531b010dc7015648a4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2260 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, 24, -12), (-12,
    -16, -21),
    (24, 3, -16)), 0x1b, 0x23151, 0x1e25b60a0048930cec895c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2261 : MoveTable := (.node moves3_part_2259 moves3_part_2260)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2262 : MoveTable := (.leaf (⟨5, 13, (8, 0,
    0), ((11, -12, -24), (-24, -16, -3), (12, -21, 16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2263 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, 12, -24), (24,
    16, -3), (12, -21, -16)), 0xb1, 0xc615,
    0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2264 : MoveTable := (.node moves3_part_2262 moves3_part_2263)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2265 : MoveTable := (.node moves3_part_2261 moves3_part_2264)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2266 : MoveTable := (.node moves3_part_2258 moves3_part_2265)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2267 : MoveTable := (.node moves3_part_2251 moves3_part_2266)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2268 : MoveTable := (.leaf (⟨5, 13, (8, 0, 0),
    ((11, 12, -24), (-24, 16, -3), (12, 21, 16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2269 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, -12, -24), (24,
    -16, -3), (12, 21, -16)), 0x1b, 0x21a13,
    0x183140af6b809311013ae2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2270 : MoveTable := (.node moves3_part_2268 moves3_part_2269)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2271 : MoveTable := (.leaf (⟨3, 15, (8, 0, 0), ((11, 24, -12), (-12,
    16,
    21), (24, -3, 16)), 0x1b, 0x2046b, 0x10171c436c14c590057a4d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2272 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0),
    ((-11, -24, -12), (-12, 16, -21), (24, -3, -16)), 0xb1, 0x1c350, 0x4f224018296d3b0c3415d1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2273 : MoveTable := (.node moves3_part_2271 moves3_part_2272)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2274 : MoveTable := (.node moves3_part_2270 moves3_part_2273)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2275 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, -16, -12), (-12,
    -24, 11), (16, 3,
    24)), 0x2d, 0x282a3, 0xc23b5691a14e8858023cb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2276 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, 16,
    -12), (-12, -24, -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x44595ed7010c0c06a31d31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2277 : MoveTable := (.node moves3_part_2275 moves3_part_2276)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2278 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x64848f4316d8386251e25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2279 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11, -24),
    (-16, -24, 3)), 0xc6, 0x284cc, 0xc21ad4773509644017c085, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2280 : MoveTable := (.node moves3_part_2278 moves3_part_2279)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2281 : MoveTable := (.node moves3_part_2277 moves3_part_2280)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2282 : MoveTable := (.node moves3_part_2274 moves3_part_2281)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2283 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (-12, -11, -24)), 0x9c, 0x22ac8,
    0xc05b50c23d2118a0e29e2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2284 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, -12, -16), (12,
    11, -24),
    (-16, 24, 3)), 0x6c, 0x58ca, 0x46425cd51c6b005912c08f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2285 : MoveTable := (.node moves3_part_2283 moves3_part_2284)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2286 : MoveTable := (.leaf (⟨4, 23, (18, 0,
    0), ((21, 16, -12), (-12, 24, 11), (16, -3, 24)), 0xd2, 0x56a1, 0x46538685a4ed6022183ca4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2287 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, -16, -12),
    (-12, 24, -11), (-16, 3, 24)), 0xd2, 0x23151,
    0x82431c07b5651a83089d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2288 : MoveTable := (.node moves3_part_2286 moves3_part_2287)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2289 : MoveTable := (.node moves3_part_2285 moves3_part_2288)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2290 : MoveTable := (.leaf (⟨9, 28, (0, 13, 0), ((29, 0, 0), (0,
    -20, 21), (0, 21, 20)), 0x4e, 0x2521a, 0x211308672002563d0b6b92a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2291 : MoveTable := (.leaf (⟨9, 28, (0, 16,
    0), ((29, 0, 0), (0, 20, 21), (0, -21, 20)), 0xe4, 0x2c419, 0x2300948019cc242d8f5392d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2292 : MoveTable := (.node moves3_part_2290 moves3_part_2291)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2294 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2295 : MoveTable := (.node moves3_part_2293 moves3_part_2294)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2296 : MoveTable := (.node moves3_part_2292 moves3_part_2295)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2297 : MoveTable := (.node moves3_part_2289 moves3_part_2296)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2298 : MoveTable := (.node moves3_part_2282 moves3_part_2297)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2299 : MoveTable := (.node moves3_part_2267 moves3_part_2298)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2300 : MoveTable := (.node moves3_part_2236 moves3_part_2299)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2301 : MoveTable := (.node moves3_part_2173 moves3_part_2300)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)),
    0, 0x1942c, 0x14f038506362830c254ace4, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2303 : MoveTable := (.leaf (⟨4,
    3, (1, 0, 0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0x1cb782216353019c8241945,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2304 : MoveTable := (.node moves3_part_2302 moves3_part_2303)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2307 : MoveTable := (.node moves3_part_2305 moves3_part_2306)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2308 : MoveTable := (.node moves3_part_2304 moves3_part_2307)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2311 : MoveTable := (.node moves3_part_2309 moves3_part_2310)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2314 : MoveTable := (.node moves3_part_2312 moves3_part_2313)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2315 : MoveTable := (.node moves3_part_2311 moves3_part_2314)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2316 : MoveTable := (.node moves3_part_2308 moves3_part_2315)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2319 : MoveTable := (.node moves3_part_2317 moves3_part_2318)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2322 : MoveTable := (.node moves3_part_2320 moves3_part_2321)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2323 : MoveTable := (.node moves3_part_2319 moves3_part_2322)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2326 : MoveTable := (.node moves3_part_2324 moves3_part_2325)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2329 : MoveTable := (.node moves3_part_2327 moves3_part_2328)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2330 : MoveTable := (.node moves3_part_2326 moves3_part_2329)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2331 : MoveTable := (.node moves3_part_2323 moves3_part_2330)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2332 : MoveTable := (.node moves3_part_2316 moves3_part_2331)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2335 : MoveTable := (.node moves3_part_2333 moves3_part_2334)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2338 : MoveTable := (.node moves3_part_2336 moves3_part_2337)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2339 : MoveTable := (.node moves3_part_2335 moves3_part_2338)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2342 : MoveTable := (.node moves3_part_2340 moves3_part_2341)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2345 : MoveTable := (.node moves3_part_2343 moves3_part_2344)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2346 : MoveTable := (.node moves3_part_2342 moves3_part_2345)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2347 : MoveTable := (.node moves3_part_2339 moves3_part_2346)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2350 : MoveTable := (.node moves3_part_2348 moves3_part_2349)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2353 : MoveTable := (.node moves3_part_2351 moves3_part_2352)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2354 : MoveTable := (.node moves3_part_2350 moves3_part_2353)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2355 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2357 : MoveTable := (.node moves3_part_2355 moves3_part_2356)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2360 : MoveTable := (.node moves3_part_2358 moves3_part_2359)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2361 : MoveTable := (.node moves3_part_2357 moves3_part_2360)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2362 : MoveTable := (.node moves3_part_2354 moves3_part_2361)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2363 : MoveTable := (.node moves3_part_2347 moves3_part_2362)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2364 : MoveTable := (.node moves3_part_2332 moves3_part_2363)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)), 0xc6, 0, 0x8661c0f1a545741115844d, 0xe9c1afbcd6c88ae63681e592b94ee9848044e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2367 : MoveTable := (.node moves3_part_2365 moves3_part_2366)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0,
    0xe62bd615088e8362c40069, 0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2369 : MoveTable := (.leaf (⟨10, 1, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (-4, -3, 0)), 0x87, 0, 0xc44bca7530608c10e13561,
    0x127aed06b633700cab7c5b3d508a64bbc13a01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2370 : MoveTable := (.node moves3_part_2368 moves3_part_2369)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2371 : MoveTable := (.node moves3_part_2367 moves3_part_2370)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd, 0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2374 : MoveTable := (.node moves3_part_2372 moves3_part_2373)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2376 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2377 : MoveTable := (.node moves3_part_2375 moves3_part_2376)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2378 : MoveTable := (.node moves3_part_2374 moves3_part_2377)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2379 : MoveTable := (.node moves3_part_2371 moves3_part_2378)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2382 : MoveTable := (.node moves3_part_2380 moves3_part_2381)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2384 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2385 : MoveTable := (.node moves3_part_2383 moves3_part_2384)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2386 : MoveTable := (.node moves3_part_2382 moves3_part_2385)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2389 : MoveTable := (.node moves3_part_2387 moves3_part_2388)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2391 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2392 : MoveTable := (.node moves3_part_2390 moves3_part_2391)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2393 : MoveTable := (.node moves3_part_2389 moves3_part_2392)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2394 : MoveTable := (.node moves3_part_2386 moves3_part_2393)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2395 : MoveTable := (.node moves3_part_2379 moves3_part_2394)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2397 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2398 : MoveTable := (.node moves3_part_2396 moves3_part_2397)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2401 : MoveTable := (.node moves3_part_2399 moves3_part_2400)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2402 : MoveTable := (.node moves3_part_2398 moves3_part_2401)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2405 : MoveTable := (.node moves3_part_2403 moves3_part_2404)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2408 : MoveTable := (.node moves3_part_2406 moves3_part_2407)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2409 : MoveTable := (.node moves3_part_2405 moves3_part_2408)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2410 : MoveTable := (.node moves3_part_2402 moves3_part_2409)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2412 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2413 : MoveTable := (.node moves3_part_2411 moves3_part_2412)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2416 : MoveTable := (.node moves3_part_2414 moves3_part_2415)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2417 : MoveTable := (.node moves3_part_2413 moves3_part_2416)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2420 : MoveTable := (.node moves3_part_2418 moves3_part_2419)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2423 : MoveTable := (.node moves3_part_2421 moves3_part_2422)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2424 : MoveTable := (.node moves3_part_2420 moves3_part_2423)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2425 : MoveTable := (.node moves3_part_2417 moves3_part_2424)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2426 : MoveTable := (.node moves3_part_2410 moves3_part_2425)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2427 : MoveTable := (.node moves3_part_2395 moves3_part_2426)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2428 : MoveTable := (.node moves3_part_2364 moves3_part_2427)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2429 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4,
    0xa12b, 0, 0x23073cc710672ad3bcd6d4b634a4c652805ec3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2430 : MoveTable := (.leaf (⟨4, 2, (9, 0, 0), ((-15, 0,
    -8), (0, 17, 0), (8, 0, -15)), 0x93, 0x3a8c, 0, 0x24c5826e6c0a3e62e8c9bb63ea247a934a883b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2431 : MoveTable := (.node moves3_part_2429 moves3_part_2430)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2432 : MoveTable := (.leaf (⟨0, 1, (8, 0, 0), ((15, 0, -8), (0, 17,
    0), (8, 0, 15)), 0x93, 0x3a8c, 0,
    0x26d1922c7c80abf0f84db3daa16e2c366d0834⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2433 : MoveTable := (.leaf (⟨10, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0x192838602adb3322d8ef3375129a49df10eea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2434 : MoveTable := (.node moves3_part_2432 moves3_part_2433)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2435 : MoveTable := (.node moves3_part_2431 moves3_part_2434)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2436 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 12, 12), (12, -9,
    8), (-12, -8, 9)), 0x72, 0x19942, 0,
    0x2c434490523b37677b8b3321745472cadfbc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2437 : MoveTable := (.leaf (⟨10, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9,
    -8), (12, 8, 9)), 0x72, 0x8ae2, 0, 0x43759540b0079e135845ab3234579257df33d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2438 : MoveTable := (.node moves3_part_2436 moves3_part_2437)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2439 : MoveTable := (.leaf (⟨2, 7, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (12, 9, 8)), 0x4e, 0x1754, 0,
    0x62505c0b1e8c4c26dc2eb1d3cd245ca4e6fb9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2440 : MoveTable := (.leaf (⟨5, 6, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9), (12, 9, -8)), 0x4e, 0x10665, 0, 0x2312c0f35db58a1925661476e67b24a4ef358⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2441 : MoveTable := (.node moves3_part_2439 moves3_part_2440)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2442 : MoveTable := (.node moves3_part_2438 moves3_part_2441)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2443 : MoveTable := (.node moves3_part_2435 moves3_part_2442)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2444 : MoveTable := (.leaf (⟨11, 11, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (12, 1, 12)), 0x9c,
    0x18ab, 0, 0x1a05c2eaaeddab6624376493ce8cc09e818785⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2445 : MoveTable := (.leaf (⟨7, 12, (2, 0, 0), ((9, -12,
    8), (8, 12, 9), (-12, -1, 12)), 0x9c, 0x13948, 0, 0x72790b8a6ab1b656eea4cd6227b0dcf00704a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2446 : MoveTable := (.node moves3_part_2444 moves3_part_2445)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2447 : MoveTable := (.leaf (⟨7, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (-8, 9, -12)), 0x87, 0x1a14c, 0,
    0x4fadcd39611662f70a113cce8ad72a20184fd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2448 : MoveTable := (.leaf (⟨10, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x180a59eadc74b3c27746385cd5c64c82d1107d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2449 : MoveTable := (.node moves3_part_2447 moves3_part_2448)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2450 : MoveTable := (.node moves3_part_2446 moves3_part_2449)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2451 : MoveTable := (.leaf (⟨9, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2,
    0x10b0b, 0, 0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2452 : MoveTable := (.leaf (⟨9, 13, (2, 0, 0), ((9, 8,
    12), (8, 9, -12), (12, -12, -1)), 0xb4, 0xb82a, 0, 0x73a928e81779e28f76610f148cd8a6daeac01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2453 : MoveTable := (.node moves3_part_2451 moves3_part_2452)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2454 : MoveTable := (.leaf (⟨4, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (8, -12, -9)), 0xc6, 0x14e5,
    0, 0x3065f19d1d2d7ac9c99a9b916a3b3951403a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2455 : MoveTable := (.leaf (⟨9, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2456 : MoveTable := (.node moves3_part_2454 moves3_part_2455)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2457 : MoveTable := (.node moves3_part_2453 moves3_part_2456)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2458 : MoveTable := (.node moves3_part_2450 moves3_part_2457)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2459 : MoveTable := (.node moves3_part_2443 moves3_part_2458)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2460 : MoveTable := (.leaf (⟨8, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15,
    -8)), 0xb1, 0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2461 : MoveTable := (.leaf (⟨9, 17, (0, 2, 0),
    ((17, 0, 0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0,
    0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2462 : MoveTable := (.node moves3_part_2460 moves3_part_2461)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2464 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2465 : MoveTable := (.node moves3_part_2463 moves3_part_2464)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2466 : MoveTable := (.node moves3_part_2462 moves3_part_2465)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2469 : MoveTable := (.node moves3_part_2467 moves3_part_2468)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2471 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2472 : MoveTable := (.node moves3_part_2470 moves3_part_2471)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2473 : MoveTable := (.node moves3_part_2469 moves3_part_2472)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2474 : MoveTable := (.node moves3_part_2466 moves3_part_2473)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2475 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2477 : MoveTable := (.node moves3_part_2475 moves3_part_2476)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2480 : MoveTable := (.node moves3_part_2478 moves3_part_2479)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2481 : MoveTable := (.node moves3_part_2477 moves3_part_2480)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2484 : MoveTable := (.node moves3_part_2482 moves3_part_2483)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2486 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2487 : MoveTable := (.node moves3_part_2485 moves3_part_2486)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2488 : MoveTable := (.node moves3_part_2484 moves3_part_2487)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2489 : MoveTable := (.node moves3_part_2481 moves3_part_2488)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2490 : MoveTable := (.node moves3_part_2474 moves3_part_2489)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2491 : MoveTable := (.node moves3_part_2459 moves3_part_2490)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2492 : MoveTable := (.leaf (⟨9, 0, (11, 0, 0), ((-21, -20, 0), (-20,
    21, 0), (0, 0, 29)), 0xe1, 0x2508b,
    0x109635cf292111056a01cc3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2493 : MoveTable := (.leaf (⟨4, 2, (18, 0, 0), ((21, 0, 20), (0, 29,
    0), (-20, 0,
    21)), 0x39, 0x2508b, 0x16d615d1441470246f20826, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2494 : MoveTable := (.node moves3_part_2492 moves3_part_2493)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2495 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((21,
    0, -20), (0, 29, 0), (-20, 0, -21)), 0xc6, 0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2496 : MoveTable := (.leaf (⟨10, 2, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29), (20, 21, 0)), 0x78, 0x2c2c2,
    0x1ab844e55310e7a46009882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2497 : MoveTable := (.node moves3_part_2495 moves3_part_2496)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2498 : MoveTable := (.node moves3_part_2494 moves3_part_2497)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2499 : MoveTable := (.leaf (⟨11, 8, (10, 0, 0), ((3, 24, 16),
    (-16, -12, 21), (24, -11, 12)), 0x36, 0x851d, 0x1cd64064144cb395ea40520, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2500 : MoveTable := (.leaf (⟨3, 7,
    (19, 0, 0), ((-3, -24, 16), (-16, -12, -21), (24, -11, -12)), 0x36, 0x1a225,
    0x14982ce088585311a87b843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2501 : MoveTable := (.node moves3_part_2499 moves3_part_2500)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2502 : MoveTable := (.leaf (⟨7, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63, 0x18f185a78a8b03388b12408, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2503 : MoveTable := (.leaf (⟨10, 9, (10, 0,
    0), ((3, 16, -24), (-16, 21, 12), (-24, -12, -11)), 0x1e, 0x10b0b, 0x1ec08ced546057196410128,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2504 : MoveTable := (.node moves3_part_2502 moves3_part_2503)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2505 : MoveTable := (.node moves3_part_2501 moves3_part_2504)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2506 : MoveTable := (.node moves3_part_2498 moves3_part_2505)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2507 : MoveTable := (.leaf (⟨0, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16,
    21, 12)), 0x87, 0x22ec, 0x14e2c60f410233a4cc6ac40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2508 : MoveTable := (.leaf (⟨4, 4, (10, 0, 0), ((3, -16,
    -24), (24, -12, 11), (16, 21, -12)), 0x2d, 0x1035c, 0x1ca895f02206149d8668960, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2509 : MoveTable := (.node moves3_part_2507 moves3_part_2508)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2510 : MoveTable := (.leaf (⟨11, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x18f3a830195b172cc400909, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2511 : MoveTable := (.leaf (⟨1, 6, (10, 0, 0), ((3, -24, -16), (16,
    -12, 21), (24,
    11, -12)), 0x36, 0xb82a, 0x10b692023022a624e51bc2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2512 : MoveTable := (.node moves3_part_2510 moves3_part_2511)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2513 : MoveTable := (.node moves3_part_2509 moves3_part_2512)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2514 : MoveTable := (.leaf (⟨2, 17, (8,
    0, 0), ((11, -24, -12), (12, 16, -21), (24, 3, 16)), 0x1b, 0x1d062, 0x2e629711010519da683c89,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2515 : MoveTable := (.leaf (⟨0, 15, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21), (-24, -3, 16)), 0xe4, 0x2074a,
    0x10162a0d188ee2808b8992f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2516 : MoveTable := (.node moves3_part_2514 moves3_part_2515)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2517 : MoveTable := (.leaf (⟨9, 14, (8, 0, 0), ((11, -12, -24), (-12,
    21,
    -16), (-24, -16, -3)), 0xd8, 0x284cc, 0x1226056f69a2302885441c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2518 : MoveTable := (.leaf (⟨4, 19, (8, 0,
    0), ((11, -12, 24), (24, 16, -3), (12, -21, -16)), 0x4e, 0x140cd, 0xb1b94932030788a76b224,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2519 : MoveTable := (.node moves3_part_2517 moves3_part_2518)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2520 : MoveTable := (.node moves3_part_2516 moves3_part_2519)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2521 : MoveTable := (.node moves3_part_2513 moves3_part_2520)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2522 : MoveTable := (.node moves3_part_2506 moves3_part_2521)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2523 : MoveTable := (.leaf (⟨5, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16,
    -3), (12, 21, 16)), 0xe4, 0xd898, 0xa8892742de33102e2c1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2524 : MoveTable := (.leaf (⟨9, 17, (21, 0, 0),
    ((-11, -12, -24), (-12, -21, 16), (-24, 16, 3)), 0xd8, 0x2b881, 0x1c1044aa4304b31da32260f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2525 : MoveTable := (.node moves3_part_2523 moves3_part_2524)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2526 : MoveTable := (.leaf (⟨0, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (-12, 16, 21)), 0x72,
    0x22629, 0x16051861741287944763491, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2527 : MoveTable := (.leaf (⟨3, 16, (21, 0, 0), ((-11, -24, -12),
    (-12,
    16, -21), (24, -3, -16)), 0xb1, 0x1c350, 0x4f224018296d3b0c3415d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2528 : MoveTable := (.node moves3_part_2526 moves3_part_2527)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2529 : MoveTable := (.node moves3_part_2525 moves3_part_2528)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2530 : MoveTable := (.leaf (⟨1, 23, (11, 0, 0), ((-21, 16, 12), (12,
    24, -11), (-16, -3, -24)), 0x2d, 0x282a3,
    0xc23b5691a14e8858023cb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2531 : MoveTable := (.leaf (⟨3, 26, (11, 0, 0), ((-21, 16, -12), (-16,
    -3, 24),
    (12, 24, 11)), 0x4b, 0xc15a, 0x6579d8e5096804029219b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2532 : MoveTable := (.node moves3_part_2530 moves3_part_2531)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2533 : MoveTable := (.leaf (⟨3, 23, (18, 0,
    0), ((21, -12, -16), (-12, 11, -24), (16, 24, 3)), 0x39, 0x545c, 0x4658cea6b9288b02079205,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2534 : MoveTable := (.leaf (⟨8, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11, -24), (-16, -24, 3)), 0xc6,
    0x284cc, 0xc21ad4773509644017c085, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2535 : MoveTable := (.node moves3_part_2533 moves3_part_2534)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2536 : MoveTable := (.node moves3_part_2532 moves3_part_2535)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2537 : MoveTable := (.node moves3_part_2529 moves3_part_2536)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2538 : MoveTable := (.leaf (⟨10, 24, (11, 0, 0),
    ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881, 0xa173d492358010e2b31e08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2539 : MoveTable := (.leaf (⟨2, 22, (18, 0, 0), ((21, 12, 16), (-12,
    -11, 24), (-16, 24, 3)), 0x39, 0x4ad1,
    0x274a1ec5986a009b0244ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2540 : MoveTable := (.node moves3_part_2538 moves3_part_2539)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2541 : MoveTable := (.leaf (⟨7, 27, (18, 0, 0), ((21, 16, -12), (16,
    -3,
    24), (12, -24, -11)), 0xb4, 0x152e0, 0x644a82b7b4ce40a20830e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2542 : MoveTable := (.leaf (⟨5, 25, (18, 0,
    0), ((21, 16, 12), (12, -24, 11), (16, -3, -24)), 0xd2, 0x23151, 0x82431c07b5651a83089d26,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2543 : MoveTable := (.node moves3_part_2541 moves3_part_2542)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2544 : MoveTable := (.node moves3_part_2540 moves3_part_2543)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2545 : MoveTable := (.leaf (⟨8, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)),
    0xe4, 0x2c2c2, 0x2302080530c27525cd5a1ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2546 : MoveTable := (.leaf (⟨9, 29, (0, 16, 0), ((29, 0, 0), (0,
    20, 21), (0, 21, -20)), 0xb1, 0x2521a, 0x211110a0198e14a9ae5bd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2547 : MoveTable := (.node moves3_part_2545 moves3_part_2546)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2548 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2550 : MoveTable := (.node moves3_part_2548 moves3_part_2549)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2551 : MoveTable := (.node moves3_part_2547 moves3_part_2550)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2552 : MoveTable := (.node moves3_part_2544 moves3_part_2551)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2553 : MoveTable := (.node moves3_part_2537 moves3_part_2552)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2554 : MoveTable := (.node moves3_part_2522 moves3_part_2553)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2555 : MoveTable := (.node moves3_part_2491 moves3_part_2554)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2556 : MoveTable := (.node moves3_part_2428 moves3_part_2555)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2557 : MoveTable := (.node moves3_part_2301 moves3_part_2556)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665,
    0x10d0ac714be0a28806638e4, 0x2997467d61f850e07bd3ecd2092805d5584966⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2559 : MoveTable := (.leaf (⟨0, 2, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2560 : MoveTable := (.node moves3_part_2558 moves3_part_2559)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2562 : MoveTable := (.leaf (⟨2, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2563 : MoveTable := (.node moves3_part_2561 moves3_part_2562)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2564 : MoveTable := (.node moves3_part_2560 moves3_part_2563)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2567 : MoveTable := (.node moves3_part_2565 moves3_part_2566)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2570 : MoveTable := (.node moves3_part_2568 moves3_part_2569)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2571 : MoveTable := (.node moves3_part_2567 moves3_part_2570)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2572 : MoveTable := (.node moves3_part_2564 moves3_part_2571)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2575 : MoveTable := (.node moves3_part_2573 moves3_part_2574)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2578 : MoveTable := (.node moves3_part_2576 moves3_part_2577)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2579 : MoveTable := (.node moves3_part_2575 moves3_part_2578)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2582 : MoveTable := (.node moves3_part_2580 moves3_part_2581)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2585 : MoveTable := (.node moves3_part_2583 moves3_part_2584)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2586 : MoveTable := (.node moves3_part_2582 moves3_part_2585)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2587 : MoveTable := (.node moves3_part_2579 moves3_part_2586)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2588 : MoveTable := (.node moves3_part_2572 moves3_part_2587)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2591 : MoveTable := (.node moves3_part_2589 moves3_part_2590)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2594 : MoveTable := (.node moves3_part_2592 moves3_part_2593)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2595 : MoveTable := (.node moves3_part_2591 moves3_part_2594)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2598 : MoveTable := (.node moves3_part_2596 moves3_part_2597)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2601 : MoveTable := (.node moves3_part_2599 moves3_part_2600)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2602 : MoveTable := (.node moves3_part_2598 moves3_part_2601)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2603 : MoveTable := (.node moves3_part_2595 moves3_part_2602)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2606 : MoveTable := (.node moves3_part_2604 moves3_part_2605)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2608 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2609 : MoveTable := (.node moves3_part_2607 moves3_part_2608)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2610 : MoveTable := (.node moves3_part_2606 moves3_part_2609)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2611 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2613 : MoveTable := (.node moves3_part_2611 moves3_part_2612)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2616 : MoveTable := (.node moves3_part_2614 moves3_part_2615)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2617 : MoveTable := (.node moves3_part_2613 moves3_part_2616)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2618 : MoveTable := (.node moves3_part_2610 moves3_part_2617)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2619 : MoveTable := (.node moves3_part_2603 moves3_part_2618)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2620 : MoveTable := (.node moves3_part_2588 moves3_part_2619)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0), ((-3, -4, 0), (0,
    0, 5), (4, -3, 0)), 0x2d, 0, 0xa71816d2190e4be1113141,
    0xc8c5af949e9a649d022803e75b32af7513e21⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3),
    (0, 5, 0)), 0x36, 0, 0xe67104a0ade5645b048c08, 0xa4d2eb6a5f6a619c1789a7823b9e622990c13⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2623 : MoveTable := (.node moves3_part_2621 moves3_part_2622)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4, 0, -3)), 0x93, 0,
    0x862a923780ec8a20e6882b, 0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0),
    ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2626 : MoveTable := (.node moves3_part_2624 moves3_part_2625)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2627 : MoveTable := (.node moves3_part_2623 moves3_part_2626)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, 3, 4)), 0x1b, 0, 0x23001ca2098835bd0c4a9ae,
    0x3bc200274086b8a4b26a8ce7d6d366750a62fb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x21120c26288074316f729a9,
    0x39d1ad0209c80339aa2ca29d4199b4df5de2f4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2630 : MoveTable := (.node moves3_part_2628 moves3_part_2629)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2633 : MoveTable := (.node moves3_part_2631 moves3_part_2632)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2634 : MoveTable := (.node moves3_part_2630 moves3_part_2633)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2635 : MoveTable := (.node moves3_part_2627 moves3_part_2634)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2638 : MoveTable := (.node moves3_part_2636 moves3_part_2637)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2641 : MoveTable := (.node moves3_part_2639 moves3_part_2640)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2642 : MoveTable := (.node moves3_part_2638 moves3_part_2641)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2645 : MoveTable := (.node moves3_part_2643 moves3_part_2644)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2648 : MoveTable := (.node moves3_part_2646 moves3_part_2647)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2649 : MoveTable := (.node moves3_part_2645 moves3_part_2648)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2650 : MoveTable := (.node moves3_part_2642 moves3_part_2649)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2651 : MoveTable := (.node moves3_part_2635 moves3_part_2650)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2654 : MoveTable := (.node moves3_part_2652 moves3_part_2653)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2657 : MoveTable := (.node moves3_part_2655 moves3_part_2656)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2658 : MoveTable := (.node moves3_part_2654 moves3_part_2657)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2661 : MoveTable := (.node moves3_part_2659 moves3_part_2660)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2664 : MoveTable := (.node moves3_part_2662 moves3_part_2663)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2665 : MoveTable := (.node moves3_part_2661 moves3_part_2664)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2666 : MoveTable := (.node moves3_part_2658 moves3_part_2665)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2669 : MoveTable := (.node moves3_part_2667 moves3_part_2668)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2672 : MoveTable := (.node moves3_part_2670 moves3_part_2671)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2673 : MoveTable := (.node moves3_part_2669 moves3_part_2672)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2676 : MoveTable := (.node moves3_part_2674 moves3_part_2675)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2679 : MoveTable := (.node moves3_part_2677 moves3_part_2678)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2680 : MoveTable := (.node moves3_part_2676 moves3_part_2679)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2681 : MoveTable := (.node moves3_part_2673 moves3_part_2680)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2682 : MoveTable := (.node moves3_part_2666 moves3_part_2681)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2683 : MoveTable := (.node moves3_part_2651 moves3_part_2682)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2684 : MoveTable := (.node moves3_part_2620 moves3_part_2683)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2685 : MoveTable := (.leaf (⟨10, 0, (9,
    0, 0), ((-15, -8, 0), (-8, 15, 0), (0, 0, 17)), 0xe1, 0x11163, 0,
    0x2117b8e608a53a579dde96a6b085ce10905ae3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2686 : MoveTable := (.leaf (⟨3, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8, 0, 15)), 0xc6, 0x3855, 0, 0x26d5024f64483ee6c9c1f9736e0572d15a045a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2687 : MoveTable := (.node moves3_part_2685 moves3_part_2686)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2688 : MoveTable := (.leaf (⟨9, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x1ee121b064429a709b2eabdb2cf234eeac8078⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2689 : MoveTable := (.leaf (⟨7, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x23094c22399ee5ab7ae769542738215ac1dae0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2690 : MoveTable := (.node moves3_part_2688 moves3_part_2689)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2691 : MoveTable := (.node moves3_part_2687 moves3_part_2690)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2692 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x62b3a8a604e0c4ea98c16d418ba23ef2de79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2693 : MoveTable := (.leaf (⟨8, 6, (1, 0, 0), ((1, 12, -12), (-12, -8,
    -9), (12, -9, -8)), 0xe4, 0x2a63, 0, 0x616d4d703c4b8515964a28292c999ddbc735d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2694 : MoveTable := (.node moves3_part_2692 moves3_part_2693)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2695 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -12, 12), (-12, 8,
    9), (12, 9, 8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2696 : MoveTable := (.leaf (⟨9, 5, (16, 0, 0), ((-1, 12, 12), (-12,
    -9,
    8), (12, -8, 9)), 0x8d, 0x1942c, 0, 0x21a43226a18995cf3edb66662aa2d06e76f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2697 : MoveTable := (.node moves3_part_2695 moves3_part_2696)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2698 : MoveTable := (.node moves3_part_2694 moves3_part_2697)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2699 : MoveTable := (.node moves3_part_2691 moves3_part_2698)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2700 : MoveTable := (.leaf (⟨10, 8, (15, 0, 0), ((-9, 12, 8), (12, 1,
    12), (8, 12, -9)), 0xc6, 0xb82a, 0,
    0x1c13ce89b5e59d55a85762523f10d818b10f86⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2701 : MoveTable := (.leaf (⟨3, 11, (2, 0, 0), ((9, -12, 8), (-8, -12,
    -9), (12, 1, -12)), 0x63, 0x8953, 0, 0xd82d57dd74ecd891e993299d941610f1f025⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2702 : MoveTable := (.node moves3_part_2700 moves3_part_2701)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2703 : MoveTable := (.leaf (⟨9, 11, (2, 0, 0), ((9, -8, -12), (-8, 9,
    -12), (12, 12, 1)), 0xb4, 0x851d, 0,
    0xdbd56e8695b89ad2ca49da60ef9a18208cbc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2704 : MoveTable := (.leaf (⟨4, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12, 12, -1)), 0x4b, 0x1942c, 0, 0x263de605a3aa443d983df8ab6a29334520ac1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2705 : MoveTable := (.node moves3_part_2703 moves3_part_2704)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2706 : MoveTable := (.node moves3_part_2702 moves3_part_2705)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2707 : MoveTable := (.leaf (⟨5, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2, 0x10b0b, 0,
    0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2708 : MoveTable := (.leaf (⟨1, 15, (15, 0, 0), ((-9, -8, -12), (-12,
    12, 1), (-8, -9, 12)), 0x78, 0x2a63, 0, 0x51c1acc6a33be9d5a754b21bc909ae97e2420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2709 : MoveTable := (.node moves3_part_2707 moves3_part_2708)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2710 : MoveTable := (.leaf (⟨7, 11, (2, 0, 0), ((9, 12, -8), (-8, 12,
    9), (12, -1, 12)), 0xc9, 0x86ac, 0,
    0xd76abbba970924dd892d97a302a30f328783⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2711 : MoveTable := (.leaf (⟨4, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12,
    9), (-12, 1, 12)), 0x36, 0x1754, 0, 0x1a0d3b7555e0b4cba62473643c58652672f023⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2712 : MoveTable := (.node moves3_part_2710 moves3_part_2711)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2713 : MoveTable := (.node moves3_part_2709 moves3_part_2712)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2714 : MoveTable := (.node moves3_part_2706 moves3_part_2713)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2715 : MoveTable := (.node moves3_part_2699 moves3_part_2714)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2716 : MoveTable := (.leaf (⟨11, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)),
    0xb1, 0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2717 : MoveTable := (.leaf (⟨10, 17, (0, 8, 0),
    ((17, 0, 0), (0, 15, -8), (0, -8, -15)), 0x27, 0x254c1, 0,
    0x39dbce14dbd98d18b9b2935139a01ca213ac88⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2718 : MoveTable := (.node moves3_part_2716 moves3_part_2717)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2720 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2721 : MoveTable := (.node moves3_part_2719 moves3_part_2720)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2722 : MoveTable := (.node moves3_part_2718 moves3_part_2721)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2725 : MoveTable := (.node moves3_part_2723 moves3_part_2724)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2727 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2728 : MoveTable := (.node moves3_part_2726 moves3_part_2727)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2729 : MoveTable := (.node moves3_part_2725 moves3_part_2728)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2730 : MoveTable := (.node moves3_part_2722 moves3_part_2729)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2731 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2733 : MoveTable := (.node moves3_part_2731 moves3_part_2732)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2736 : MoveTable := (.node moves3_part_2734 moves3_part_2735)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2737 : MoveTable := (.node moves3_part_2733 moves3_part_2736)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2740 : MoveTable := (.node moves3_part_2738 moves3_part_2739)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2742 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2743 : MoveTable := (.node moves3_part_2741 moves3_part_2742)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2744 : MoveTable := (.node moves3_part_2740 moves3_part_2743)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2745 : MoveTable := (.node moves3_part_2737 moves3_part_2744)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2746 : MoveTable := (.node moves3_part_2730 moves3_part_2745)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2747 : MoveTable := (.node moves3_part_2715 moves3_part_2746)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2748 : MoveTable := (.leaf (⟨10, 0, (18, 0, 0), ((21, 20, 0), (20,
    -21, 0), (0, 0, 29)), 0xb4, 0x2c053,
    0x1286b1ee216300894b018e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2749 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((21, 0, 20), (0, 29,
    0), (20, 0,
    -21)), 0x6c, 0x2c053, 0x14c691f04c5660206e28447, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2750 : MoveTable := (.node moves3_part_2748 moves3_part_2749)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2751 : MoveTable := (.leaf (⟨9, 3, (11, 0, 0),
    ((-21, 0, 20), (20, 0, 21), (0, 29, 0)), 0x9c, 0x2c419, 0x1cf3a22a82cc96898128064, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2752 : MoveTable := (.leaf (⟨7, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650,
    0x1098c0857b9ac52c22198e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2753 : MoveTable := (.node moves3_part_2751 moves3_part_2752)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2754 : MoveTable := (.node moves3_part_2750 moves3_part_2753)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2755 : MoveTable := (.leaf (⟨0, 10, (10, 0, 0), ((3, 24, 16),
    (-24, 11, -12), (16, 12, -21)), 0xc6, 0x1a14c, 0x18874427040c92154f68d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2756 : MoveTable := (.leaf (⟨8, 6,
    (19, 0, 0), ((-3, -24, 16), (-16, -12, -21), (-24, 11, 12)), 0x63, 0x1942c,
    0x1688a8c0809a43958973c23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2757 : MoveTable := (.node moves3_part_2755 moves3_part_2756)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2758 : MoveTable := (.leaf (⟨11, 10, (10, 0, 0), ((3, 16, 24), (-24,
    -12,
    11), (16, -21, 12)), 0xd2, 0x13a21, 0x10c081c68a4f0228af1b44b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2759 : MoveTable := (.leaf (⟨2, 8, (19, 0, 0),
    ((-3, -16, 24), (16, -21, -12), (-24, -12, -11)), 0x4b, 0x8953, 0x1cd10ccc5c22479d4508109,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2760 : MoveTable := (.node moves3_part_2758 moves3_part_2759)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2761 : MoveTable := (.node moves3_part_2757 moves3_part_2760)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2762 : MoveTable := (.node moves3_part_2754 moves3_part_2761)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2763 : MoveTable := (.leaf (⟨3, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16,
    21, 12)), 0xd2, 0x14e5, 0x16f2422e49443320ed62820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2764 : MoveTable := (.leaf (⟨9, 7, (10, 0, 0), ((3, -16,
    -24), (16, 21, -12), (-24, 12, -11)), 0x4b, 0x1a14c, 0x14989d902ac206990470de2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2765 : MoveTable := (.node moves3_part_2763 moves3_part_2764)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2766 : MoveTable := (.leaf (⟨4, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2767 : MoveTable := (.leaf (⟨4, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21), (-24,
    -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2768 : MoveTable := (.node moves3_part_2766 moves3_part_2767)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2769 : MoveTable := (.node moves3_part_2765 moves3_part_2768)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2770 : MoveTable := (.leaf (⟨10, 12, (8,
    0, 0), ((11, -24, -12), (-24, -3, -16), (-12, -16, 21)), 0xd8, 0xc4e8,
    0x6c73d30009a5091068a8eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2771 : MoveTable := (.leaf (⟨7, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21), (24,
    3, -16)), 0xb1, 0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2772 : MoveTable := (.node moves3_part_2770 moves3_part_2771)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2773 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0),
    ((11, -12, -24), (12, -21, 16), (24, 16, 3)), 0x27, 0x2b214, 0x1c158988516201b4e67c124, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2774 : MoveTable := (.leaf (⟨4, 17, (21, 0, 0), ((-11, 12, -24), (-12,
    21, 16), (-24, -16, 3)), 0x8d, 0x1d284,
    0x2e12d0c2a81168cc77a604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2775 : MoveTable := (.node moves3_part_2773 moves3_part_2774)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2776 : MoveTable := (.node moves3_part_2772 moves3_part_2775)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2777 : MoveTable := (.node moves3_part_2769 moves3_part_2776)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2778 : MoveTable := (.node moves3_part_2762 moves3_part_2777)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2779 : MoveTable := (.leaf (⟨4, 13, (8, 0, 0),
    ((11, 12, -24), (-24, 16, -3), (12, 21, 16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2780 : MoveTable := (.leaf (⟨6, 16, (21, 0, 0), ((-11, -12, -24),
    (-12, -21, 16), (24, -16, -3)), 0x8d, 0x23a42,
    0x1e20408b4b42a399832a22e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2781 : MoveTable := (.node moves3_part_2779 moves3_part_2780)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2782 : MoveTable := (.leaf (⟨6, 17, (8, 0, 0), ((11, 24, -12), (12,
    -16,
    -21), (24, -3, 16)), 0xb1, 0x2b460, 0x1c1414405c58a698674bc90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2783 : MoveTable := (.leaf (⟨11, 17, (21, 0,
    0), ((-11, -24, -12), (-12, 16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x2e2a0028ad4c334e3491f0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2784 : MoveTable := (.node moves3_part_2782 moves3_part_2783)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2785 : MoveTable := (.node moves3_part_2781 moves3_part_2784)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2786 : MoveTable := (.leaf (⟨10, 20, (18, 0, 0), ((21, -16, -12),
    (-16, -3, -24), (-12, -24,
    11)), 0xb4, 0x29622, 0xe02a50a131cd88de132c90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2787 : MoveTable := (.leaf (⟨7, 21, (11, 0, 0), ((-21, 16,
    -12), (16, 3, -24), (-12, -24, -11)), 0xb4, 0x14741, 0x6411696858f1c04e39551, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2788 : MoveTable := (.node moves3_part_2786 moves3_part_2787)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2789 : MoveTable := (.leaf (⟨6, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x64848f4316d8386251e25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2790 : MoveTable := (.leaf (⟨3, 27, (18, 0, 0), ((21, -12, 16), (16,
    24, -3), (12,
    -11, -24)), 0x9c, 0x2a644, 0x830bd265396d44440640a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2791 : MoveTable := (.node moves3_part_2789 moves3_part_2790)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2792 : MoveTable := (.node moves3_part_2788 moves3_part_2791)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2793 : MoveTable := (.node moves3_part_2785 moves3_part_2792)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2794 : MoveTable := (.leaf (⟨9,
    24, (11, 0, 0), ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881,
    0xa173d492358010e2b31e08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2795 : MoveTable := (.leaf (⟨1, 20, (11, 0, 0), ((-21, -12, -16), (16,
    -24, -3),
    (12, 11, -24)), 0x36, 0xd898, 0x7629a97144808df1240cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2796 : MoveTable := (.node moves3_part_2794 moves3_part_2795)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2797 : MoveTable := (.leaf (⟨0, 21, (11, 0,
    0), ((-21, -16, 12), (16, -3, 24), (-12, 24, 11)), 0x1e, 0x1422b, 0x67b02d4ac8870a038a8a7,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2798 : MoveTable := (.leaf (⟨7, 22, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11), (-16, 3, 24)), 0x2d, 0x2074a,
    0xe17ad234298603450891c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2799 : MoveTable := (.node moves3_part_2797 moves3_part_2798)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2800 : MoveTable := (.node moves3_part_2796 moves3_part_2799)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2801 : MoveTable := (.leaf (⟨11, 28, (0, 13, 0), ((29, 0, 0), (0,
    -20, 21), (0, 21, 20)), 0x4e, 0x2521a, 0x211308672002563d0b6b92a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2802 : MoveTable := (.leaf (⟨10, 29, (0,
    11, 0), ((29, 0, 0), (0, -21, 20), (0, 20, 21)), 0xd8, 0x25650, 0x2110188111ca35392d42d8f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2803 : MoveTable := (.node moves3_part_2801 moves3_part_2802)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2806 : MoveTable := (.node moves3_part_2804 moves3_part_2805)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2807 : MoveTable := (.node moves3_part_2803 moves3_part_2806)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2808 : MoveTable := (.node moves3_part_2800 moves3_part_2807)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2809 : MoveTable := (.node moves3_part_2793 moves3_part_2808)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2810 : MoveTable := (.node moves3_part_2778 moves3_part_2809)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2811 : MoveTable := (.node moves3_part_2747 moves3_part_2810)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2812 : MoveTable := (.node moves3_part_2684 moves3_part_2811)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2,
    1, -2)), 0, 0x86ac, 0x12c1287043a2b204076bcc5, 0x2b87c25c69ba41647adbaec28509059748cd47⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2814 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115,
    0x14f60a20439b0098a359127, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2815 : MoveTable := (.node moves3_part_2813 moves3_part_2814)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2816 : MoveTable := (.leaf (⟨4, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1, 2, 2), (-2, 2, -1),
    (-2, -1, 2)), 0, 0x8953, 0x12c5c5c880d4238024299ed,
    0x2b8274cde4a0f65ddbd0f22a2ec04a0253aa71⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2818 : MoveTable := (.node moves3_part_2816 moves3_part_2817)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2819 : MoveTable := (.node moves3_part_2815 moves3_part_2818)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2822 : MoveTable := (.node moves3_part_2820 moves3_part_2821)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2825 : MoveTable := (.node moves3_part_2823 moves3_part_2824)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2826 : MoveTable := (.node moves3_part_2822 moves3_part_2825)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2827 : MoveTable := (.node moves3_part_2819 moves3_part_2826)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2830 : MoveTable := (.node moves3_part_2828 moves3_part_2829)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2833 : MoveTable := (.node moves3_part_2831 moves3_part_2832)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2834 : MoveTable := (.node moves3_part_2830 moves3_part_2833)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2837 : MoveTable := (.node moves3_part_2835 moves3_part_2836)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2840 : MoveTable := (.node moves3_part_2838 moves3_part_2839)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2841 : MoveTable := (.node moves3_part_2837 moves3_part_2840)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2842 : MoveTable := (.node moves3_part_2834 moves3_part_2841)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2843 : MoveTable := (.node moves3_part_2827 moves3_part_2842)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2846 : MoveTable := (.node moves3_part_2844 moves3_part_2845)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2849 : MoveTable := (.node moves3_part_2847 moves3_part_2848)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2850 : MoveTable := (.node moves3_part_2846 moves3_part_2849)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2853 : MoveTable := (.node moves3_part_2851 moves3_part_2852)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2856 : MoveTable := (.node moves3_part_2854 moves3_part_2855)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2857 : MoveTable := (.node moves3_part_2853 moves3_part_2856)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2858 : MoveTable := (.node moves3_part_2850 moves3_part_2857)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2861 : MoveTable := (.node moves3_part_2859 moves3_part_2860)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2864 : MoveTable := (.node moves3_part_2862 moves3_part_2863)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2865 : MoveTable := (.node moves3_part_2861 moves3_part_2864)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2866 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2868 : MoveTable := (.node moves3_part_2866 moves3_part_2867)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2871 : MoveTable := (.node moves3_part_2869 moves3_part_2870)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2872 : MoveTable := (.node moves3_part_2868 moves3_part_2871)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2873 : MoveTable := (.node moves3_part_2865 moves3_part_2872)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2874 : MoveTable := (.node moves3_part_2858 moves3_part_2873)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2875 : MoveTable := (.node moves3_part_2843 moves3_part_2874)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2878 : MoveTable := (.node moves3_part_2876 moves3_part_2877)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0,
    0xe62bd615088e8362c40069, 0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2880 : MoveTable := (.leaf (⟨11, 2, (2, 0,
    0), ((3, -4, 0), (0, 0, 5), (-4, -3, 0)), 0x78, 0, 0xa7720c46ac038c1e90a982,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2881 : MoveTable := (.node moves3_part_2879 moves3_part_2880)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2882 : MoveTable := (.node moves3_part_2878 moves3_part_2881)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)), 0x1b, 0, 0x2303002438865729a94316f, 0x3bc014c20a543442645b1e7a3a57c363badb3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2885 : MoveTable := (.node moves3_part_2883 moves3_part_2884)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2887 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2888 : MoveTable := (.node moves3_part_2886 moves3_part_2887)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2889 : MoveTable := (.node moves3_part_2885 moves3_part_2888)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2890 : MoveTable := (.node moves3_part_2882 moves3_part_2889)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2893 : MoveTable := (.node moves3_part_2891 moves3_part_2892)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2895 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2896 : MoveTable := (.node moves3_part_2894 moves3_part_2895)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2897 : MoveTable := (.node moves3_part_2893 moves3_part_2896)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2900 : MoveTable := (.node moves3_part_2898 moves3_part_2899)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2902 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2903 : MoveTable := (.node moves3_part_2901 moves3_part_2902)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2904 : MoveTable := (.node moves3_part_2900 moves3_part_2903)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2905 : MoveTable := (.node moves3_part_2897 moves3_part_2904)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2906 : MoveTable := (.node moves3_part_2890 moves3_part_2905)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2908 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2909 : MoveTable := (.node moves3_part_2907 moves3_part_2908)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2912 : MoveTable := (.node moves3_part_2910 moves3_part_2911)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2913 : MoveTable := (.node moves3_part_2909 moves3_part_2912)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2916 : MoveTable := (.node moves3_part_2914 moves3_part_2915)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2919 : MoveTable := (.node moves3_part_2917 moves3_part_2918)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2920 : MoveTable := (.node moves3_part_2916 moves3_part_2919)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2921 : MoveTable := (.node moves3_part_2913 moves3_part_2920)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2923 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2924 : MoveTable := (.node moves3_part_2922 moves3_part_2923)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2927 : MoveTable := (.node moves3_part_2925 moves3_part_2926)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2928 : MoveTable := (.node moves3_part_2924 moves3_part_2927)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2931 : MoveTable := (.node moves3_part_2929 moves3_part_2930)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2934 : MoveTable := (.node moves3_part_2932 moves3_part_2933)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2935 : MoveTable := (.node moves3_part_2931 moves3_part_2934)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2936 : MoveTable := (.node moves3_part_2928 moves3_part_2935)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2937 : MoveTable := (.node moves3_part_2921 moves3_part_2936)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2938 : MoveTable := (.node moves3_part_2906 moves3_part_2937)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2939 : MoveTable := (.node moves3_part_2875 moves3_part_2938)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2940 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4,
    0xa12b, 0, 0x23073cc710672ad3bcd6d4b634a4c652805ec3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2941 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 0, 8),
    (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0, 0x211309d37c8e1eeaaaa2f9b2e1896a099b8076⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2942 : MoveTable := (.node moves3_part_2940 moves3_part_2941)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2943 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15, 0, -8), (0, 17,
    0), (8, 0, 15)), 0x93, 0x3a8c, 0,
    0x26d1922c7c80abf0f84db3daa16e2c366d0834⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2944 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8, 15, 0)), 0x87, 0x18561, 0, 0x1b38bc60229923a6f9e7716596bb419d016a81⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2945 : MoveTable := (.node moves3_part_2943 moves3_part_2944)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2946 : MoveTable := (.node moves3_part_2942 moves3_part_2945)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2947 : MoveTable := (.leaf (⟨1, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x20dcf2888ca2d3ae4648cf52cf84b6b0b53bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2948 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x616d4d703c4b8515964a28292c999ddbc735d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2949 : MoveTable := (.node moves3_part_2947 moves3_part_2948)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2950 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, 12, -12), (12, 9,
    8), (-12, 8, 9)), 0xd8, 0x1035c, 0,
    0x23301a2aaeef53211a2332b4cae26d27e63ba⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2951 : MoveTable := (.leaf (⟨5, 7, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (12, 9, -8)), 0x1b, 0x86ac, 0, 0x430a80e3d994825b35e2357ea46ba085e7779⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2952 : MoveTable := (.node moves3_part_2950 moves3_part_2951)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2953 : MoveTable := (.node moves3_part_2949 moves3_part_2952)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2954 : MoveTable := (.node moves3_part_2946 moves3_part_2953)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2955 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2956 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12), (-8, -12, -9)), 0xc6, 0x2959, 0, 0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2957 : MoveTable := (.node moves3_part_2955 moves3_part_2956)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2958 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0), ((9, -8, -12), (12, 12,
    1), (-8, 9, -12)), 0x78, 0x1754, 0,
    0x30d612c6dcf99928fdacdcb5552895c30091d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2959 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (-8, 9, 12)), 0x78, 0xb0a5, 0, 0x1c1b5247ccee95363a2d7a8de1845bc101985c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2960 : MoveTable := (.node moves3_part_2958 moves3_part_2959)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2961 : MoveTable := (.node moves3_part_2957 moves3_part_2960)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2962 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0,
    0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2963 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9, 8, 12), (-12, 12,
    1), (-8, -9, 12)), 0x87, 0x19aa0, 0, 0x2eba73391ed4ea0b58e94d0416f61378e1843⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2964 : MoveTable := (.node moves3_part_2962 moves3_part_2963)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2965 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x2e966d7a24f38955d6a35562f60c408f30f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2966 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9, 12, 8), (-12, 1,
    12), (-8, 12, -9)), 0x93, 0xb544, 0, 0x1c1ccaf64d2672c7aa436ba5b01b861e437062⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2967 : MoveTable := (.node moves3_part_2965 moves3_part_2966)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2968 : MoveTable := (.node moves3_part_2964 moves3_part_2967)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2969 : MoveTable := (.node moves3_part_2961 moves3_part_2968)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2970 : MoveTable := (.node moves3_part_2954 moves3_part_2969)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2971 : MoveTable := (.leaf (⟨10, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)),
    0xb1, 0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2972 : MoveTable := (.leaf (⟨10, 16, (0, 9, 0),
    ((17, 0, 0), (0, -15, 8), (0, -8, -15)), 0x8d, 0x2c419, 0,
    0x3bccb5daac656a2177c10fb14263031e149546⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2973 : MoveTable := (.node moves3_part_2971 moves3_part_2972)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2975 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2976 : MoveTable := (.node moves3_part_2974 moves3_part_2975)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2977 : MoveTable := (.node moves3_part_2973 moves3_part_2976)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2980 : MoveTable := (.node moves3_part_2978 moves3_part_2979)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2982 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2983 : MoveTable := (.node moves3_part_2981 moves3_part_2982)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2984 : MoveTable := (.node moves3_part_2980 moves3_part_2983)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2985 : MoveTable := (.node moves3_part_2977 moves3_part_2984)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2986 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2988 : MoveTable := (.node moves3_part_2986 moves3_part_2987)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2991 : MoveTable := (.node moves3_part_2989 moves3_part_2990)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2992 : MoveTable := (.node moves3_part_2988 moves3_part_2991)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2995 : MoveTable := (.node moves3_part_2993 moves3_part_2994)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2997 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_2998 : MoveTable := (.node moves3_part_2996 moves3_part_2997)
/-- Generated certificate helper. -/
noncomputable def moves3_part_2999 : MoveTable := (.node moves3_part_2995 moves3_part_2998)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3000 : MoveTable := (.node moves3_part_2992 moves3_part_2999)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3001 : MoveTable := (.node moves3_part_2985 moves3_part_3000)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3002 : MoveTable := (.node moves3_part_2970 moves3_part_3001)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3003 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3004 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 0, 20), (-20, 0,
    21), (0, 29,
    0)), 0x36, 0x2c2c2, 0x1cf49970545070b04d20c05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3005 : MoveTable := (.node moves3_part_3003 moves3_part_3004)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3006 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21,
    0, 20), (0, 29, 0), (-20, 0, -21)), 0x39, 0x2c688, 0x14c32e2983c8d70d0038825, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3007 : MoveTable := (.leaf (⟨7,
    1, (11, 0, 0), ((-21, 20, 0), (0, 0, 29), (-20, -21, 0)), 0x2d, 0x254c1,
    0x18a8c0c45b52f7206011ca1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3008 : MoveTable := (.node moves3_part_3006 moves3_part_3007)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3009 : MoveTable := (.node moves3_part_3005 moves3_part_3008)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3010 : MoveTable := (.leaf (⟨5, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d, 0x1cd64064144cb395ea40520, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3011 : MoveTable := (.leaf (⟨9, 4, (10, 0,
    0), ((3, 24, -16), (24, -11, -12), (16, 12, 21)), 0x93, 0x10665, 0x1ca820a188de43992c5b402,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3012 : MoveTable := (.node moves3_part_3010 moves3_part_3011)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3013 : MoveTable := (.leaf (⟨5, 5, (10, 0, 0), ((3, 16, 24), (24, 12,
    -11), (-16, 21, -12)), 0x2d,
    0x8ae2, 0x1eb10d258b8903b4c80282c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3014 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (24, 12, 11)), 0xe1, 0xbb10, 0x10b1008a6c6064958708dcf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3015 : MoveTable := (.node moves3_part_3013 moves3_part_3014)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3016 : MoveTable := (.node moves3_part_3012 moves3_part_3015)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3017 : MoveTable := (.node moves3_part_3009 moves3_part_3016)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3018 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0x14e2c60f410233a4cc6ac40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3019 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11),
    (-16, -21, 12)), 0x87, 0x13305, 0x10c81d313380179544589a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3020 : MoveTable := (.node moves3_part_3018 moves3_part_3019)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3021 : MoveTable := (.leaf (⟨10, 6, (10,
    0, 0), ((3, -24, 16), (16, -12, -21), (24, 11, 12)), 0xc9, 0x19942, 0x16823450019514b0a7185ee,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3022 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 24, 16), (24,
    11, -12), (-16, 12, -21)), 0x93, 0x1a868,
    0x18849a003862e7a8a412c6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3023 : MoveTable := (.node moves3_part_3021 moves3_part_3022)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3024 : MoveTable := (.node moves3_part_3020 moves3_part_3023)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3025 : MoveTable := (.leaf (⟨11, 14, (8, 0, 0), ((11, -24, -12),
    (-12, -16, 21), (-24, -3, -16)), 0xe4, 0x56a1, 0x495b59108de601145820ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3026 : MoveTable := (.leaf (⟨4, 18,
    (21, 0, 0), ((-11, 24, -12), (-24, -3, 16), (12, 16, 21)), 0xd8, 0x29503,
    0x1404a22f10ceb3048e8158d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3027 : MoveTable := (.node moves3_part_3025 moves3_part_3026)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3028 : MoveTable := (.leaf (⟨11, 12, (8, 0, 0), ((11, -12, -24), (-24,
    -16, -3), (-12, 21, -16)), 0xe4, 0x21685, 0x183481cd796020a08654567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3029 : MoveTable := (.leaf (⟨4, 14, (8,
    0, 0), ((11, -12, 24), (-12, 21, 16), (-24, -16, 3)), 0x72, 0x545c, 0x490b1eb33471500a443a07,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3030 : MoveTable := (.node moves3_part_3028 moves3_part_3029)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3031 : MoveTable := (.node moves3_part_3027 moves3_part_3030)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3032 : MoveTable := (.node moves3_part_3024 moves3_part_3031)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3033 : MoveTable := (.node moves3_part_3017 moves3_part_3032)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3034 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16,
    -3), (12, 21, 16)), 0xe4, 0xd898, 0xa8892742de33102e2c1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3035 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0),
    ((-11, -12, -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x1600c0c85246e29de22322d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3036 : MoveTable := (.node moves3_part_3034 moves3_part_3035)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3037 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, 24, -12), (-12,
    16, 21), (-24, 3, -16)), 0x4e,
    0x282a3, 0x122798236456d51404720f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3038 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -24, -12),
    (-24,
    3, 16), (-12, 16, -21)), 0xd8, 0x14741, 0xb32823839092bce2611b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3039 : MoveTable := (.node moves3_part_3037 moves3_part_3038)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3040 : MoveTable := (.node moves3_part_3036 moves3_part_3039)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3041 : MoveTable := (.leaf (⟨6, 25, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (16, 3, 24)), 0x87, 0x232a8,
    0x822adaf0398880543324f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3042 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, 16, -12), (-12,
    -24, -11),
    (16, 3, -24)), 0x78, 0x1d508, 0x25511cc7812d1446b39910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3043 : MoveTable := (.node moves3_part_3041 moves3_part_3042)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3044 : MoveTable := (.leaf (⟨6, 25, (18, 0,
    0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445, 0x44680ac5a1ee8282349a27,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3045 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3), (12, -11, -24)), 0x36,
    0x2205d, 0xc00a5e4621ab74043544e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3046 : MoveTable := (.node moves3_part_3044 moves3_part_3045)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3047 : MoveTable := (.node moves3_part_3043 moves3_part_3046)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3048 : MoveTable := (.node moves3_part_3040 moves3_part_3047)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3049 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0),
    ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881, 0xa173d492358010e2b31e08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3050 : MoveTable := (.leaf (⟨11, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12, 11, -24)), 0xc9, 0x15843,
    0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3051 : MoveTable := (.node moves3_part_3049 moves3_part_3050)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3052 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, 16, -12), (-16,
    3,
    -24), (12, -24, -11)), 0x1e, 0x1422b, 0x67b02d4ac8870a038a8a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3053 : MoveTable := (.leaf (⟨11, 25, (18, 0,
    0), ((21, 16, 12), (12, -24, 11), (16, -3, -24)), 0xd2, 0x23151, 0x82431c07b5651a83089d26,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3054 : MoveTable := (.node moves3_part_3052 moves3_part_3053)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3055 : MoveTable := (.node moves3_part_3051 moves3_part_3054)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3056 : MoveTable := (.leaf (⟨10, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)),
    0x4e, 0x2521a, 0x211308672002563d0b6b92a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3057 : MoveTable := (.leaf (⟨10, 28, (0, 18, 0), ((29, 0, 0), (0,
    21, -20), (0, 20, 21)), 0x72, 0x2c053, 0x230190c1114e0621eb73549, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3058 : MoveTable := (.node moves3_part_3056 moves3_part_3057)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3059 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3061 : MoveTable := (.node moves3_part_3059 moves3_part_3060)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3062 : MoveTable := (.node moves3_part_3058 moves3_part_3061)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3063 : MoveTable := (.node moves3_part_3055 moves3_part_3062)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3064 : MoveTable := (.node moves3_part_3048 moves3_part_3063)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3065 : MoveTable := (.node moves3_part_3033 moves3_part_3064)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3066 : MoveTable := (.node moves3_part_3002 moves3_part_3065)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3067 : MoveTable := (.node moves3_part_2939 moves3_part_3066)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3068 : MoveTable := (.node moves3_part_2812 moves3_part_3067)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3069 : MoveTable := (.node moves3_part_2557 moves3_part_3068)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3072 : MoveTable := (.node moves3_part_3070 moves3_part_3071)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3075 : MoveTable := (.node moves3_part_3073 moves3_part_3074)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3076 : MoveTable := (.node moves3_part_3072 moves3_part_3075)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3079 : MoveTable := (.node moves3_part_3077 moves3_part_3078)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3082 : MoveTable := (.node moves3_part_3080 moves3_part_3081)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3083 : MoveTable := (.node moves3_part_3079 moves3_part_3082)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3084 : MoveTable := (.node moves3_part_3076 moves3_part_3083)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3087 : MoveTable := (.node moves3_part_3085 moves3_part_3086)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3089 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3090 : MoveTable := (.node moves3_part_3088 moves3_part_3089)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3091 : MoveTable := (.node moves3_part_3087 moves3_part_3090)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3092 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3094 : MoveTable := (.node moves3_part_3092 moves3_part_3093)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3097 : MoveTable := (.node moves3_part_3095 moves3_part_3096)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3098 : MoveTable := (.node moves3_part_3094 moves3_part_3097)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3099 : MoveTable := (.node moves3_part_3091 moves3_part_3098)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3100 : MoveTable := (.node moves3_part_3084 moves3_part_3099)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3103 : MoveTable := (.node moves3_part_3101 moves3_part_3102)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3106 : MoveTable := (.node moves3_part_3104 moves3_part_3105)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3107 : MoveTable := (.node moves3_part_3103 moves3_part_3106)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3110 : MoveTable := (.node moves3_part_3108 moves3_part_3109)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3113 : MoveTable := (.node moves3_part_3111 moves3_part_3112)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3114 : MoveTable := (.node moves3_part_3110 moves3_part_3113)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3115 : MoveTable := (.node moves3_part_3107 moves3_part_3114)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3118 : MoveTable := (.node moves3_part_3116 moves3_part_3117)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3120 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3121 : MoveTable := (.node moves3_part_3119 moves3_part_3120)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3122 : MoveTable := (.node moves3_part_3118 moves3_part_3121)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3123 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3125 : MoveTable := (.node moves3_part_3123 moves3_part_3124)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3128 : MoveTable := (.node moves3_part_3126 moves3_part_3127)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3129 : MoveTable := (.node moves3_part_3125 moves3_part_3128)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3130 : MoveTable := (.node moves3_part_3122 moves3_part_3129)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3131 : MoveTable := (.node moves3_part_3115 moves3_part_3130)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3132 : MoveTable := (.node moves3_part_3100 moves3_part_3131)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3135 : MoveTable := (.node moves3_part_3133 moves3_part_3134)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3138 : MoveTable := (.node moves3_part_3136 moves3_part_3137)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3139 : MoveTable := (.node moves3_part_3135 moves3_part_3138)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3141 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3142 : MoveTable := (.node moves3_part_3140 moves3_part_3141)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3143 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3145 : MoveTable := (.node moves3_part_3143 moves3_part_3144)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3146 : MoveTable := (.node moves3_part_3142 moves3_part_3145)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3147 : MoveTable := (.node moves3_part_3139 moves3_part_3146)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3150 : MoveTable := (.node moves3_part_3148 moves3_part_3149)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3153 : MoveTable := (.node moves3_part_3151 moves3_part_3152)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3154 : MoveTable := (.node moves3_part_3150 moves3_part_3153)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3156 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3157 : MoveTable := (.node moves3_part_3155 moves3_part_3156)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3158 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3160 : MoveTable := (.node moves3_part_3158 moves3_part_3159)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3161 : MoveTable := (.node moves3_part_3157 moves3_part_3160)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3162 : MoveTable := (.node moves3_part_3154 moves3_part_3161)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3163 : MoveTable := (.node moves3_part_3147 moves3_part_3162)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3166 : MoveTable := (.node moves3_part_3164 moves3_part_3165)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3169 : MoveTable := (.node moves3_part_3167 moves3_part_3168)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3170 : MoveTable := (.node moves3_part_3166 moves3_part_3169)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3171 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3173 : MoveTable := (.node moves3_part_3171 moves3_part_3172)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3176 : MoveTable := (.node moves3_part_3174 moves3_part_3175)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3177 : MoveTable := (.node moves3_part_3173 moves3_part_3176)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3178 : MoveTable := (.node moves3_part_3170 moves3_part_3177)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3179 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3181 : MoveTable := (.node moves3_part_3179 moves3_part_3180)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3184 : MoveTable := (.node moves3_part_3182 moves3_part_3183)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3185 : MoveTable := (.node moves3_part_3181 moves3_part_3184)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3186 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3188 : MoveTable := (.node moves3_part_3186 moves3_part_3187)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3191 : MoveTable := (.node moves3_part_3189 moves3_part_3190)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3192 : MoveTable := (.node moves3_part_3188 moves3_part_3191)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3193 : MoveTable := (.node moves3_part_3185 moves3_part_3192)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3194 : MoveTable := (.node moves3_part_3178 moves3_part_3193)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3195 : MoveTable := (.node moves3_part_3163 moves3_part_3194)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3196 : MoveTable := (.node moves3_part_3132 moves3_part_3195)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3198 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3199 : MoveTable := (.node moves3_part_3197 moves3_part_3198)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3200 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3202 : MoveTable := (.node moves3_part_3200 moves3_part_3201)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3203 : MoveTable := (.node moves3_part_3199 moves3_part_3202)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3205 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3206 : MoveTable := (.node moves3_part_3204 moves3_part_3205)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3209 : MoveTable := (.node moves3_part_3207 moves3_part_3208)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3210 : MoveTable := (.node moves3_part_3206 moves3_part_3209)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3211 : MoveTable := (.node moves3_part_3203 moves3_part_3210)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3213 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3214 : MoveTable := (.node moves3_part_3212 moves3_part_3213)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3215 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3217 : MoveTable := (.node moves3_part_3215 moves3_part_3216)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3218 : MoveTable := (.node moves3_part_3214 moves3_part_3217)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3221 : MoveTable := (.node moves3_part_3219 moves3_part_3220)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3222 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3224 : MoveTable := (.node moves3_part_3222 moves3_part_3223)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3225 : MoveTable := (.node moves3_part_3221 moves3_part_3224)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3226 : MoveTable := (.node moves3_part_3218 moves3_part_3225)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3227 : MoveTable := (.node moves3_part_3211 moves3_part_3226)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3230 : MoveTable := (.node moves3_part_3228 moves3_part_3229)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3231 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3233 : MoveTable := (.node moves3_part_3231 moves3_part_3232)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3234 : MoveTable := (.node moves3_part_3230 moves3_part_3233)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3237 : MoveTable := (.node moves3_part_3235 moves3_part_3236)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3240 : MoveTable := (.node moves3_part_3238 moves3_part_3239)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3241 : MoveTable := (.node moves3_part_3237 moves3_part_3240)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3242 : MoveTable := (.node moves3_part_3234 moves3_part_3241)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3245 : MoveTable := (.node moves3_part_3243 moves3_part_3244)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3248 : MoveTable := (.node moves3_part_3246 moves3_part_3247)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3249 : MoveTable := (.node moves3_part_3245 moves3_part_3248)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3252 : MoveTable := (.node moves3_part_3250 moves3_part_3251)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3255 : MoveTable := (.node moves3_part_3253 moves3_part_3254)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3256 : MoveTable := (.node moves3_part_3252 moves3_part_3255)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3257 : MoveTable := (.node moves3_part_3249 moves3_part_3256)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3258 : MoveTable := (.node moves3_part_3242 moves3_part_3257)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3259 : MoveTable := (.node moves3_part_3227 moves3_part_3258)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3261 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3262 : MoveTable := (.node moves3_part_3260 moves3_part_3261)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3265 : MoveTable := (.node moves3_part_3263 moves3_part_3264)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3266 : MoveTable := (.node moves3_part_3262 moves3_part_3265)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3268 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3269 : MoveTable := (.node moves3_part_3267 moves3_part_3268)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3272 : MoveTable := (.node moves3_part_3270 moves3_part_3271)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3273 : MoveTable := (.node moves3_part_3269 moves3_part_3272)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3274 : MoveTable := (.node moves3_part_3266 moves3_part_3273)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3277 : MoveTable := (.node moves3_part_3275 moves3_part_3276)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3280 : MoveTable := (.node moves3_part_3278 moves3_part_3279)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3281 : MoveTable := (.node moves3_part_3277 moves3_part_3280)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3283 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3284 : MoveTable := (.node moves3_part_3282 moves3_part_3283)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3287 : MoveTable := (.node moves3_part_3285 moves3_part_3286)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3288 : MoveTable := (.node moves3_part_3284 moves3_part_3287)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3289 : MoveTable := (.node moves3_part_3281 moves3_part_3288)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3290 : MoveTable := (.node moves3_part_3274 moves3_part_3289)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3292 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3293 : MoveTable := (.node moves3_part_3291 moves3_part_3292)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3296 : MoveTable := (.node moves3_part_3294 moves3_part_3295)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3297 : MoveTable := (.node moves3_part_3293 moves3_part_3296)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3299 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3300 : MoveTable := (.node moves3_part_3298 moves3_part_3299)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3301 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3303 : MoveTable := (.node moves3_part_3301 moves3_part_3302)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3304 : MoveTable := (.node moves3_part_3300 moves3_part_3303)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3305 : MoveTable := (.node moves3_part_3297 moves3_part_3304)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3307 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3308 : MoveTable := (.node moves3_part_3306 moves3_part_3307)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3311 : MoveTable := (.node moves3_part_3309 moves3_part_3310)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3312 : MoveTable := (.node moves3_part_3308 moves3_part_3311)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3314 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3315 : MoveTable := (.node moves3_part_3313 moves3_part_3314)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3316 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3318 : MoveTable := (.node moves3_part_3316 moves3_part_3317)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3319 : MoveTable := (.node moves3_part_3315 moves3_part_3318)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3320 : MoveTable := (.node moves3_part_3312 moves3_part_3319)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3321 : MoveTable := (.node moves3_part_3305 moves3_part_3320)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3322 : MoveTable := (.node moves3_part_3290 moves3_part_3321)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3323 : MoveTable := (.node moves3_part_3259 moves3_part_3322)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3324 : MoveTable := (.node moves3_part_3196 moves3_part_3323)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3326 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3327 : MoveTable := (.node moves3_part_3325 moves3_part_3326)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3330 : MoveTable := (.node moves3_part_3328 moves3_part_3329)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3331 : MoveTable := (.node moves3_part_3327 moves3_part_3330)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3334 : MoveTable := (.node moves3_part_3332 moves3_part_3333)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3337 : MoveTable := (.node moves3_part_3335 moves3_part_3336)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3338 : MoveTable := (.node moves3_part_3334 moves3_part_3337)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3339 : MoveTable := (.node moves3_part_3331 moves3_part_3338)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3341 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3342 : MoveTable := (.node moves3_part_3340 moves3_part_3341)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3345 : MoveTable := (.node moves3_part_3343 moves3_part_3344)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3346 : MoveTable := (.node moves3_part_3342 moves3_part_3345)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3349 : MoveTable := (.node moves3_part_3347 moves3_part_3348)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3352 : MoveTable := (.node moves3_part_3350 moves3_part_3351)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3353 : MoveTable := (.node moves3_part_3349 moves3_part_3352)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3354 : MoveTable := (.node moves3_part_3346 moves3_part_3353)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3355 : MoveTable := (.node moves3_part_3339 moves3_part_3354)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3357 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3358 : MoveTable := (.node moves3_part_3356 moves3_part_3357)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3359 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3361 : MoveTable := (.node moves3_part_3359 moves3_part_3360)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3362 : MoveTable := (.node moves3_part_3358 moves3_part_3361)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3365 : MoveTable := (.node moves3_part_3363 moves3_part_3364)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3368 : MoveTable := (.node moves3_part_3366 moves3_part_3367)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3369 : MoveTable := (.node moves3_part_3365 moves3_part_3368)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3370 : MoveTable := (.node moves3_part_3362 moves3_part_3369)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3372 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3373 : MoveTable := (.node moves3_part_3371 moves3_part_3372)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3374 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3376 : MoveTable := (.node moves3_part_3374 moves3_part_3375)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3377 : MoveTable := (.node moves3_part_3373 moves3_part_3376)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3380 : MoveTable := (.node moves3_part_3378 moves3_part_3379)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3383 : MoveTable := (.node moves3_part_3381 moves3_part_3382)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3384 : MoveTable := (.node moves3_part_3380 moves3_part_3383)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3385 : MoveTable := (.node moves3_part_3377 moves3_part_3384)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3386 : MoveTable := (.node moves3_part_3370 moves3_part_3385)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3387 : MoveTable := (.node moves3_part_3355 moves3_part_3386)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3390 : MoveTable := (.node moves3_part_3388 moves3_part_3389)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3393 : MoveTable := (.node moves3_part_3391 moves3_part_3392)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3394 : MoveTable := (.node moves3_part_3390 moves3_part_3393)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3397 : MoveTable := (.node moves3_part_3395 moves3_part_3396)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3400 : MoveTable := (.node moves3_part_3398 moves3_part_3399)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3401 : MoveTable := (.node moves3_part_3397 moves3_part_3400)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3402 : MoveTable := (.node moves3_part_3394 moves3_part_3401)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3405 : MoveTable := (.node moves3_part_3403 moves3_part_3404)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3407 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3408 : MoveTable := (.node moves3_part_3406 moves3_part_3407)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3409 : MoveTable := (.node moves3_part_3405 moves3_part_3408)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3410 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3412 : MoveTable := (.node moves3_part_3410 moves3_part_3411)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3415 : MoveTable := (.node moves3_part_3413 moves3_part_3414)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3416 : MoveTable := (.node moves3_part_3412 moves3_part_3415)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3417 : MoveTable := (.node moves3_part_3409 moves3_part_3416)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3418 : MoveTable := (.node moves3_part_3402 moves3_part_3417)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3421 : MoveTable := (.node moves3_part_3419 moves3_part_3420)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3423 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3424 : MoveTable := (.node moves3_part_3422 moves3_part_3423)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3425 : MoveTable := (.node moves3_part_3421 moves3_part_3424)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3426 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3428 : MoveTable := (.node moves3_part_3426 moves3_part_3427)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3430 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3431 : MoveTable := (.node moves3_part_3429 moves3_part_3430)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3432 : MoveTable := (.node moves3_part_3428 moves3_part_3431)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3433 : MoveTable := (.node moves3_part_3425 moves3_part_3432)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3434 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3436 : MoveTable := (.node moves3_part_3434 moves3_part_3435)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3438 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3439 : MoveTable := (.node moves3_part_3437 moves3_part_3438)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3440 : MoveTable := (.node moves3_part_3436 moves3_part_3439)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3441 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3443 : MoveTable := (.node moves3_part_3441 moves3_part_3442)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3445 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3446 : MoveTable := (.node moves3_part_3444 moves3_part_3445)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3447 : MoveTable := (.node moves3_part_3443 moves3_part_3446)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3448 : MoveTable := (.node moves3_part_3440 moves3_part_3447)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3449 : MoveTable := (.node moves3_part_3433 moves3_part_3448)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3450 : MoveTable := (.node moves3_part_3418 moves3_part_3449)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3451 : MoveTable := (.node moves3_part_3387 moves3_part_3450)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3454 : MoveTable := (.node moves3_part_3452 moves3_part_3453)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3457 : MoveTable := (.node moves3_part_3455 moves3_part_3456)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3458 : MoveTable := (.node moves3_part_3454 moves3_part_3457)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3460 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3461 : MoveTable := (.node moves3_part_3459 moves3_part_3460)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3462 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3464 : MoveTable := (.node moves3_part_3462 moves3_part_3463)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3465 : MoveTable := (.node moves3_part_3461 moves3_part_3464)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3466 : MoveTable := (.node moves3_part_3458 moves3_part_3465)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3469 : MoveTable := (.node moves3_part_3467 moves3_part_3468)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3472 : MoveTable := (.node moves3_part_3470 moves3_part_3471)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3473 : MoveTable := (.node moves3_part_3469 moves3_part_3472)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3475 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3476 : MoveTable := (.node moves3_part_3474 moves3_part_3475)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3477 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3479 : MoveTable := (.node moves3_part_3477 moves3_part_3478)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3480 : MoveTable := (.node moves3_part_3476 moves3_part_3479)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3481 : MoveTable := (.node moves3_part_3473 moves3_part_3480)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3482 : MoveTable := (.node moves3_part_3466 moves3_part_3481)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3485 : MoveTable := (.node moves3_part_3483 moves3_part_3484)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3488 : MoveTable := (.node moves3_part_3486 moves3_part_3487)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3489 : MoveTable := (.node moves3_part_3485 moves3_part_3488)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3490 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3492 : MoveTable := (.node moves3_part_3490 moves3_part_3491)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3495 : MoveTable := (.node moves3_part_3493 moves3_part_3494)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3496 : MoveTable := (.node moves3_part_3492 moves3_part_3495)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3497 : MoveTable := (.node moves3_part_3489 moves3_part_3496)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3498 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3500 : MoveTable := (.node moves3_part_3498 moves3_part_3499)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3503 : MoveTable := (.node moves3_part_3501 moves3_part_3502)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3504 : MoveTable := (.node moves3_part_3500 moves3_part_3503)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3505 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3507 : MoveTable := (.node moves3_part_3505 moves3_part_3506)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3510 : MoveTable := (.node moves3_part_3508 moves3_part_3509)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3511 : MoveTable := (.node moves3_part_3507 moves3_part_3510)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3512 : MoveTable := (.node moves3_part_3504 moves3_part_3511)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3513 : MoveTable := (.node moves3_part_3497 moves3_part_3512)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3514 : MoveTable := (.node moves3_part_3482 moves3_part_3513)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3516 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3517 : MoveTable := (.node moves3_part_3515 moves3_part_3516)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3520 : MoveTable := (.node moves3_part_3518 moves3_part_3519)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3521 : MoveTable := (.node moves3_part_3517 moves3_part_3520)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3523 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3524 : MoveTable := (.node moves3_part_3522 moves3_part_3523)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3527 : MoveTable := (.node moves3_part_3525 moves3_part_3526)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3528 : MoveTable := (.node moves3_part_3524 moves3_part_3527)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3529 : MoveTable := (.node moves3_part_3521 moves3_part_3528)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3531 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3532 : MoveTable := (.node moves3_part_3530 moves3_part_3531)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3535 : MoveTable := (.node moves3_part_3533 moves3_part_3534)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3536 : MoveTable := (.node moves3_part_3532 moves3_part_3535)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3539 : MoveTable := (.node moves3_part_3537 moves3_part_3538)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3540 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3542 : MoveTable := (.node moves3_part_3540 moves3_part_3541)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3543 : MoveTable := (.node moves3_part_3539 moves3_part_3542)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3544 : MoveTable := (.node moves3_part_3536 moves3_part_3543)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3545 : MoveTable := (.node moves3_part_3529 moves3_part_3544)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3547 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3548 : MoveTable := (.node moves3_part_3546 moves3_part_3547)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3549 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3551 : MoveTable := (.node moves3_part_3549 moves3_part_3550)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3552 : MoveTable := (.node moves3_part_3548 moves3_part_3551)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3555 : MoveTable := (.node moves3_part_3553 moves3_part_3554)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3558 : MoveTable := (.node moves3_part_3556 moves3_part_3557)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3559 : MoveTable := (.node moves3_part_3555 moves3_part_3558)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3560 : MoveTable := (.node moves3_part_3552 moves3_part_3559)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3562 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3563 : MoveTable := (.node moves3_part_3561 moves3_part_3562)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3564 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3566 : MoveTable := (.node moves3_part_3564 moves3_part_3565)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3567 : MoveTable := (.node moves3_part_3563 moves3_part_3566)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3570 : MoveTable := (.node moves3_part_3568 moves3_part_3569)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3573 : MoveTable := (.node moves3_part_3571 moves3_part_3572)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3574 : MoveTable := (.node moves3_part_3570 moves3_part_3573)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3575 : MoveTable := (.node moves3_part_3567 moves3_part_3574)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3576 : MoveTable := (.node moves3_part_3560 moves3_part_3575)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3577 : MoveTable := (.node moves3_part_3545 moves3_part_3576)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3578 : MoveTable := (.node moves3_part_3514 moves3_part_3577)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3579 : MoveTable := (.node moves3_part_3451 moves3_part_3578)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3580 : MoveTable := (.node moves3_part_3324 moves3_part_3579)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3583 : MoveTable := (.node moves3_part_3581 moves3_part_3582)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3586 : MoveTable := (.node moves3_part_3584 moves3_part_3585)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3587 : MoveTable := (.node moves3_part_3583 moves3_part_3586)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3589 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3590 : MoveTable := (.node moves3_part_3588 moves3_part_3589)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3593 : MoveTable := (.node moves3_part_3591 moves3_part_3592)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3594 : MoveTable := (.node moves3_part_3590 moves3_part_3593)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3595 : MoveTable := (.node moves3_part_3587 moves3_part_3594)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3598 : MoveTable := (.node moves3_part_3596 moves3_part_3597)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3601 : MoveTable := (.node moves3_part_3599 moves3_part_3600)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3602 : MoveTable := (.node moves3_part_3598 moves3_part_3601)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3603 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3604 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3605 : MoveTable := (.node moves3_part_3603 moves3_part_3604)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3608 : MoveTable := (.node moves3_part_3606 moves3_part_3607)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3609 : MoveTable := (.node moves3_part_3605 moves3_part_3608)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3610 : MoveTable := (.node moves3_part_3602 moves3_part_3609)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3611 : MoveTable := (.node moves3_part_3595 moves3_part_3610)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3614 : MoveTable := (.node moves3_part_3612 moves3_part_3613)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3617 : MoveTable := (.node moves3_part_3615 moves3_part_3616)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3618 : MoveTable := (.node moves3_part_3614 moves3_part_3617)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3621 : MoveTable := (.node moves3_part_3619 moves3_part_3620)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3624 : MoveTable := (.node moves3_part_3622 moves3_part_3623)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3625 : MoveTable := (.node moves3_part_3621 moves3_part_3624)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3626 : MoveTable := (.node moves3_part_3618 moves3_part_3625)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3629 : MoveTable := (.node moves3_part_3627 moves3_part_3628)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3632 : MoveTable := (.node moves3_part_3630 moves3_part_3631)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3633 : MoveTable := (.node moves3_part_3629 moves3_part_3632)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3634 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3635 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3636 : MoveTable := (.node moves3_part_3634 moves3_part_3635)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3637 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3639 : MoveTable := (.node moves3_part_3637 moves3_part_3638)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3640 : MoveTable := (.node moves3_part_3636 moves3_part_3639)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3641 : MoveTable := (.node moves3_part_3633 moves3_part_3640)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3642 : MoveTable := (.node moves3_part_3626 moves3_part_3641)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3643 : MoveTable := (.node moves3_part_3611 moves3_part_3642)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3644 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3646 : MoveTable := (.node moves3_part_3644 moves3_part_3645)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3649 : MoveTable := (.node moves3_part_3647 moves3_part_3648)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3650 : MoveTable := (.node moves3_part_3646 moves3_part_3649)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3653 : MoveTable := (.node moves3_part_3651 moves3_part_3652)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3656 : MoveTable := (.node moves3_part_3654 moves3_part_3655)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3657 : MoveTable := (.node moves3_part_3653 moves3_part_3656)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3658 : MoveTable := (.node moves3_part_3650 moves3_part_3657)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3659 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3661 : MoveTable := (.node moves3_part_3659 moves3_part_3660)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3664 : MoveTable := (.node moves3_part_3662 moves3_part_3663)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3665 : MoveTable := (.node moves3_part_3661 moves3_part_3664)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3668 : MoveTable := (.node moves3_part_3666 moves3_part_3667)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3669 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3671 : MoveTable := (.node moves3_part_3669 moves3_part_3670)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3672 : MoveTable := (.node moves3_part_3668 moves3_part_3671)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3673 : MoveTable := (.node moves3_part_3665 moves3_part_3672)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3674 : MoveTable := (.node moves3_part_3658 moves3_part_3673)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3675 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3677 : MoveTable := (.node moves3_part_3675 moves3_part_3676)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3680 : MoveTable := (.node moves3_part_3678 moves3_part_3679)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3681 : MoveTable := (.node moves3_part_3677 moves3_part_3680)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3684 : MoveTable := (.node moves3_part_3682 moves3_part_3683)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3686 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3687 : MoveTable := (.node moves3_part_3685 moves3_part_3686)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3688 : MoveTable := (.node moves3_part_3684 moves3_part_3687)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3689 : MoveTable := (.node moves3_part_3681 moves3_part_3688)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3690 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3692 : MoveTable := (.node moves3_part_3690 moves3_part_3691)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3695 : MoveTable := (.node moves3_part_3693 moves3_part_3694)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3696 : MoveTable := (.node moves3_part_3692 moves3_part_3695)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3699 : MoveTable := (.node moves3_part_3697 moves3_part_3698)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3701 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3702 : MoveTable := (.node moves3_part_3700 moves3_part_3701)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3703 : MoveTable := (.node moves3_part_3699 moves3_part_3702)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3704 : MoveTable := (.node moves3_part_3696 moves3_part_3703)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3705 : MoveTable := (.node moves3_part_3689 moves3_part_3704)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3706 : MoveTable := (.node moves3_part_3674 moves3_part_3705)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3707 : MoveTable := (.node moves3_part_3643 moves3_part_3706)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3709 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3710 : MoveTable := (.node moves3_part_3708 moves3_part_3709)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3713 : MoveTable := (.node moves3_part_3711 moves3_part_3712)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3714 : MoveTable := (.node moves3_part_3710 moves3_part_3713)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3717 : MoveTable := (.node moves3_part_3715 moves3_part_3716)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3720 : MoveTable := (.node moves3_part_3718 moves3_part_3719)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3721 : MoveTable := (.node moves3_part_3717 moves3_part_3720)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3722 : MoveTable := (.node moves3_part_3714 moves3_part_3721)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3725 : MoveTable := (.node moves3_part_3723 moves3_part_3724)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3728 : MoveTable := (.node moves3_part_3726 moves3_part_3727)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3729 : MoveTable := (.node moves3_part_3725 moves3_part_3728)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3732 : MoveTable := (.node moves3_part_3730 moves3_part_3731)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3735 : MoveTable := (.node moves3_part_3733 moves3_part_3734)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3736 : MoveTable := (.node moves3_part_3732 moves3_part_3735)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3737 : MoveTable := (.node moves3_part_3729 moves3_part_3736)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3738 : MoveTable := (.node moves3_part_3722 moves3_part_3737)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3741 : MoveTable := (.node moves3_part_3739 moves3_part_3740)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3743 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3744 : MoveTable := (.node moves3_part_3742 moves3_part_3743)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3745 : MoveTable := (.node moves3_part_3741 moves3_part_3744)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3746 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3748 : MoveTable := (.node moves3_part_3746 moves3_part_3747)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3751 : MoveTable := (.node moves3_part_3749 moves3_part_3750)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3752 : MoveTable := (.node moves3_part_3748 moves3_part_3751)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3753 : MoveTable := (.node moves3_part_3745 moves3_part_3752)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3756 : MoveTable := (.node moves3_part_3754 moves3_part_3755)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3758 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3759 : MoveTable := (.node moves3_part_3757 moves3_part_3758)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3760 : MoveTable := (.node moves3_part_3756 moves3_part_3759)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3761 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3763 : MoveTable := (.node moves3_part_3761 moves3_part_3762)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3766 : MoveTable := (.node moves3_part_3764 moves3_part_3765)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3767 : MoveTable := (.node moves3_part_3763 moves3_part_3766)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3768 : MoveTable := (.node moves3_part_3760 moves3_part_3767)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3769 : MoveTable := (.node moves3_part_3753 moves3_part_3768)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3770 : MoveTable := (.node moves3_part_3738 moves3_part_3769)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3773 : MoveTable := (.node moves3_part_3771 moves3_part_3772)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3776 : MoveTable := (.node moves3_part_3774 moves3_part_3775)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3777 : MoveTable := (.node moves3_part_3773 moves3_part_3776)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3779 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3780 : MoveTable := (.node moves3_part_3778 moves3_part_3779)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3781 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3783 : MoveTable := (.node moves3_part_3781 moves3_part_3782)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3784 : MoveTable := (.node moves3_part_3780 moves3_part_3783)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3785 : MoveTable := (.node moves3_part_3777 moves3_part_3784)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3788 : MoveTable := (.node moves3_part_3786 moves3_part_3787)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3791 : MoveTable := (.node moves3_part_3789 moves3_part_3790)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3792 : MoveTable := (.node moves3_part_3788 moves3_part_3791)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3794 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3795 : MoveTable := (.node moves3_part_3793 moves3_part_3794)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3796 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3798 : MoveTable := (.node moves3_part_3796 moves3_part_3797)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3799 : MoveTable := (.node moves3_part_3795 moves3_part_3798)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3800 : MoveTable := (.node moves3_part_3792 moves3_part_3799)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3801 : MoveTable := (.node moves3_part_3785 moves3_part_3800)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3804 : MoveTable := (.node moves3_part_3802 moves3_part_3803)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3807 : MoveTable := (.node moves3_part_3805 moves3_part_3806)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3808 : MoveTable := (.node moves3_part_3804 moves3_part_3807)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3810 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3811 : MoveTable := (.node moves3_part_3809 moves3_part_3810)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3814 : MoveTable := (.node moves3_part_3812 moves3_part_3813)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3815 : MoveTable := (.node moves3_part_3811 moves3_part_3814)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3816 : MoveTable := (.node moves3_part_3808 moves3_part_3815)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3817 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3819 : MoveTable := (.node moves3_part_3817 moves3_part_3818)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3822 : MoveTable := (.node moves3_part_3820 moves3_part_3821)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3823 : MoveTable := (.node moves3_part_3819 moves3_part_3822)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3825 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3826 : MoveTable := (.node moves3_part_3824 moves3_part_3825)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3829 : MoveTable := (.node moves3_part_3827 moves3_part_3828)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3830 : MoveTable := (.node moves3_part_3826 moves3_part_3829)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3831 : MoveTable := (.node moves3_part_3823 moves3_part_3830)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3832 : MoveTable := (.node moves3_part_3816 moves3_part_3831)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3833 : MoveTable := (.node moves3_part_3801 moves3_part_3832)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3834 : MoveTable := (.node moves3_part_3770 moves3_part_3833)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3835 : MoveTable := (.node moves3_part_3707 moves3_part_3834)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3837 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3838 : MoveTable := (.node moves3_part_3836 moves3_part_3837)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3841 : MoveTable := (.node moves3_part_3839 moves3_part_3840)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3842 : MoveTable := (.node moves3_part_3838 moves3_part_3841)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3845 : MoveTable := (.node moves3_part_3843 moves3_part_3844)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3848 : MoveTable := (.node moves3_part_3846 moves3_part_3847)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3849 : MoveTable := (.node moves3_part_3845 moves3_part_3848)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3850 : MoveTable := (.node moves3_part_3842 moves3_part_3849)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3853 : MoveTable := (.node moves3_part_3851 moves3_part_3852)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3856 : MoveTable := (.node moves3_part_3854 moves3_part_3855)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3857 : MoveTable := (.node moves3_part_3853 moves3_part_3856)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3860 : MoveTable := (.node moves3_part_3858 moves3_part_3859)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3863 : MoveTable := (.node moves3_part_3861 moves3_part_3862)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3864 : MoveTable := (.node moves3_part_3860 moves3_part_3863)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3865 : MoveTable := (.node moves3_part_3857 moves3_part_3864)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3866 : MoveTable := (.node moves3_part_3850 moves3_part_3865)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3869 : MoveTable := (.node moves3_part_3867 moves3_part_3868)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3872 : MoveTable := (.node moves3_part_3870 moves3_part_3871)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3873 : MoveTable := (.node moves3_part_3869 moves3_part_3872)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3876 : MoveTable := (.node moves3_part_3874 moves3_part_3875)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3879 : MoveTable := (.node moves3_part_3877 moves3_part_3878)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3880 : MoveTable := (.node moves3_part_3876 moves3_part_3879)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3881 : MoveTable := (.node moves3_part_3873 moves3_part_3880)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3884 : MoveTable := (.node moves3_part_3882 moves3_part_3883)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3886 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3887 : MoveTable := (.node moves3_part_3885 moves3_part_3886)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3888 : MoveTable := (.node moves3_part_3884 moves3_part_3887)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3889 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3891 : MoveTable := (.node moves3_part_3889 moves3_part_3890)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3894 : MoveTable := (.node moves3_part_3892 moves3_part_3893)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3895 : MoveTable := (.node moves3_part_3891 moves3_part_3894)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3896 : MoveTable := (.node moves3_part_3888 moves3_part_3895)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3897 : MoveTable := (.node moves3_part_3881 moves3_part_3896)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3898 : MoveTable := (.node moves3_part_3866 moves3_part_3897)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3901 : MoveTable := (.node moves3_part_3899 moves3_part_3900)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3904 : MoveTable := (.node moves3_part_3902 moves3_part_3903)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3905 : MoveTable := (.node moves3_part_3901 moves3_part_3904)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3908 : MoveTable := (.node moves3_part_3906 moves3_part_3907)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3909 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3911 : MoveTable := (.node moves3_part_3909 moves3_part_3910)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3912 : MoveTable := (.node moves3_part_3908 moves3_part_3911)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3913 : MoveTable := (.node moves3_part_3905 moves3_part_3912)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3916 : MoveTable := (.node moves3_part_3914 moves3_part_3915)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3919 : MoveTable := (.node moves3_part_3917 moves3_part_3918)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3920 : MoveTable := (.node moves3_part_3916 moves3_part_3919)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3921 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3922 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3923 : MoveTable := (.node moves3_part_3921 moves3_part_3922)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3924 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3926 : MoveTable := (.node moves3_part_3924 moves3_part_3925)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3927 : MoveTable := (.node moves3_part_3923 moves3_part_3926)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3928 : MoveTable := (.node moves3_part_3920 moves3_part_3927)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3929 : MoveTable := (.node moves3_part_3913 moves3_part_3928)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3932 : MoveTable := (.node moves3_part_3930 moves3_part_3931)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3935 : MoveTable := (.node moves3_part_3933 moves3_part_3934)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3936 : MoveTable := (.node moves3_part_3932 moves3_part_3935)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3937 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3939 : MoveTable := (.node moves3_part_3937 moves3_part_3938)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3942 : MoveTable := (.node moves3_part_3940 moves3_part_3941)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3943 : MoveTable := (.node moves3_part_3939 moves3_part_3942)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3944 : MoveTable := (.node moves3_part_3936 moves3_part_3943)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3945 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3947 : MoveTable := (.node moves3_part_3945 moves3_part_3946)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3950 : MoveTable := (.node moves3_part_3948 moves3_part_3949)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3951 : MoveTable := (.node moves3_part_3947 moves3_part_3950)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3952 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3954 : MoveTable := (.node moves3_part_3952 moves3_part_3953)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3957 : MoveTable := (.node moves3_part_3955 moves3_part_3956)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3958 : MoveTable := (.node moves3_part_3954 moves3_part_3957)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3959 : MoveTable := (.node moves3_part_3951 moves3_part_3958)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3960 : MoveTable := (.node moves3_part_3944 moves3_part_3959)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3961 : MoveTable := (.node moves3_part_3929 moves3_part_3960)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3962 : MoveTable := (.node moves3_part_3898 moves3_part_3961)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3964 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3965 : MoveTable := (.node moves3_part_3963 moves3_part_3964)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3966 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3968 : MoveTable := (.node moves3_part_3966 moves3_part_3967)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3969 : MoveTable := (.node moves3_part_3965 moves3_part_3968)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3971 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3972 : MoveTable := (.node moves3_part_3970 moves3_part_3971)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3975 : MoveTable := (.node moves3_part_3973 moves3_part_3974)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3976 : MoveTable := (.node moves3_part_3972 moves3_part_3975)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3977 : MoveTable := (.node moves3_part_3969 moves3_part_3976)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3979 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3980 : MoveTable := (.node moves3_part_3978 moves3_part_3979)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3981 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3983 : MoveTable := (.node moves3_part_3981 moves3_part_3982)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3984 : MoveTable := (.node moves3_part_3980 moves3_part_3983)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3987 : MoveTable := (.node moves3_part_3985 moves3_part_3986)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3988 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3990 : MoveTable := (.node moves3_part_3988 moves3_part_3989)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3991 : MoveTable := (.node moves3_part_3987 moves3_part_3990)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3992 : MoveTable := (.node moves3_part_3984 moves3_part_3991)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3993 : MoveTable := (.node moves3_part_3977 moves3_part_3992)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3996 : MoveTable := (.node moves3_part_3994 moves3_part_3995)
/-- Generated certificate helper. -/
noncomputable def moves3_part_3997 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_3999 : MoveTable := (.node moves3_part_3997 moves3_part_3998)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4000 : MoveTable := (.node moves3_part_3996 moves3_part_3999)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4003 : MoveTable := (.node moves3_part_4001 moves3_part_4002)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4006 : MoveTable := (.node moves3_part_4004 moves3_part_4005)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4007 : MoveTable := (.node moves3_part_4003 moves3_part_4006)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4008 : MoveTable := (.node moves3_part_4000 moves3_part_4007)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4011 : MoveTable := (.node moves3_part_4009 moves3_part_4010)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4014 : MoveTable := (.node moves3_part_4012 moves3_part_4013)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4015 : MoveTable := (.node moves3_part_4011 moves3_part_4014)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4018 : MoveTable := (.node moves3_part_4016 moves3_part_4017)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4021 : MoveTable := (.node moves3_part_4019 moves3_part_4020)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4022 : MoveTable := (.node moves3_part_4018 moves3_part_4021)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4023 : MoveTable := (.node moves3_part_4015 moves3_part_4022)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4024 : MoveTable := (.node moves3_part_4008 moves3_part_4023)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4025 : MoveTable := (.node moves3_part_3993 moves3_part_4024)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4027 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4028 : MoveTable := (.node moves3_part_4026 moves3_part_4027)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4031 : MoveTable := (.node moves3_part_4029 moves3_part_4030)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4032 : MoveTable := (.node moves3_part_4028 moves3_part_4031)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4034 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4035 : MoveTable := (.node moves3_part_4033 moves3_part_4034)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4038 : MoveTable := (.node moves3_part_4036 moves3_part_4037)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4039 : MoveTable := (.node moves3_part_4035 moves3_part_4038)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4040 : MoveTable := (.node moves3_part_4032 moves3_part_4039)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4043 : MoveTable := (.node moves3_part_4041 moves3_part_4042)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4046 : MoveTable := (.node moves3_part_4044 moves3_part_4045)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4047 : MoveTable := (.node moves3_part_4043 moves3_part_4046)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4049 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4050 : MoveTable := (.node moves3_part_4048 moves3_part_4049)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4053 : MoveTable := (.node moves3_part_4051 moves3_part_4052)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4054 : MoveTable := (.node moves3_part_4050 moves3_part_4053)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4055 : MoveTable := (.node moves3_part_4047 moves3_part_4054)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4056 : MoveTable := (.node moves3_part_4040 moves3_part_4055)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4059 : MoveTable := (.node moves3_part_4057 moves3_part_4058)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4062 : MoveTable := (.node moves3_part_4060 moves3_part_4061)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4063 : MoveTable := (.node moves3_part_4059 moves3_part_4062)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4065 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4066 : MoveTable := (.node moves3_part_4064 moves3_part_4065)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4067 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4069 : MoveTable := (.node moves3_part_4067 moves3_part_4068)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4070 : MoveTable := (.node moves3_part_4066 moves3_part_4069)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4071 : MoveTable := (.node moves3_part_4063 moves3_part_4070)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4074 : MoveTable := (.node moves3_part_4072 moves3_part_4073)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4075 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4077 : MoveTable := (.node moves3_part_4075 moves3_part_4076)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4078 : MoveTable := (.node moves3_part_4074 moves3_part_4077)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4080 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4081 : MoveTable := (.node moves3_part_4079 moves3_part_4080)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4082 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3_part_4084 : MoveTable := (.node moves3_part_4082 moves3_part_4083)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4085 : MoveTable := (.node moves3_part_4081 moves3_part_4084)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4086 : MoveTable := (.node moves3_part_4078 moves3_part_4085)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4087 : MoveTable := (.node moves3_part_4071 moves3_part_4086)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4088 : MoveTable := (.node moves3_part_4056 moves3_part_4087)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4089 : MoveTable := (.node moves3_part_4025 moves3_part_4088)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4090 : MoveTable := (.node moves3_part_3962 moves3_part_4089)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4091 : MoveTable := (.node moves3_part_3835 moves3_part_4090)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4092 : MoveTable := (.node moves3_part_3580 moves3_part_4091)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4093 : MoveTable := (.node moves3_part_3069 moves3_part_4092)
/-- Generated certificate helper. -/
noncomputable def moves3_part_4094 : MoveTable := (.node moves3_part_2046 moves3_part_4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves3_part_4094
private theorem moves_x0 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 0 k l (moves.get 11 (0 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x1 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 1 k l (moves.get 11 (1 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x2 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 2 k l (moves.get 11 (2 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x3 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 3 k l (moves.get 11 (3 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x4 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 4 k l (moves.get 11 (4 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x5 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 5 k l (moves.get 11 (5 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x6 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 6 k l (moves.get 11 (6 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x7 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 7 k l (moves.get 11 (7 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x8 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 8 k l (moves.get 11 (8 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x9 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 9 k l (moves.get 11 (9 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x10 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 10 k l (moves.get 11 (10 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x11 : (List.range 4).all (fun k => (List.range (dirsOf dirs17 dirs29
  k).length).all (fun l => validMove 17 29 dirs17 dirs29 11 k l (moves.get 11 (11 * 128 + k * 32 +
  l)))) = true := by decide +kernel

theorem moves_ok : validMoveTable 17 29 dirs17 dirs29 moves = true := by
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

end Sun273568.Quad.Prune3
