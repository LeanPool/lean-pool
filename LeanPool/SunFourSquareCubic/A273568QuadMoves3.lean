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
noncomputable def moves3Part0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0002 : MoveTable := (.node moves3Part0000 moves3Part0001)
/-- Generated certificate helper. -/
noncomputable def moves3Part0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1a88292f1c42b018a2238ec,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2, -2), (2, 1,
    -2), (2, -2, 1)), 0, 0x1b1a, 0x1897416a8890338404315af,
    0x31537090ebdb276999b8b63b26815940851e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0005 : MoveTable := (.node moves3Part0003 moves3Part0004)
/-- Generated certificate helper. -/
noncomputable def moves3Part0006 : MoveTable := (.node moves3Part0002 moves3Part0005)
/-- Generated certificate helper. -/
noncomputable def moves3Part0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0009 : MoveTable := (.node moves3Part0007 moves3Part0008)
/-- Generated certificate helper. -/
noncomputable def moves3Part0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0012 : MoveTable := (.node moves3Part0010 moves3Part0011)
/-- Generated certificate helper. -/
noncomputable def moves3Part0013 : MoveTable := (.node moves3Part0009 moves3Part0012)
/-- Generated certificate helper. -/
noncomputable def moves3Part0014 : MoveTable := (.node moves3Part0006 moves3Part0013)
/-- Generated certificate helper. -/
noncomputable def moves3Part0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0017 : MoveTable := (.node moves3Part0015 moves3Part0016)
/-- Generated certificate helper. -/
noncomputable def moves3Part0018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0020 : MoveTable := (.node moves3Part0018 moves3Part0019)
/-- Generated certificate helper. -/
noncomputable def moves3Part0021 : MoveTable := (.node moves3Part0017 moves3Part0020)
/-- Generated certificate helper. -/
noncomputable def moves3Part0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0024 : MoveTable := (.node moves3Part0022 moves3Part0023)
/-- Generated certificate helper. -/
noncomputable def moves3Part0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0027 : MoveTable := (.node moves3Part0025 moves3Part0026)
/-- Generated certificate helper. -/
noncomputable def moves3Part0028 : MoveTable := (.node moves3Part0024 moves3Part0027)
/-- Generated certificate helper. -/
noncomputable def moves3Part0029 : MoveTable := (.node moves3Part0021 moves3Part0028)
/-- Generated certificate helper. -/
noncomputable def moves3Part0030 : MoveTable := (.node moves3Part0014 moves3Part0029)
/-- Generated certificate helper. -/
noncomputable def moves3Part0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0033 : MoveTable := (.node moves3Part0031 moves3Part0032)
/-- Generated certificate helper. -/
noncomputable def moves3Part0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0035 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0036 : MoveTable := (.node moves3Part0034 moves3Part0035)
/-- Generated certificate helper. -/
noncomputable def moves3Part0037 : MoveTable := (.node moves3Part0033 moves3Part0036)
/-- Generated certificate helper. -/
noncomputable def moves3Part0038 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0040 : MoveTable := (.node moves3Part0038 moves3Part0039)
/-- Generated certificate helper. -/
noncomputable def moves3Part0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0043 : MoveTable := (.node moves3Part0041 moves3Part0042)
/-- Generated certificate helper. -/
noncomputable def moves3Part0044 : MoveTable := (.node moves3Part0040 moves3Part0043)
/-- Generated certificate helper. -/
noncomputable def moves3Part0045 : MoveTable := (.node moves3Part0037 moves3Part0044)
/-- Generated certificate helper. -/
noncomputable def moves3Part0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0048 : MoveTable := (.node moves3Part0046 moves3Part0047)
/-- Generated certificate helper. -/
noncomputable def moves3Part0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0050 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0051 : MoveTable := (.node moves3Part0049 moves3Part0050)
/-- Generated certificate helper. -/
noncomputable def moves3Part0052 : MoveTable := (.node moves3Part0048 moves3Part0051)
/-- Generated certificate helper. -/
noncomputable def moves3Part0053 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0055 : MoveTable := (.node moves3Part0053 moves3Part0054)
/-- Generated certificate helper. -/
noncomputable def moves3Part0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0058 : MoveTable := (.node moves3Part0056 moves3Part0057)
/-- Generated certificate helper. -/
noncomputable def moves3Part0059 : MoveTable := (.node moves3Part0055 moves3Part0058)
/-- Generated certificate helper. -/
noncomputable def moves3Part0060 : MoveTable := (.node moves3Part0052 moves3Part0059)
/-- Generated certificate helper. -/
noncomputable def moves3Part0061 : MoveTable := (.node moves3Part0045 moves3Part0060)
/-- Generated certificate helper. -/
noncomputable def moves3Part0062 : MoveTable := (.node moves3Part0030 moves3Part0061)
/-- Generated certificate helper. -/
noncomputable def moves3Part0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b, 0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0065 : MoveTable := (.node moves3Part0063 moves3Part0064)
/-- Generated certificate helper. -/
noncomputable def moves3Part0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0, 5, 0),
    (4, 0, 3)), 0x39, 0,
    0xc43b1e048caa83a285882d, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0067 : MoveTable := (.leaf (⟨7, 2, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (4, 3, 0)), 0xd2, 0, 0xe5438865b4608452f0b142,
    0x106a6927be71600c8a74192dd4ab6cf9d0be22⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0068 : MoveTable := (.node moves3Part0066 moves3Part0067)
/-- Generated certificate helper. -/
noncomputable def moves3Part0069 : MoveTable := (.node moves3Part0065 moves3Part0068)
/-- Generated certificate helper. -/
noncomputable def moves3Part0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0,
    0), (0, -4, 3), (0, 3, 4)), 0x4e, 0, 0x2110188111ca35392d42d8f,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0072 : MoveTable := (.node moves3Part0070 moves3Part0071)
/-- Generated certificate helper. -/
noncomputable def moves3Part0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0075 : MoveTable := (.node moves3Part0073 moves3Part0074)
/-- Generated certificate helper. -/
noncomputable def moves3Part0076 : MoveTable := (.node moves3Part0072 moves3Part0075)
/-- Generated certificate helper. -/
noncomputable def moves3Part0077 : MoveTable := (.node moves3Part0069 moves3Part0076)
/-- Generated certificate helper. -/
noncomputable def moves3Part0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0080 : MoveTable := (.node moves3Part0078 moves3Part0079)
/-- Generated certificate helper. -/
noncomputable def moves3Part0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0083 : MoveTable := (.node moves3Part0081 moves3Part0082)
/-- Generated certificate helper. -/
noncomputable def moves3Part0084 : MoveTable := (.node moves3Part0080 moves3Part0083)
/-- Generated certificate helper. -/
noncomputable def moves3Part0085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0087 : MoveTable := (.node moves3Part0085 moves3Part0086)
/-- Generated certificate helper. -/
noncomputable def moves3Part0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0090 : MoveTable := (.node moves3Part0088 moves3Part0089)
/-- Generated certificate helper. -/
noncomputable def moves3Part0091 : MoveTable := (.node moves3Part0087 moves3Part0090)
/-- Generated certificate helper. -/
noncomputable def moves3Part0092 : MoveTable := (.node moves3Part0084 moves3Part0091)
/-- Generated certificate helper. -/
noncomputable def moves3Part0093 : MoveTable := (.node moves3Part0077 moves3Part0092)
/-- Generated certificate helper. -/
noncomputable def moves3Part0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0096 : MoveTable := (.node moves3Part0094 moves3Part0095)
/-- Generated certificate helper. -/
noncomputable def moves3Part0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0099 : MoveTable := (.node moves3Part0097 moves3Part0098)
/-- Generated certificate helper. -/
noncomputable def moves3Part0100 : MoveTable := (.node moves3Part0096 moves3Part0099)
/-- Generated certificate helper. -/
noncomputable def moves3Part0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0102 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0103 : MoveTable := (.node moves3Part0101 moves3Part0102)
/-- Generated certificate helper. -/
noncomputable def moves3Part0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0106 : MoveTable := (.node moves3Part0104 moves3Part0105)
/-- Generated certificate helper. -/
noncomputable def moves3Part0107 : MoveTable := (.node moves3Part0103 moves3Part0106)
/-- Generated certificate helper. -/
noncomputable def moves3Part0108 : MoveTable := (.node moves3Part0100 moves3Part0107)
/-- Generated certificate helper. -/
noncomputable def moves3Part0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0111 : MoveTable := (.node moves3Part0109 moves3Part0110)
/-- Generated certificate helper. -/
noncomputable def moves3Part0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0114 : MoveTable := (.node moves3Part0112 moves3Part0113)
/-- Generated certificate helper. -/
noncomputable def moves3Part0115 : MoveTable := (.node moves3Part0111 moves3Part0114)
/-- Generated certificate helper. -/
noncomputable def moves3Part0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0117 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0118 : MoveTable := (.node moves3Part0116 moves3Part0117)
/-- Generated certificate helper. -/
noncomputable def moves3Part0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0121 : MoveTable := (.node moves3Part0119 moves3Part0120)
/-- Generated certificate helper. -/
noncomputable def moves3Part0122 : MoveTable := (.node moves3Part0118 moves3Part0121)
/-- Generated certificate helper. -/
noncomputable def moves3Part0123 : MoveTable := (.node moves3Part0115 moves3Part0122)
/-- Generated certificate helper. -/
noncomputable def moves3Part0124 : MoveTable := (.node moves3Part0108 moves3Part0123)
/-- Generated certificate helper. -/
noncomputable def moves3Part0125 : MoveTable := (.node moves3Part0093 moves3Part0124)
/-- Generated certificate helper. -/
noncomputable def moves3Part0126 : MoveTable := (.node moves3Part0062 moves3Part0125)
/-- Generated certificate helper. -/
noncomputable def moves3Part0127 : MoveTable := (.leaf (⟨11, 1, (8,
    0, 0), ((15, 8, 0), (0, 0, 17), (8, -15, 0)), 0x78, 0x3362, 0,
    0x26d6488a1822fc5b9dbe4e974106aed650ea82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0128 : MoveTable := (.leaf (⟨9, 2, (8, 0, 0), ((15, 0, 8), (0, 17, 0),
    (-8, 0, 15)), 0x39, 0x1888d, 0, 0x19228db09b960edb26ba3984d1ea890fad8835⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0129 : MoveTable := (.node moves3Part0127 moves3Part0128)
/-- Generated certificate helper. -/
noncomputable def moves3Part0130 : MoveTable := (.leaf (⟨9, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8, 0, 15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0131 : MoveTable := (.leaf (⟨11, 1, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x26d7c4035124c49f37ef2d82af753220e15341⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0132 : MoveTable := (.node moves3Part0130 moves3Part0131)
/-- Generated certificate helper. -/
noncomputable def moves3Part0133 : MoveTable := (.node moves3Part0129 moves3Part0132)
/-- Generated certificate helper. -/
noncomputable def moves3Part0134 : MoveTable := (.leaf (⟨7, 4, (16, 0, 0), ((-1, -12, -12), (-12,
    9, -8), (-12, -8, 9)), 0x27, 0x1ab01,
    0, 0x1cc76598903bb34673c923a5555c30da5b9d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0135 : MoveTable := (.leaf (⟨8, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9, -8), (12, 8, 9)), 0x72, 0x8ae2, 0, 0x43759540b0079e135845ab3234579257df33d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0136 : MoveTable := (.node moves3Part0134 moves3Part0135)
/-- Generated certificate helper. -/
noncomputable def moves3Part0137 : MoveTable := (.leaf (⟨8, 7, (1, 0, 0), ((1, -12, 12), (-12, -9,
    -8), (-12, 8, 9)), 0x8d, 0x851d, 0,
    0x4338181a2ace5b630aa713bc88f2e906ee79b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0138 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0139 : MoveTable := (.node moves3Part0137 moves3Part0138)
/-- Generated certificate helper. -/
noncomputable def moves3Part0140 : MoveTable := (.node moves3Part0136 moves3Part0139)
/-- Generated certificate helper. -/
noncomputable def moves3Part0141 : MoveTable := (.node moves3Part0133 moves3Part0140)
/-- Generated certificate helper. -/
noncomputable def moves3Part0142 : MoveTable := (.leaf (⟨11, 12, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (-12, -1, -12)), 0x63,
    0x1a868, 0, 0x24323f05d5235cd9cb4f5a643373b860700b8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0143 : MoveTable := (.leaf (⟨4, 12, (2, 0, 0), ((9, -12,
    8), (8, 12, 9), (-12, -1, 12)), 0x9c, 0x13948, 0, 0x72790b8a6ab1b656eea4cd6227b0dcf00704a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0144 : MoveTable := (.node moves3Part0142 moves3Part0143)
/-- Generated certificate helper. -/
noncomputable def moves3Part0145 : MoveTable := (.leaf (⟨0, 13, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12), (-12, -12, -1)), 0x1e, 0xb544,
    0, 0x73cecb0750957a30cb9d5cd593169a420817d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0146 : MoveTable := (.leaf (⟨3, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x180a59eadc74b3c27746385cd5c64c82d1107d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0147 : MoveTable := (.node moves3Part0145 moves3Part0146)
/-- Generated certificate helper. -/
noncomputable def moves3Part0148 : MoveTable := (.node moves3Part0144 moves3Part0147)
/-- Generated certificate helper. -/
noncomputable def moves3Part0149 : MoveTable := (.leaf (⟨3, 10, (15, 0, 0), ((-9, -8, 12), (8, 9,
    12), (12, -12, 1)), 0x1e, 0x2959, 0,
    0x1805ea3b53ed42f308bce076864933ab9e8c82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0150 : MoveTable := (.leaf (⟨0, 10, (15, 0, 0), ((-9, -8, -12), (8, 9,
    -12), (12, -12, -1)), 0x4b, 0x108e9, 0, 0xcd2f717aa96e15189dcf00b53271b35e9062⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0151 : MoveTable := (.node moves3Part0149 moves3Part0150)
/-- Generated certificate helper. -/
noncomputable def moves3Part0152 : MoveTable := (.leaf (⟨4, 12, (15, 0, 0), ((-9, -12, 8), (-8,
    12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x728d754c148f6993d72f3681ee1dcd0c50b80⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0153 : MoveTable := (.leaf (⟨11, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0154 : MoveTable := (.node moves3Part0152 moves3Part0153)
/-- Generated certificate helper. -/
noncomputable def moves3Part0155 : MoveTable := (.node moves3Part0151 moves3Part0154)
/-- Generated certificate helper. -/
noncomputable def moves3Part0156 : MoveTable := (.node moves3Part0148 moves3Part0155)
/-- Generated certificate helper. -/
noncomputable def moves3Part0157 : MoveTable := (.node moves3Part0141 moves3Part0156)
/-- Generated certificate helper. -/
noncomputable def moves3Part0158 : MoveTable := (.leaf (⟨0, 16, (0, 8, 0), ((-17, 0, 0), (0, 15,
    8), (0, 8, -15)),
    0x27, 0x254c1, 0, 0x39d6e74e8d6d2452eb26367808736002f4a8a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0159 : MoveTable := (.leaf (⟨1, 16, (0, 2, 0),
    ((-17, 0, 0), (0, -8, -15), (0, 15, -8)), 0xe4, 0x2c053, 0,
    0x3bcaba59b363ac2cf4da09704de20c1832992a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0160 : MoveTable := (.node moves3Part0158 moves3Part0159)
/-- Generated certificate helper. -/
noncomputable def moves3Part0161 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0162 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0163 : MoveTable := (.node moves3Part0161 moves3Part0162)
/-- Generated certificate helper. -/
noncomputable def moves3Part0164 : MoveTable := (.node moves3Part0160 moves3Part0163)
/-- Generated certificate helper. -/
noncomputable def moves3Part0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0167 : MoveTable := (.node moves3Part0165 moves3Part0166)
/-- Generated certificate helper. -/
noncomputable def moves3Part0168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0169 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0170 : MoveTable := (.node moves3Part0168 moves3Part0169)
/-- Generated certificate helper. -/
noncomputable def moves3Part0171 : MoveTable := (.node moves3Part0167 moves3Part0170)
/-- Generated certificate helper. -/
noncomputable def moves3Part0172 : MoveTable := (.node moves3Part0164 moves3Part0171)
/-- Generated certificate helper. -/
noncomputable def moves3Part0173 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0175 : MoveTable := (.node moves3Part0173 moves3Part0174)
/-- Generated certificate helper. -/
noncomputable def moves3Part0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0178 : MoveTable := (.node moves3Part0176 moves3Part0177)
/-- Generated certificate helper. -/
noncomputable def moves3Part0179 : MoveTable := (.node moves3Part0175 moves3Part0178)
/-- Generated certificate helper. -/
noncomputable def moves3Part0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0182 : MoveTable := (.node moves3Part0180 moves3Part0181)
/-- Generated certificate helper. -/
noncomputable def moves3Part0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0184 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0185 : MoveTable := (.node moves3Part0183 moves3Part0184)
/-- Generated certificate helper. -/
noncomputable def moves3Part0186 : MoveTable := (.node moves3Part0182 moves3Part0185)
/-- Generated certificate helper. -/
noncomputable def moves3Part0187 : MoveTable := (.node moves3Part0179 moves3Part0186)
/-- Generated certificate helper. -/
noncomputable def moves3Part0188 : MoveTable := (.node moves3Part0172 moves3Part0187)
/-- Generated certificate helper. -/
noncomputable def moves3Part0189 : MoveTable := (.node moves3Part0157 moves3Part0188)
/-- Generated certificate helper. -/
noncomputable def moves3Part0190 : MoveTable := (.leaf (⟨11, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29), (-20, 21, 0)), 0xd2, 0x2c2c2,
    0x14c4bd6d31230181c809ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0191 : MoveTable := (.leaf (⟨9, 2, (11, 0, 0), ((-21, 0, -20), (0, 29,
    0), (20, 0,
    -21)), 0x93, 0x2c688, 0x1ab51d10745851bc0930824, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0192 : MoveTable := (.node moves3Part0190 moves3Part0191)
/-- Generated certificate helper. -/
noncomputable def moves3Part0193 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((21,
    0, -20), (0, 29, 0), (-20, 0, -21)), 0xc6, 0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0194 : MoveTable := (.leaf (⟨11, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (20, 21, 0)), 0x87, 0x2c419,
    0x14c844866ade943803114e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0195 : MoveTable := (.node moves3Part0193 moves3Part0194)
/-- Generated certificate helper. -/
noncomputable def moves3Part0196 : MoveTable := (.node moves3Part0192 moves3Part0195)
/-- Generated certificate helper. -/
noncomputable def moves3Part0197 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d, 0x1cd64064144cb395ea40520, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0198 : MoveTable := (.leaf (⟨10, 4, (19,
    0, 0), ((-3, -24, 16), (-24, 11, 12), (-16, -12, -21)), 0x93, 0x10665,
    0x1ca820a188de43992c5b402, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0199 : MoveTable := (.node moves3Part0197 moves3Part0198)
/-- Generated certificate helper. -/
noncomputable def moves3Part0200 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63, 0x18f185a78a8b03388b12408, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0201 : MoveTable := (.leaf (⟨7, 11, (10, 0,
    0), ((3, 16, -24), (-24, -12, -11), (-16, 21, 12)), 0x2d, 0x19942, 0x1a9008ef44226595c41858a,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0202 : MoveTable := (.node moves3Part0200 moves3Part0201)
/-- Generated certificate helper. -/
noncomputable def moves3Part0203 : MoveTable := (.node moves3Part0199 moves3Part0202)
/-- Generated certificate helper. -/
noncomputable def moves3Part0204 : MoveTable := (.node moves3Part0196 moves3Part0203)
/-- Generated certificate helper. -/
noncomputable def moves3Part0205 : MoveTable := (.leaf (⟨7, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16,
    21, 12)), 0x78, 0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0206 : MoveTable := (.leaf (⟨0, 6, (10, 0, 0), ((3, -16,
    -24), (16, 21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x168819b12284061d2578dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0207 : MoveTable := (.node moves3Part0205 moves3Part0206)
/-- Generated certificate helper. -/
noncomputable def moves3Part0208 : MoveTable := (.leaf (⟨10, 4, (10, 0, 0), ((3, -24, 16), (24,
    11, 12), (16, -12, -21)), 0xc6, 0x10b0b,
    0x1ca23c7109510624c7101ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0209 : MoveTable := (.leaf (⟨9, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21), (-24,
    -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0210 : MoveTable := (.node moves3Part0208 moves3Part0209)
/-- Generated certificate helper. -/
noncomputable def moves3Part0211 : MoveTable := (.node moves3Part0207 moves3Part0210)
/-- Generated certificate helper. -/
noncomputable def moves3Part0212 : MoveTable := (.leaf (⟨9, 18, (8,
    0, 0), ((11, -24, -12), (24, 3, 16), (-12, -16, 21)), 0x72, 0xd423, 0xa425f118967099c4830ad,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0213 : MoveTable := (.leaf (⟨7, 12, (21, 0, 0), ((-11, 24, -12), (24,
    3, -16), (12, 16, 21)), 0x72, 0x21558,
    0x1837ba09100ad204c889d4b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0214 : MoveTable := (.node moves3Part0212 moves3Part0213)
/-- Generated certificate helper. -/
noncomputable def moves3Part0215 : MoveTable := (.leaf (⟨3, 13, (21, 0, 0), ((-11, 12, 24), (24,
    16,
    3), (-12, 21, -16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0216 : MoveTable := (.leaf (⟨9, 13, (21, 0,
    0), ((-11, 12, -24), (24, 16, -3), (-12, 21, 16)), 0xe4, 0x1560c, 0x6d0218f23831488e55aa06,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0217 : MoveTable := (.node moves3Part0215 moves3Part0216)
/-- Generated certificate helper. -/
noncomputable def moves3Part0218 : MoveTable := (.node moves3Part0214 moves3Part0217)
/-- Generated certificate helper. -/
noncomputable def moves3Part0219 : MoveTable := (.node moves3Part0211 moves3Part0218)
/-- Generated certificate helper. -/
noncomputable def moves3Part0220 : MoveTable := (.node moves3Part0204 moves3Part0219)
/-- Generated certificate helper. -/
noncomputable def moves3Part0221 : MoveTable := (.leaf (⟨9, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3),
    (12, 21, 16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0222 : MoveTable := (.leaf (⟨3, 13, (8, 0, 0), ((11,
    12, 24), (-24, 16, 3), (12, 21, -16)), 0x4e, 0x2a80b, 0x1a30c48e63c083952232a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0223 : MoveTable := (.node moves3Part0221 moves3Part0222)
/-- Generated certificate helper. -/
noncomputable def moves3Part0224 : MoveTable := (.leaf (⟨7, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d, 0x210ea,
    0x183694024c1cf418245a8f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0225 : MoveTable := (.leaf (⟨9, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (12, -16, 21)), 0x8d, 0xd702, 0xa3ac438bd28238c169590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0226 : MoveTable := (.node moves3Part0224 moves3Part0225)
/-- Generated certificate helper. -/
noncomputable def moves3Part0227 : MoveTable := (.node moves3Part0223 moves3Part0226)
/-- Generated certificate helper. -/
noncomputable def moves3Part0228 : MoveTable := (.leaf (⟨5, 24,
    (18, 0, 0), ((21, -16, -12), (12, 24, -11), (-16, -3, -24)), 0xd2, 0x2b460,
    0xa12298e03da9889633a0d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0229 : MoveTable := (.leaf (⟨10, 26, (11, 0, 0), ((-21, 16, -12),
    (-16, -3, 24),
    (12, 24, 11)), 0x4b, 0xc15a, 0x6579d8e5096804029219b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0230 : MoveTable := (.node moves3Part0228 moves3Part0229)
/-- Generated certificate helper. -/
noncomputable def moves3Part0231 : MoveTable := (.leaf (⟨8, 27, (18, 0,
    0), ((21, -12, -16), (16, 24, 3), (12, -11, 24)), 0x63, 0x1560c, 0x64784c9729ab8a00261607,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0232 : MoveTable := (.leaf (⟨4, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3), (-12, 11, 24)), 0x63, 0x2909c,
    0xe0121c56a58a7c4235c0c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0233 : MoveTable := (.node moves3Part0231 moves3Part0232)
/-- Generated certificate helper. -/
noncomputable def moves3Part0234 : MoveTable := (.node moves3Part0230 moves3Part0233)
/-- Generated certificate helper. -/
noncomputable def moves3Part0235 : MoveTable := (.node moves3Part0227 moves3Part0234)
/-- Generated certificate helper. -/
noncomputable def moves3Part0236 : MoveTable := (.leaf (⟨4, 20, (11, 0, 0), ((-21, -12,
    16), (16, -24, 3), (12, 11, 24)), 0xc9, 0x298d0, 0xe05312d2b9021862f21a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0237 : MoveTable := (.leaf (⟨8,
    27, (11, 0, 0), ((-21, -12, -16), (-16, 24, 3), (-12, -11, 24)), 0xc9, 0x15843,
    0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0238 : MoveTable := (.node moves3Part0236 moves3Part0237)
/-- Generated certificate helper. -/
noncomputable def moves3Part0239 : MoveTable := (.leaf (⟨10, 26, (18, 0, 0), ((21, 16, -12), (16,
    -3,
    24), (-12, 24, 11)), 0xe1, 0xc4e8, 0x6542c4a730ef486008b4c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0240 : MoveTable := (.leaf (⟨5, 24, (11, 0, 0),
    ((-21, -16, -12), (-12, 24, -11), (16, -3, -24)), 0x87, 0x2b10a, 0xa14b5e0731441ac5181907,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0241 : MoveTable := (.node moves3Part0239 moves3Part0240)
/-- Generated certificate helper. -/
noncomputable def moves3Part0242 : MoveTable := (.node moves3Part0238 moves3Part0241)
/-- Generated certificate helper. -/
noncomputable def moves3Part0243 : MoveTable := (.leaf (⟨0, 28, (0, 11, 0), ((-29, 0, 0), (0, -21,
    -20), (0, -20, 21)),
    0xd8, 0x2508b, 0x21120c26288074316f729a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0244 : MoveTable := (.leaf (⟨1, 28, (0, 16, 0), ((-29, 0, 0), (0,
    20, 21), (0, -21, 20)), 0x1b, 0x2c2c2, 0x230118e3010a17b1686a5ca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0245 : MoveTable := (.node moves3Part0243 moves3Part0244)
/-- Generated certificate helper. -/
noncomputable def moves3Part0246 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0248 : MoveTable := (.node moves3Part0246 moves3Part0247)
/-- Generated certificate helper. -/
noncomputable def moves3Part0249 : MoveTable := (.node moves3Part0245 moves3Part0248)
/-- Generated certificate helper. -/
noncomputable def moves3Part0250 : MoveTable := (.node moves3Part0242 moves3Part0249)
/-- Generated certificate helper. -/
noncomputable def moves3Part0251 : MoveTable := (.node moves3Part0235 moves3Part0250)
/-- Generated certificate helper. -/
noncomputable def moves3Part0252 : MoveTable := (.node moves3Part0220 moves3Part0251)
/-- Generated certificate helper. -/
noncomputable def moves3Part0253 : MoveTable := (.node moves3Part0189 moves3Part0252)
/-- Generated certificate helper. -/
noncomputable def moves3Part0254 : MoveTable := (.node moves3Part0126 moves3Part0253)
/-- Generated certificate helper. -/
noncomputable def moves3Part0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x1cb0b4107a62c38864520a6, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0256 : MoveTable := (.leaf (⟨1, 1, (2, 0,
    0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x1a8586237a550114c061dc4,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0257 : MoveTable := (.node moves3Part0255 moves3Part0256)
/-- Generated certificate helper. -/
noncomputable def moves3Part0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0260 : MoveTable := (.node moves3Part0258 moves3Part0259)
/-- Generated certificate helper. -/
noncomputable def moves3Part0261 : MoveTable := (.node moves3Part0257 moves3Part0260)
/-- Generated certificate helper. -/
noncomputable def moves3Part0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0264 : MoveTable := (.node moves3Part0262 moves3Part0263)
/-- Generated certificate helper. -/
noncomputable def moves3Part0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0267 : MoveTable := (.node moves3Part0265 moves3Part0266)
/-- Generated certificate helper. -/
noncomputable def moves3Part0268 : MoveTable := (.node moves3Part0264 moves3Part0267)
/-- Generated certificate helper. -/
noncomputable def moves3Part0269 : MoveTable := (.node moves3Part0261 moves3Part0268)
/-- Generated certificate helper. -/
noncomputable def moves3Part0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0272 : MoveTable := (.node moves3Part0270 moves3Part0271)
/-- Generated certificate helper. -/
noncomputable def moves3Part0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0275 : MoveTable := (.node moves3Part0273 moves3Part0274)
/-- Generated certificate helper. -/
noncomputable def moves3Part0276 : MoveTable := (.node moves3Part0272 moves3Part0275)
/-- Generated certificate helper. -/
noncomputable def moves3Part0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0279 : MoveTable := (.node moves3Part0277 moves3Part0278)
/-- Generated certificate helper. -/
noncomputable def moves3Part0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0282 : MoveTable := (.node moves3Part0280 moves3Part0281)
/-- Generated certificate helper. -/
noncomputable def moves3Part0283 : MoveTable := (.node moves3Part0279 moves3Part0282)
/-- Generated certificate helper. -/
noncomputable def moves3Part0284 : MoveTable := (.node moves3Part0276 moves3Part0283)
/-- Generated certificate helper. -/
noncomputable def moves3Part0285 : MoveTable := (.node moves3Part0269 moves3Part0284)
/-- Generated certificate helper. -/
noncomputable def moves3Part0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0288 : MoveTable := (.node moves3Part0286 moves3Part0287)
/-- Generated certificate helper. -/
noncomputable def moves3Part0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0290 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0291 : MoveTable := (.node moves3Part0289 moves3Part0290)
/-- Generated certificate helper. -/
noncomputable def moves3Part0292 : MoveTable := (.node moves3Part0288 moves3Part0291)
/-- Generated certificate helper. -/
noncomputable def moves3Part0293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0295 : MoveTable := (.node moves3Part0293 moves3Part0294)
/-- Generated certificate helper. -/
noncomputable def moves3Part0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0298 : MoveTable := (.node moves3Part0296 moves3Part0297)
/-- Generated certificate helper. -/
noncomputable def moves3Part0299 : MoveTable := (.node moves3Part0295 moves3Part0298)
/-- Generated certificate helper. -/
noncomputable def moves3Part0300 : MoveTable := (.node moves3Part0292 moves3Part0299)
/-- Generated certificate helper. -/
noncomputable def moves3Part0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0303 : MoveTable := (.node moves3Part0301 moves3Part0302)
/-- Generated certificate helper. -/
noncomputable def moves3Part0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0305 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0306 : MoveTable := (.node moves3Part0304 moves3Part0305)
/-- Generated certificate helper. -/
noncomputable def moves3Part0307 : MoveTable := (.node moves3Part0303 moves3Part0306)
/-- Generated certificate helper. -/
noncomputable def moves3Part0308 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0310 : MoveTable := (.node moves3Part0308 moves3Part0309)
/-- Generated certificate helper. -/
noncomputable def moves3Part0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0313 : MoveTable := (.node moves3Part0311 moves3Part0312)
/-- Generated certificate helper. -/
noncomputable def moves3Part0314 : MoveTable := (.node moves3Part0310 moves3Part0313)
/-- Generated certificate helper. -/
noncomputable def moves3Part0315 : MoveTable := (.node moves3Part0307 moves3Part0314)
/-- Generated certificate helper. -/
noncomputable def moves3Part0316 : MoveTable := (.node moves3Part0300 moves3Part0315)
/-- Generated certificate helper. -/
noncomputable def moves3Part0317 : MoveTable := (.node moves3Part0285 moves3Part0316)
/-- Generated certificate helper. -/
noncomputable def moves3Part0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0320 : MoveTable := (.node moves3Part0318 moves3Part0319)
/-- Generated certificate helper. -/
noncomputable def moves3Part0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0,
    0x8532182684e982a2b78c0e, 0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0322 : MoveTable := (.leaf (⟨3, 0, (3, 0,
    0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0323 : MoveTable := (.node moves3Part0321 moves3Part0322)
/-- Generated certificate helper. -/
noncomputable def moves3Part0324 : MoveTable := (.node moves3Part0320 moves3Part0323)
/-- Generated certificate helper. -/
noncomputable def moves3Part0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0,
    0), (0, -3, -4), (0, 4, -3)), 0x72, 0, 0x230118e3010a17b1686a5ca,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x21138045304647ad884b54e,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0327 : MoveTable := (.node moves3Part0325 moves3Part0326)
/-- Generated certificate helper. -/
noncomputable def moves3Part0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0330 : MoveTable := (.node moves3Part0328 moves3Part0329)
/-- Generated certificate helper. -/
noncomputable def moves3Part0331 : MoveTable := (.node moves3Part0327 moves3Part0330)
/-- Generated certificate helper. -/
noncomputable def moves3Part0332 : MoveTable := (.node moves3Part0324 moves3Part0331)
/-- Generated certificate helper. -/
noncomputable def moves3Part0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0335 : MoveTable := (.node moves3Part0333 moves3Part0334)
/-- Generated certificate helper. -/
noncomputable def moves3Part0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0338 : MoveTable := (.node moves3Part0336 moves3Part0337)
/-- Generated certificate helper. -/
noncomputable def moves3Part0339 : MoveTable := (.node moves3Part0335 moves3Part0338)
/-- Generated certificate helper. -/
noncomputable def moves3Part0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0342 : MoveTable := (.node moves3Part0340 moves3Part0341)
/-- Generated certificate helper. -/
noncomputable def moves3Part0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0345 : MoveTable := (.node moves3Part0343 moves3Part0344)
/-- Generated certificate helper. -/
noncomputable def moves3Part0346 : MoveTable := (.node moves3Part0342 moves3Part0345)
/-- Generated certificate helper. -/
noncomputable def moves3Part0347 : MoveTable := (.node moves3Part0339 moves3Part0346)
/-- Generated certificate helper. -/
noncomputable def moves3Part0348 : MoveTable := (.node moves3Part0332 moves3Part0347)
/-- Generated certificate helper. -/
noncomputable def moves3Part0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0351 : MoveTable := (.node moves3Part0349 moves3Part0350)
/-- Generated certificate helper. -/
noncomputable def moves3Part0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0354 : MoveTable := (.node moves3Part0352 moves3Part0353)
/-- Generated certificate helper. -/
noncomputable def moves3Part0355 : MoveTable := (.node moves3Part0351 moves3Part0354)
/-- Generated certificate helper. -/
noncomputable def moves3Part0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0358 : MoveTable := (.node moves3Part0356 moves3Part0357)
/-- Generated certificate helper. -/
noncomputable def moves3Part0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0361 : MoveTable := (.node moves3Part0359 moves3Part0360)
/-- Generated certificate helper. -/
noncomputable def moves3Part0362 : MoveTable := (.node moves3Part0358 moves3Part0361)
/-- Generated certificate helper. -/
noncomputable def moves3Part0363 : MoveTable := (.node moves3Part0355 moves3Part0362)
/-- Generated certificate helper. -/
noncomputable def moves3Part0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0366 : MoveTable := (.node moves3Part0364 moves3Part0365)
/-- Generated certificate helper. -/
noncomputable def moves3Part0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0369 : MoveTable := (.node moves3Part0367 moves3Part0368)
/-- Generated certificate helper. -/
noncomputable def moves3Part0370 : MoveTable := (.node moves3Part0366 moves3Part0369)
/-- Generated certificate helper. -/
noncomputable def moves3Part0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0373 : MoveTable := (.node moves3Part0371 moves3Part0372)
/-- Generated certificate helper. -/
noncomputable def moves3Part0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0376 : MoveTable := (.node moves3Part0374 moves3Part0375)
/-- Generated certificate helper. -/
noncomputable def moves3Part0377 : MoveTable := (.node moves3Part0373 moves3Part0376)
/-- Generated certificate helper. -/
noncomputable def moves3Part0378 : MoveTable := (.node moves3Part0370 moves3Part0377)
/-- Generated certificate helper. -/
noncomputable def moves3Part0379 : MoveTable := (.node moves3Part0363 moves3Part0378)
/-- Generated certificate helper. -/
noncomputable def moves3Part0380 : MoveTable := (.node moves3Part0348 moves3Part0379)
/-- Generated certificate helper. -/
noncomputable def moves3Part0381 : MoveTable := (.node moves3Part0317 moves3Part0380)
/-- Generated certificate helper. -/
noncomputable def moves3Part0382 : MoveTable := (.leaf (⟨4, 3, (9,
    0, 0), ((-15, -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0383 : MoveTable := (.leaf (⟨4, 3, (9, 0, 0), ((-15, 0, -8), (8, 0,
    -15), (0, 17, 0)), 0x63, 0xa8c5, 0, 0x1ee4862c83502ed745d939455e6691d76c0c19⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0384 : MoveTable := (.node moves3Part0382 moves3Part0383)
/-- Generated certificate helper. -/
noncomputable def moves3Part0385 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x1ee121b064429a709b2eabdb2cf234eeac8078⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0386 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((15, -8, 0), (-8, -15,
    0), (0, 0, 17)), 0xe1, 0x11163, 0, 0x1cf6b0414261121695e777a39ad75aa5306703⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0387 : MoveTable := (.node moves3Part0385 moves3Part0386)
/-- Generated certificate helper. -/
noncomputable def moves3Part0388 : MoveTable := (.node moves3Part0384 moves3Part0387)
/-- Generated certificate helper. -/
noncomputable def moves3Part0389 : MoveTable := (.leaf (⟨11, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x20dcf2888ca2d3ae4648cf52cf84b6b0b53bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0390 : MoveTable := (.leaf (⟨1, 5, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (-12, 9, 8)), 0x1b, 0x19aa0, 0, 0x2969381c0247ecb69b5c752f2662234bf2bd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0391 : MoveTable := (.node moves3Part0389 moves3Part0390)
/-- Generated certificate helper. -/
noncomputable def moves3Part0392 : MoveTable := (.leaf (⟨1, 6, (1, 0, 0), ((1, -12, 12), (-12, 8,
    9), (12, 9, 8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0393 : MoveTable := (.leaf (⟨11, 4, (16, 0, 0), ((-1, 12, 12), (-12,
    8,
    -9), (-12, -9, 8)), 0xe4, 0x1306c, 0, 0x20114714667b79a4c25dda855a9c1d6ae7696⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0394 : MoveTable := (.node moves3Part0392 moves3Part0393)
/-- Generated certificate helper. -/
noncomputable def moves3Part0395 : MoveTable := (.node moves3Part0391 moves3Part0394)
/-- Generated certificate helper. -/
noncomputable def moves3Part0396 : MoveTable := (.node moves3Part0388 moves3Part0395)
/-- Generated certificate helper. -/
noncomputable def moves3Part0397 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (12, 1, 12)), 0x36,
    0x19aa0, 0, 0x2632bb24dd614c5dea471874b752b0a26007ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0398 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, -12,
    8), (12, 1, -12), (8, 12, 9)), 0xc6, 0x2959, 0, 0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0399 : MoveTable := (.node moves3Part0397 moves3Part0398)
/-- Generated certificate helper. -/
noncomputable def moves3Part0400 : MoveTable := (.leaf (⟨10, 13, (2, 0, 0), ((9, -8, -12), (8, -9,
    12), (12, 12, 1)), 0x1e, 0xb544, 0,
    0x73cecb0750957a30cb9d5cd593169a420817d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0401 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0, 0x222ceda8b33062c9d556ba7a5e6b2406f0243c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0402 : MoveTable := (.node moves3Part0400 moves3Part0401)
/-- Generated certificate helper. -/
noncomputable def moves3Part0403 : MoveTable := (.node moves3Part0399 moves3Part0402)
/-- Generated certificate helper. -/
noncomputable def moves3Part0404 : MoveTable := (.leaf (⟨2, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2, 0x10b0b, 0,
    0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0405 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -8, -12), (-8,
    -9, 12), (-12, 12, 1)), 0xb4, 0xb82a, 0, 0x73a928e81779e28f76610f148cd8a6daeac01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0406 : MoveTable := (.node moves3Part0404 moves3Part0405)
/-- Generated certificate helper. -/
noncomputable def moves3Part0407 : MoveTable := (.leaf (⟨2, 15, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (-8, 12, 9)), 0x93, 0x22ec, 0,
    0x516db38d990c728bd91eba99283bbd7048381⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0408 : MoveTable := (.leaf (⟨10, 13, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (-12, 1, 12)), 0x9c, 0x19115, 0, 0x263a42bb265c53b38853ef834456969a95f420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0409 : MoveTable := (.node moves3Part0407 moves3Part0408)
/-- Generated certificate helper. -/
noncomputable def moves3Part0410 : MoveTable := (.node moves3Part0406 moves3Part0409)
/-- Generated certificate helper. -/
noncomputable def moves3Part0411 : MoveTable := (.node moves3Part0403 moves3Part0410)
/-- Generated certificate helper. -/
noncomputable def moves3Part0412 : MoveTable := (.node moves3Part0396 moves3Part0411)
/-- Generated certificate helper. -/
noncomputable def moves3Part0413 : MoveTable := (.leaf (⟨0, 17, (0, 2, 0), ((-17, 0, 0), (0, -8,
    15), (0, -15,
    -8)), 0xe4, 0x2c053, 0, 0x3bc7d31365f70566a64eac59002e8886d220eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0414 : MoveTable := (.leaf (⟨0, 17, (0, 8, 0),
    ((-17, 0, 0), (0, 15, -8), (0, -8, -15)), 0xd8, 0x2521a, 0,
    0x39dc31fba4277aa556c94da0c643035c241167⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0415 : MoveTable := (.node moves3Part0413 moves3Part0414)
/-- Generated certificate helper. -/
noncomputable def moves3Part0416 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0417 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0418 : MoveTable := (.node moves3Part0416 moves3Part0417)
/-- Generated certificate helper. -/
noncomputable def moves3Part0419 : MoveTable := (.node moves3Part0415 moves3Part0418)
/-- Generated certificate helper. -/
noncomputable def moves3Part0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0422 : MoveTable := (.node moves3Part0420 moves3Part0421)
/-- Generated certificate helper. -/
noncomputable def moves3Part0423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0424 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0425 : MoveTable := (.node moves3Part0423 moves3Part0424)
/-- Generated certificate helper. -/
noncomputable def moves3Part0426 : MoveTable := (.node moves3Part0422 moves3Part0425)
/-- Generated certificate helper. -/
noncomputable def moves3Part0427 : MoveTable := (.node moves3Part0419 moves3Part0426)
/-- Generated certificate helper. -/
noncomputable def moves3Part0428 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0430 : MoveTable := (.node moves3Part0428 moves3Part0429)
/-- Generated certificate helper. -/
noncomputable def moves3Part0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0433 : MoveTable := (.node moves3Part0431 moves3Part0432)
/-- Generated certificate helper. -/
noncomputable def moves3Part0434 : MoveTable := (.node moves3Part0430 moves3Part0433)
/-- Generated certificate helper. -/
noncomputable def moves3Part0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0437 : MoveTable := (.node moves3Part0435 moves3Part0436)
/-- Generated certificate helper. -/
noncomputable def moves3Part0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0439 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0440 : MoveTable := (.node moves3Part0438 moves3Part0439)
/-- Generated certificate helper. -/
noncomputable def moves3Part0441 : MoveTable := (.node moves3Part0437 moves3Part0440)
/-- Generated certificate helper. -/
noncomputable def moves3Part0442 : MoveTable := (.node moves3Part0434 moves3Part0441)
/-- Generated certificate helper. -/
noncomputable def moves3Part0443 : MoveTable := (.node moves3Part0427 moves3Part0442)
/-- Generated certificate helper. -/
noncomputable def moves3Part0444 : MoveTable := (.node moves3Part0412 moves3Part0443)
/-- Generated certificate helper. -/
noncomputable def moves3Part0445 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0446 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 0, 20), (-20, 0,
    21), (0, 29,
    0)), 0x36, 0x2c2c2, 0x1cf49970545070b04d20c05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0447 : MoveTable := (.node moves3Part0445 moves3Part0446)
/-- Generated certificate helper. -/
noncomputable def moves3Part0448 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21,
    0, 20), (20, 0, 21), (0, 29, 0)), 0x9c, 0x2c419, 0x1cf3a22a82cc96898128064, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0449 : MoveTable := (.leaf (⟨4,
    3, (11, 0, 0), ((-21, 20, 0), (20, 21, 0), (0, 0, 29)), 0xb4, 0x2508b,
    0x1ee8c0e64254b6b04101483, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0450 : MoveTable := (.node moves3Part0448 moves3Part0449)
/-- Generated certificate helper. -/
noncomputable def moves3Part0451 : MoveTable := (.node moves3Part0447 moves3Part0450)
/-- Generated certificate helper. -/
noncomputable def moves3Part0452 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 24, 16),
    (-24, 11, -12), (-16, -12, 21)), 0x93, 0x19115, 0x1a97c046044e82916e60d41, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0453 : MoveTable := (.leaf (⟨6, 8,
    (10, 0, 0), ((3, 24, -16), (-16, -12, -21), (24, -11, -12)), 0xc9, 0x14e5,
    0x1ae830838896629d4f42420, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0454 : MoveTable := (.node moves3Part0452 moves3Part0453)
/-- Generated certificate helper. -/
noncomputable def moves3Part0455 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 16, 24), (-24,
    -12,
    11), (-16, 21, -12)), 0x87, 0xb82a, 0x12d101e7820d12ac8e1b02a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0456 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0),
    ((-3, -16, 24), (16, -21, -12), (-24, -12, -11)), 0x4b, 0x8953, 0x1cd10ccc5c22479d4508109,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0457 : MoveTable := (.node moves3Part0455 moves3Part0456)
/-- Generated certificate helper. -/
noncomputable def moves3Part0458 : MoveTable := (.node moves3Part0454 moves3Part0457)
/-- Generated certificate helper. -/
noncomputable def moves3Part0459 : MoveTable := (.node moves3Part0451 moves3Part0458)
/-- Generated certificate helper. -/
noncomputable def moves3Part0460 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, -16, 24), (-16,
    -21, -12), (24,
    -12, -11)), 0xe1, 0x86ac, 0x1cd2460b618622a8ef4a001, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0461 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3,
    16, 24), (24, -12, 11), (16, 21, -12)), 0xd2, 0xb544, 0x12d899103bc027116550583, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0462 : MoveTable := (.node moves3Part0460 moves3Part0461)
/-- Generated certificate helper. -/
noncomputable def moves3Part0463 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (-24, -11, -12)), 0x63, 0x1b1a,
    0x1ae32c51191907a8e500528, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0464 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 24, 16), (24,
    11, -12), (16,
    -12, 21)), 0xc6, 0x19aa0, 0x1a941e2030a0f72c850a86c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0465 : MoveTable := (.node moves3Part0463 moves3Part0464)
/-- Generated certificate helper. -/
noncomputable def moves3Part0466 : MoveTable := (.node moves3Part0462 moves3Part0465)
/-- Generated certificate helper. -/
noncomputable def moves3Part0467 : MoveTable := (.leaf (⟨7, 19, (8,
    0, 0), ((11, -24, -12), (24, 3, 16), (12, 16, -21)), 0x27, 0x1422b, 0xb4a1d01854611de58b48c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0468 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, -24, 12), (24, 3,
    -16), (-12, -16, -21)), 0xd8, 0x29503,
    0x1404a22f10ceb3048e8158d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0469 : MoveTable := (.node moves3Part0467 moves3Part0468)
/-- Generated certificate helper. -/
noncomputable def moves3Part0470 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((11, -12, -24), (24,
    16,
    3), (12, -21, 16)), 0x1b, 0x2205d, 0x16070d2a41a0113ce56c584, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0471 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0),
    ((-11, 12, -24), (-24, -16, 3), (12, -21, -16)), 0x1b, 0xd0d4, 0xa1bd683a4517048663605,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0472 : MoveTable := (.node moves3Part0470 moves3Part0471)
/-- Generated certificate helper. -/
noncomputable def moves3Part0473 : MoveTable := (.node moves3Part0469 moves3Part0472)
/-- Generated certificate helper. -/
noncomputable def moves3Part0474 : MoveTable := (.node moves3Part0466 moves3Part0473)
/-- Generated certificate helper. -/
noncomputable def moves3Part0475 : MoveTable := (.node moves3Part0459 moves3Part0474)
/-- Generated certificate helper. -/
noncomputable def moves3Part0476 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, 12, -24), (24,
    -16, 3),
    (-12, -21, -16)), 0xe4, 0xd898, 0xa8892742de33102e2c1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0477 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0),
    ((-11, -12, -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x1600c0c85246e29de22322d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0478 : MoveTable := (.node moves3Part0476 moves3Part0477)
/-- Generated certificate helper. -/
noncomputable def moves3Part0479 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (12, -16, -21)),
    0x27, 0x29622, 0x14059c627c509710266b0b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0480 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (-12, 16, -21)), 0xd8, 0x14741, 0xb32823839092bce2611b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0481 : MoveTable := (.node moves3Part0479 moves3Part0480)
/-- Generated certificate helper. -/
noncomputable def moves3Part0482 : MoveTable := (.node moves3Part0478 moves3Part0481)
/-- Generated certificate helper. -/
noncomputable def moves3Part0483 : MoveTable := (.leaf (⟨10, 25, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (-16, -3, -24)), 0x87, 0x232a8,
    0x822adaf0398880543324f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0484 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, -16, 12), (-16,
    -3, 24),
    (-12, -24, -11)), 0xe1, 0xd702, 0x749548609ae1c42f31170, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0485 : MoveTable := (.node moves3Part0483 moves3Part0484)
/-- Generated certificate helper. -/
noncomputable def moves3Part0486 : MoveTable := (.leaf (⟨10, 25, (11, 0,
    0), ((-21, 12, 16), (-12, 11, -24), (-16, -24, -3)), 0x93, 0x1c445, 0x44680ac5a1ee8282349a27,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0487 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, 12, -16), (16,
    24, -3), (12, -11, -24)), 0x63,
    0x2909c, 0xe0121c56a58a7c4235c0c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0488 : MoveTable := (.node moves3Part0486 moves3Part0487)
/-- Generated certificate helper. -/
noncomputable def moves3Part0489 : MoveTable := (.node moves3Part0485 moves3Part0488)
/-- Generated certificate helper. -/
noncomputable def moves3Part0490 : MoveTable := (.node moves3Part0482 moves3Part0489)
/-- Generated certificate helper. -/
noncomputable def moves3Part0491 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0),
    ((21, 12, -16), (-16, 24, -3), (-12, -11, -24)), 0xc9, 0x298d0, 0xe05312d2b9021862f21a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0492 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 12, 16), (12,
    11, -24), (16, -24, -3)), 0xc6, 0x1ca0a,
    0x4473d0b6140d185503c4c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0493 : MoveTable := (.node moves3Part0491 moves3Part0492)
/-- Generated certificate helper. -/
noncomputable def moves3Part0494 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, -16, 12), (16,
    -3,
    24), (12, -24, -11)), 0x4b, 0xd423, 0x77344c428a97862382c86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0495 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0),
    ((21, 16, 12), (12, -24, 11), (16, -3, -24)), 0xd2, 0x23151, 0x82431c07b5651a83089d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0496 : MoveTable := (.node moves3Part0494 moves3Part0495)
/-- Generated certificate helper. -/
noncomputable def moves3Part0497 : MoveTable := (.node moves3Part0493 moves3Part0496)
/-- Generated certificate helper. -/
noncomputable def moves3Part0498 : MoveTable := (.leaf (⟨0, 29, (0, 16, 0), ((-29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0x1b,
    0x2c419, 0x23038466280446b92a63d0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0499 : MoveTable := (.leaf (⟨0, 29, (0, 11, 0), ((-29, 0, 0), (0, -21,
    20), (0, 20, 21)), 0x27, 0x2508b, 0x211194e2090c06a5ca7b168, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0500 : MoveTable := (.node moves3Part0498 moves3Part0499)
/-- Generated certificate helper. -/
noncomputable def moves3Part0501 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0503 : MoveTable := (.node moves3Part0501 moves3Part0502)
/-- Generated certificate helper. -/
noncomputable def moves3Part0504 : MoveTable := (.node moves3Part0500 moves3Part0503)
/-- Generated certificate helper. -/
noncomputable def moves3Part0505 : MoveTable := (.node moves3Part0497 moves3Part0504)
/-- Generated certificate helper. -/
noncomputable def moves3Part0506 : MoveTable := (.node moves3Part0490 moves3Part0505)
/-- Generated certificate helper. -/
noncomputable def moves3Part0507 : MoveTable := (.node moves3Part0475 moves3Part0506)
/-- Generated certificate helper. -/
noncomputable def moves3Part0508 : MoveTable := (.node moves3Part0444 moves3Part0507)
/-- Generated certificate helper. -/
noncomputable def moves3Part0509 : MoveTable := (.node moves3Part0381 moves3Part0508)
/-- Generated certificate helper. -/
noncomputable def moves3Part0510 : MoveTable := (.node moves3Part0254 moves3Part0509)
/-- Generated certificate helper. -/
noncomputable def moves3Part0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0512 : MoveTable := (.leaf (⟨10, 3, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x16e686004bd9111c8351506,
    0x2fa7c38d4c97db06a08d278128c7c8f6471588⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0513 : MoveTable := (.node moves3Part0511 moves3Part0512)
/-- Generated certificate helper. -/
noncomputable def moves3Part0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2),
    (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af,
    0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0515 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0516 : MoveTable := (.node moves3Part0514 moves3Part0515)
/-- Generated certificate helper. -/
noncomputable def moves3Part0517 : MoveTable := (.node moves3Part0513 moves3Part0516)
/-- Generated certificate helper. -/
noncomputable def moves3Part0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0520 : MoveTable := (.node moves3Part0518 moves3Part0519)
/-- Generated certificate helper. -/
noncomputable def moves3Part0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0523 : MoveTable := (.node moves3Part0521 moves3Part0522)
/-- Generated certificate helper. -/
noncomputable def moves3Part0524 : MoveTable := (.node moves3Part0520 moves3Part0523)
/-- Generated certificate helper. -/
noncomputable def moves3Part0525 : MoveTable := (.node moves3Part0517 moves3Part0524)
/-- Generated certificate helper. -/
noncomputable def moves3Part0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0528 : MoveTable := (.node moves3Part0526 moves3Part0527)
/-- Generated certificate helper. -/
noncomputable def moves3Part0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0531 : MoveTable := (.node moves3Part0529 moves3Part0530)
/-- Generated certificate helper. -/
noncomputable def moves3Part0532 : MoveTable := (.node moves3Part0528 moves3Part0531)
/-- Generated certificate helper. -/
noncomputable def moves3Part0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0535 : MoveTable := (.node moves3Part0533 moves3Part0534)
/-- Generated certificate helper. -/
noncomputable def moves3Part0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0538 : MoveTable := (.node moves3Part0536 moves3Part0537)
/-- Generated certificate helper. -/
noncomputable def moves3Part0539 : MoveTable := (.node moves3Part0535 moves3Part0538)
/-- Generated certificate helper. -/
noncomputable def moves3Part0540 : MoveTable := (.node moves3Part0532 moves3Part0539)
/-- Generated certificate helper. -/
noncomputable def moves3Part0541 : MoveTable := (.node moves3Part0525 moves3Part0540)
/-- Generated certificate helper. -/
noncomputable def moves3Part0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0544 : MoveTable := (.node moves3Part0542 moves3Part0543)
/-- Generated certificate helper. -/
noncomputable def moves3Part0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0546 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0547 : MoveTable := (.node moves3Part0545 moves3Part0546)
/-- Generated certificate helper. -/
noncomputable def moves3Part0548 : MoveTable := (.node moves3Part0544 moves3Part0547)
/-- Generated certificate helper. -/
noncomputable def moves3Part0549 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0551 : MoveTable := (.node moves3Part0549 moves3Part0550)
/-- Generated certificate helper. -/
noncomputable def moves3Part0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0554 : MoveTable := (.node moves3Part0552 moves3Part0553)
/-- Generated certificate helper. -/
noncomputable def moves3Part0555 : MoveTable := (.node moves3Part0551 moves3Part0554)
/-- Generated certificate helper. -/
noncomputable def moves3Part0556 : MoveTable := (.node moves3Part0548 moves3Part0555)
/-- Generated certificate helper. -/
noncomputable def moves3Part0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0559 : MoveTable := (.node moves3Part0557 moves3Part0558)
/-- Generated certificate helper. -/
noncomputable def moves3Part0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0561 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0562 : MoveTable := (.node moves3Part0560 moves3Part0561)
/-- Generated certificate helper. -/
noncomputable def moves3Part0563 : MoveTable := (.node moves3Part0559 moves3Part0562)
/-- Generated certificate helper. -/
noncomputable def moves3Part0564 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0566 : MoveTable := (.node moves3Part0564 moves3Part0565)
/-- Generated certificate helper. -/
noncomputable def moves3Part0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0569 : MoveTable := (.node moves3Part0567 moves3Part0568)
/-- Generated certificate helper. -/
noncomputable def moves3Part0570 : MoveTable := (.node moves3Part0566 moves3Part0569)
/-- Generated certificate helper. -/
noncomputable def moves3Part0571 : MoveTable := (.node moves3Part0563 moves3Part0570)
/-- Generated certificate helper. -/
noncomputable def moves3Part0572 : MoveTable := (.node moves3Part0556 moves3Part0571)
/-- Generated certificate helper. -/
noncomputable def moves3Part0573 : MoveTable := (.node moves3Part0541 moves3Part0572)
/-- Generated certificate helper. -/
noncomputable def moves3Part0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0, 3)), 0x39, 0, 0xe559068039a64c1f16082a, 0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0576 : MoveTable := (.node moves3Part0574 moves3Part0575)
/-- Generated certificate helper. -/
noncomputable def moves3Part0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0,
    0xc43b1e048caa83a285882d, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0578 : MoveTable := (.leaf (⟨11, 1, (2, 0,
    0), ((3, -4, 0), (0, 0, 5), (4, 3, 0)), 0x2d, 0, 0x867a4e562803845c812da1,
    0xe9dd4c8c5af9181658be6da69449339d141c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0579 : MoveTable := (.node moves3Part0577 moves3Part0578)
/-- Generated certificate helper. -/
noncomputable def moves3Part0580 : MoveTable := (.node moves3Part0576 moves3Part0579)
/-- Generated certificate helper. -/
noncomputable def moves3Part0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b, 0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0583 : MoveTable := (.node moves3Part0581 moves3Part0582)
/-- Generated certificate helper. -/
noncomputable def moves3Part0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0585 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0586 : MoveTable := (.node moves3Part0584 moves3Part0585)
/-- Generated certificate helper. -/
noncomputable def moves3Part0587 : MoveTable := (.node moves3Part0583 moves3Part0586)
/-- Generated certificate helper. -/
noncomputable def moves3Part0588 : MoveTable := (.node moves3Part0580 moves3Part0587)
/-- Generated certificate helper. -/
noncomputable def moves3Part0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0591 : MoveTable := (.node moves3Part0589 moves3Part0590)
/-- Generated certificate helper. -/
noncomputable def moves3Part0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0594 : MoveTable := (.node moves3Part0592 moves3Part0593)
/-- Generated certificate helper. -/
noncomputable def moves3Part0595 : MoveTable := (.node moves3Part0591 moves3Part0594)
/-- Generated certificate helper. -/
noncomputable def moves3Part0596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0598 : MoveTable := (.node moves3Part0596 moves3Part0597)
/-- Generated certificate helper. -/
noncomputable def moves3Part0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0600 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0601 : MoveTable := (.node moves3Part0599 moves3Part0600)
/-- Generated certificate helper. -/
noncomputable def moves3Part0602 : MoveTable := (.node moves3Part0598 moves3Part0601)
/-- Generated certificate helper. -/
noncomputable def moves3Part0603 : MoveTable := (.node moves3Part0595 moves3Part0602)
/-- Generated certificate helper. -/
noncomputable def moves3Part0604 : MoveTable := (.node moves3Part0588 moves3Part0603)
/-- Generated certificate helper. -/
noncomputable def moves3Part0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0606 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0607 : MoveTable := (.node moves3Part0605 moves3Part0606)
/-- Generated certificate helper. -/
noncomputable def moves3Part0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0610 : MoveTable := (.node moves3Part0608 moves3Part0609)
/-- Generated certificate helper. -/
noncomputable def moves3Part0611 : MoveTable := (.node moves3Part0607 moves3Part0610)
/-- Generated certificate helper. -/
noncomputable def moves3Part0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0614 : MoveTable := (.node moves3Part0612 moves3Part0613)
/-- Generated certificate helper. -/
noncomputable def moves3Part0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0617 : MoveTable := (.node moves3Part0615 moves3Part0616)
/-- Generated certificate helper. -/
noncomputable def moves3Part0618 : MoveTable := (.node moves3Part0614 moves3Part0617)
/-- Generated certificate helper. -/
noncomputable def moves3Part0619 : MoveTable := (.node moves3Part0611 moves3Part0618)
/-- Generated certificate helper. -/
noncomputable def moves3Part0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0621 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0622 : MoveTable := (.node moves3Part0620 moves3Part0621)
/-- Generated certificate helper. -/
noncomputable def moves3Part0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0625 : MoveTable := (.node moves3Part0623 moves3Part0624)
/-- Generated certificate helper. -/
noncomputable def moves3Part0626 : MoveTable := (.node moves3Part0622 moves3Part0625)
/-- Generated certificate helper. -/
noncomputable def moves3Part0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0629 : MoveTable := (.node moves3Part0627 moves3Part0628)
/-- Generated certificate helper. -/
noncomputable def moves3Part0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0632 : MoveTable := (.node moves3Part0630 moves3Part0631)
/-- Generated certificate helper. -/
noncomputable def moves3Part0633 : MoveTable := (.node moves3Part0629 moves3Part0632)
/-- Generated certificate helper. -/
noncomputable def moves3Part0634 : MoveTable := (.node moves3Part0626 moves3Part0633)
/-- Generated certificate helper. -/
noncomputable def moves3Part0635 : MoveTable := (.node moves3Part0619 moves3Part0634)
/-- Generated certificate helper. -/
noncomputable def moves3Part0636 : MoveTable := (.node moves3Part0604 moves3Part0635)
/-- Generated certificate helper. -/
noncomputable def moves3Part0637 : MoveTable := (.node moves3Part0573 moves3Part0636)
/-- Generated certificate helper. -/
noncomputable def moves3Part0638 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15, -8, 0), (0, 0,
    17), (8, -15, 0)), 0x87,
    0x18561, 0, 0x1929b56500dd0be79dc59068bce9d508a15761⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0639 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((15, 0, 8),
    (0, -17, 0), (8, 0, -15)), 0xc6, 0x3855, 0, 0x26d5024f64483ee6c9c1f9736e0572d15a045a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0640 : MoveTable := (.node moves3Part0638 moves3Part0639)
/-- Generated certificate helper. -/
noncomputable def moves3Part0641 : MoveTable := (.leaf (⟨8, 2, (8, 0, 0), ((15, 0, -8), (0, -17,
    0), (-8, 0, -15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0642 : MoveTable := (.leaf (⟨7, 2, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (8, 15, 0)), 0x78, 0x3362, 0, 0x24c740035966d41b16e76f922b543a62f0d762⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0643 : MoveTable := (.node moves3Part0641 moves3Part0642)
/-- Generated certificate helper. -/
noncomputable def moves3Part0644 : MoveTable := (.node moves3Part0640 moves3Part0643)
/-- Generated certificate helper. -/
noncomputable def moves3Part0645 : MoveTable := (.leaf (⟨7, 6, (16, 0, 0), ((-1, -12, -12), (12,
    8, -9), (-12, 9, -8)), 0xb1, 0x10b0b, 0,
    0x23ab6e678162a432a93111215363cf6ec6b9d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0646 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x616d4d703c4b8515964a28292c999ddbc735d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0647 : MoveTable := (.node moves3Part0645 moves3Part0646)
/-- Generated certificate helper. -/
noncomputable def moves3Part0648 : MoveTable := (.leaf (⟨7, 6, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0649 : MoveTable := (.leaf (⟨9, 6, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (-12, -9, 8)), 0x4e, 0x10665, 0, 0x2312c0f35db58a1925661476e67b24a4ef358⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0650 : MoveTable := (.node moves3Part0648 moves3Part0649)
/-- Generated certificate helper. -/
noncomputable def moves3Part0651 : MoveTable := (.node moves3Part0647 moves3Part0650)
/-- Generated certificate helper. -/
noncomputable def moves3Part0652 : MoveTable := (.node moves3Part0644 moves3Part0651)
/-- Generated certificate helper. -/
noncomputable def moves3Part0653 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, -12, -8), (-12, -1,
    -12), (-8, -12, 9)), 0xc6,
    0xb82a, 0, 0x1c13ce89b5e59d55a85762523f10d818b10f86⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0654 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, 12,
    -8), (8, 12, 9), (-12, -1, 12)), 0x63, 0x8953, 0, 0xd82d57dd74ecd891e993299d941610f1f025⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0655 : MoveTable := (.node moves3Part0653 moves3Part0654)
/-- Generated certificate helper. -/
noncomputable def moves3Part0656 : MoveTable := (.leaf (⟨2, 12, (2, 0, 0), ((9, -8, -12), (8, -9,
    12), (-12, -12, -1)), 0x4b, 0x13305,
    0, 0x72c68917d4b47272db197dddd1061e611015c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0657 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x180a59eadc74b3c27746385cd5c64c82d1107d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0658 : MoveTable := (.node moves3Part0656 moves3Part0657)
/-- Generated certificate helper. -/
noncomputable def moves3Part0659 : MoveTable := (.node moves3Part0655 moves3Part0658)
/-- Generated certificate helper. -/
noncomputable def moves3Part0660 : MoveTable := (.leaf (⟨2, 10, (2, 0, 0), ((9, 8, -12), (-8, -9,
    -12), (-12, 12, -1)), 0x1e, 0x2959,
    0, 0x1805ea3b53ed42f308bce076864933ab9e8c82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0661 : MoveTable := (.leaf (⟨4, 10, (2, 0, 0), ((9, 8, 12), (-8,
    -9, 12), (-12, 12, 1)), 0x4b, 0x108e9, 0, 0xcd2f717aa96e15189dcf00b53271b35e9062⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0662 : MoveTable := (.node moves3Part0660 moves3Part0661)
/-- Generated certificate helper. -/
noncomputable def moves3Part0663 : MoveTable := (.leaf (⟨7, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x2e966d7a24f38955d6a35562f60c408f30f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0664 : MoveTable := (.leaf (⟨1, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12, 9), (-12, 1, 12)), 0x36, 0x1754, 0, 0x1a0d3b7555e0b4cba62473643c58652672f023⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0665 : MoveTable := (.node moves3Part0663 moves3Part0664)
/-- Generated certificate helper. -/
noncomputable def moves3Part0666 : MoveTable := (.node moves3Part0662 moves3Part0665)
/-- Generated certificate helper. -/
noncomputable def moves3Part0667 : MoveTable := (.node moves3Part0659 moves3Part0666)
/-- Generated certificate helper. -/
noncomputable def moves3Part0668 : MoveTable := (.node moves3Part0652 moves3Part0667)
/-- Generated certificate helper. -/
noncomputable def moves3Part0669 : MoveTable := (.leaf (⟨3, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)),
    0x4e, 0x25650, 0, 0x39d8eacd966ae25f683d30b60c307881351925⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0670 : MoveTable := (.leaf (⟨3, 16, (0, 15, 0),
    ((17, 0, 0), (0, 8, 15), (0, -15, 8)), 0xe4, 0x2c053, 0,
    0x3bcaba59b363ac2cf4da09704de20c1832992a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0671 : MoveTable := (.node moves3Part0669 moves3Part0670)
/-- Generated certificate helper. -/
noncomputable def moves3Part0672 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0673 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0674 : MoveTable := (.node moves3Part0672 moves3Part0673)
/-- Generated certificate helper. -/
noncomputable def moves3Part0675 : MoveTable := (.node moves3Part0671 moves3Part0674)
/-- Generated certificate helper. -/
noncomputable def moves3Part0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0678 : MoveTable := (.node moves3Part0676 moves3Part0677)
/-- Generated certificate helper. -/
noncomputable def moves3Part0679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0680 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0681 : MoveTable := (.node moves3Part0679 moves3Part0680)
/-- Generated certificate helper. -/
noncomputable def moves3Part0682 : MoveTable := (.node moves3Part0678 moves3Part0681)
/-- Generated certificate helper. -/
noncomputable def moves3Part0683 : MoveTable := (.node moves3Part0675 moves3Part0682)
/-- Generated certificate helper. -/
noncomputable def moves3Part0684 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0686 : MoveTable := (.node moves3Part0684 moves3Part0685)
/-- Generated certificate helper. -/
noncomputable def moves3Part0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0689 : MoveTable := (.node moves3Part0687 moves3Part0688)
/-- Generated certificate helper. -/
noncomputable def moves3Part0690 : MoveTable := (.node moves3Part0686 moves3Part0689)
/-- Generated certificate helper. -/
noncomputable def moves3Part0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0693 : MoveTable := (.node moves3Part0691 moves3Part0692)
/-- Generated certificate helper. -/
noncomputable def moves3Part0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0695 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0696 : MoveTable := (.node moves3Part0694 moves3Part0695)
/-- Generated certificate helper. -/
noncomputable def moves3Part0697 : MoveTable := (.node moves3Part0693 moves3Part0696)
/-- Generated certificate helper. -/
noncomputable def moves3Part0698 : MoveTable := (.node moves3Part0690 moves3Part0697)
/-- Generated certificate helper. -/
noncomputable def moves3Part0699 : MoveTable := (.node moves3Part0683 moves3Part0698)
/-- Generated certificate helper. -/
noncomputable def moves3Part0700 : MoveTable := (.node moves3Part0668 moves3Part0699)
/-- Generated certificate helper. -/
noncomputable def moves3Part0701 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, 20, 0), (0, 0,
    29), (-20, 21, 0)), 0x2d, 0x2c419,
    0x1ab7218a29e3000d2f110c1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0702 : MoveTable := (.leaf (⟨2, 1, (11, 0, 0), ((-21, 0, -20), (0,
    -29, 0), (-20,
    0, 21)), 0x6c, 0x2c053, 0x14c691f04c5660206e28447, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0703 : MoveTable := (.node moves3Part0701 moves3Part0702)
/-- Generated certificate helper. -/
noncomputable def moves3Part0704 : MoveTable := (.leaf (⟨8, 2, (11, 0, 0),
    ((-21, 0, 20), (0, -29, 0), (20, 0, 21)), 0xc6, 0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0705 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (-20, -21, 0)), 0xd2, 0x2521a,
    0x16d8c0a7629c84bc03090c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0706 : MoveTable := (.node moves3Part0704 moves3Part0705)
/-- Generated certificate helper. -/
noncomputable def moves3Part0707 : MoveTable := (.node moves3Part0703 moves3Part0706)
/-- Generated certificate helper. -/
noncomputable def moves3Part0708 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c, 0x1ec6c4650c0ea311cb48900, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0709 : MoveTable := (.leaf (⟨7, 4, (10,
    0, 0), ((3, 24, -16), (24, -11, -12), (16, 12, 21)), 0x93, 0x10665, 0x1ca820a188de43992c5b402,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0710 : MoveTable := (.node moves3Part0708 moves3Part0709)
/-- Generated certificate helper. -/
noncomputable def moves3Part0711 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, -16, -24), (-16,
    21, -12), (24, 12, -11)),
    0xe1, 0x1a868, 0x14900565830f1220cd13c6e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0712 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, -16, 24),
    (24, 12, 11), (16, -21, -12)), 0x2d, 0x19942, 0x1a9008ef44226595c41858a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0713 : MoveTable := (.node moves3Part0711 moves3Part0712)
/-- Generated certificate helper. -/
noncomputable def moves3Part0714 : MoveTable := (.node moves3Part0710 moves3Part0713)
/-- Generated certificate helper. -/
noncomputable def moves3Part0715 : MoveTable := (.node moves3Part0707 moves3Part0714)
/-- Generated certificate helper. -/
noncomputable def moves3Part0716 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, 16, -24), (-16,
    -21, -12), (24, -12, -11)), 0x1e,
    0x1306c, 0x12a3c60c594013348873c62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0717 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, 16, 24), (24,
    -12,
    11), (16, 21, -12)), 0xd2, 0xb544, 0x12d899103bc027116550583, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0718 : MoveTable := (.node moves3Part0716 moves3Part0717)
/-- Generated certificate helper. -/
noncomputable def moves3Part0719 : MoveTable := (.leaf (⟨3, 9, (10,
    0, 0), ((3, -24, 16), (-16, 12, 21), (-24, -11, -12)), 0x36, 0x2959,
    0x18f3a830195b172cc400909, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0720 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, -24, -16), (24,
    11, -12), (16,
    -12, 21)), 0x39, 0x2a63, 0x14e79223286084b0e61340b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0721 : MoveTable := (.node moves3Part0719 moves3Part0720)
/-- Generated certificate helper. -/
noncomputable def moves3Part0722 : MoveTable := (.node moves3Part0718 moves3Part0721)
/-- Generated certificate helper. -/
noncomputable def moves3Part0723 : MoveTable := (.leaf (⟨4, 16, (21,
    0, 0), ((-11, 24, 12), (-12, -16, 21), (24, 3, 16)), 0x4e, 0x1c0a9, 0x4f6ad5008124199878b8a8,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0724 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16, -21), (-24, -3, 16)), 0xb1,
    0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0725 : MoveTable := (.node moves3Part0723 moves3Part0724)
/-- Generated certificate helper. -/
noncomputable def moves3Part0726 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, 12, 24),
    (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0727 : MoveTable := (.leaf (⟨9, 12,
    (8, 0, 0), ((11, -12, 24), (-24, -16, 3), (-12, 21, 16)), 0xb1, 0xc615,
    0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0728 : MoveTable := (.node moves3Part0726 moves3Part0727)
/-- Generated certificate helper. -/
noncomputable def moves3Part0729 : MoveTable := (.node moves3Part0725 moves3Part0728)
/-- Generated certificate helper. -/
noncomputable def moves3Part0730 : MoveTable := (.node moves3Part0722 moves3Part0729)
/-- Generated certificate helper. -/
noncomputable def moves3Part0731 : MoveTable := (.node moves3Part0715 moves3Part0730)
/-- Generated certificate helper. -/
noncomputable def moves3Part0732 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0),
    ((-11, -12, 24), (24, -16, 3), (-12, -21, -16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0733 : MoveTable := (.leaf (⟨9, 12, (8, 0, 0), ((11, 12, 24), (-24,
    16, 3), (-12, -21, 16)), 0x1b, 0x21a13,
    0x183140af6b809311013ae2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0734 : MoveTable := (.node moves3Part0732 moves3Part0733)
/-- Generated certificate helper. -/
noncomputable def moves3Part0735 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16,
    21), (24, -3, 16)), 0xe4, 0x232a8, 0x1e249020541ab61c66438b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0736 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0),
    ((11, 24, 12), (-12, 16, -21), (-24, 3, 16)), 0x1b, 0x5313, 0x4933c618b1ab2a88071d10, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0737 : MoveTable := (.node moves3Part0735 moves3Part0736)
/-- Generated certificate helper. -/
noncomputable def moves3Part0738 : MoveTable := (.node moves3Part0734 moves3Part0737)
/-- Generated certificate helper. -/
noncomputable def moves3Part0739 : MoveTable := (.leaf (⟨2, 26, (18, 0, 0), ((21, -16, -12), (16,
    3, 24), (-12, -24, 11)), 0x1e,
    0x210ea, 0xa33bdcc1290b80121234d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0740 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, -16, 12), (-12,
    -24, -11), (16, 3, -24)), 0x87, 0x5313, 0x4669d2b40dca0c40c215f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0741 : MoveTable := (.node moves3Part0739 moves3Part0740)
/-- Generated certificate helper. -/
noncomputable def moves3Part0742 : MoveTable := (.leaf (⟨9, 25,
    (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x44680ac5a1ee8282349a27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0743 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, -12, 16), (16,
    24, -3), (12,
    -11, -24)), 0x9c, 0x2a644, 0x830bd265396d44440640a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0744 : MoveTable := (.node moves3Part0742 moves3Part0743)
/-- Generated certificate helper. -/
noncomputable def moves3Part0745 : MoveTable := (.node moves3Part0741 moves3Part0744)
/-- Generated certificate helper. -/
noncomputable def moves3Part0746 : MoveTable := (.node moves3Part0738 moves3Part0745)
/-- Generated certificate helper. -/
noncomputable def moves3Part0747 : MoveTable := (.leaf (⟨9,
    25, (18, 0, 0), ((21, 12, -16), (12, 11, 24), (16, -24, 3)), 0x39, 0x23a42,
    0x827b9682b1a008e0a39a29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0748 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12,
    11, -24)), 0xc9, 0x15843, 0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0749 : MoveTable := (.node moves3Part0747 moves3Part0748)
/-- Generated certificate helper. -/
noncomputable def moves3Part0750 : MoveTable := (.leaf (⟨2, 20, (18, 0, 0),
    ((21, 16, -12), (-16, 3, -24), (-12, 24, 11)), 0x4b, 0xd423, 0x77344c428a97862382c86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0751 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11), (16, -3, -24)), 0x78, 0x28711,
    0xc2729034ada703031815e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0752 : MoveTable := (.node moves3Part0750 moves3Part0751)
/-- Generated certificate helper. -/
noncomputable def moves3Part0753 : MoveTable := (.node moves3Part0749 moves3Part0752)
/-- Generated certificate helper. -/
noncomputable def moves3Part0754 : MoveTable := (.leaf (⟨3, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x2112840438c465a1ec525cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0755 : MoveTable := (.leaf (⟨3, 28, (0,
    13, 0), ((29, 0, 0), (0, -20, -21), (0, 21, -20)), 0x1b, 0x2c2c2, 0x230118e3010a17b1686a5ca,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0756 : MoveTable := (.node moves3Part0754 moves3Part0755)
/-- Generated certificate helper. -/
noncomputable def moves3Part0757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0759 : MoveTable := (.node moves3Part0757 moves3Part0758)
/-- Generated certificate helper. -/
noncomputable def moves3Part0760 : MoveTable := (.node moves3Part0756 moves3Part0759)
/-- Generated certificate helper. -/
noncomputable def moves3Part0761 : MoveTable := (.node moves3Part0753 moves3Part0760)
/-- Generated certificate helper. -/
noncomputable def moves3Part0762 : MoveTable := (.node moves3Part0746 moves3Part0761)
/-- Generated certificate helper. -/
noncomputable def moves3Part0763 : MoveTable := (.node moves3Part0731 moves3Part0762)
/-- Generated certificate helper. -/
noncomputable def moves3Part0764 : MoveTable := (.node moves3Part0700 moves3Part0763)
/-- Generated certificate helper. -/
noncomputable def moves3Part0765 : MoveTable := (.node moves3Part0637 moves3Part0764)
/-- Generated certificate helper. -/
noncomputable def moves3Part0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2,
    -2, 1)), 0, 0x1a225, 0x16e03c316b20938c44428c5, 0x2fa6ca1d7af8905038b4eb138d4416cd963905⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0767 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2, -1)), 0, 0x1035c,
    0x10d48e0152df1014c271187, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0768 : MoveTable := (.node moves3Part0766 moves3Part0767)
/-- Generated certificate helper. -/
noncomputable def moves3Part0769 : MoveTable := (.leaf (⟨3, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x14f835c80444c194c13a48b,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0770 : MoveTable := (.leaf (⟨7, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0771 : MoveTable := (.node moves3Part0769 moves3Part0770)
/-- Generated certificate helper. -/
noncomputable def moves3Part0772 : MoveTable := (.node moves3Part0768 moves3Part0771)
/-- Generated certificate helper. -/
noncomputable def moves3Part0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0775 : MoveTable := (.node moves3Part0773 moves3Part0774)
/-- Generated certificate helper. -/
noncomputable def moves3Part0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0778 : MoveTable := (.node moves3Part0776 moves3Part0777)
/-- Generated certificate helper. -/
noncomputable def moves3Part0779 : MoveTable := (.node moves3Part0775 moves3Part0778)
/-- Generated certificate helper. -/
noncomputable def moves3Part0780 : MoveTable := (.node moves3Part0772 moves3Part0779)
/-- Generated certificate helper. -/
noncomputable def moves3Part0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0783 : MoveTable := (.node moves3Part0781 moves3Part0782)
/-- Generated certificate helper. -/
noncomputable def moves3Part0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0786 : MoveTable := (.node moves3Part0784 moves3Part0785)
/-- Generated certificate helper. -/
noncomputable def moves3Part0787 : MoveTable := (.node moves3Part0783 moves3Part0786)
/-- Generated certificate helper. -/
noncomputable def moves3Part0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0790 : MoveTable := (.node moves3Part0788 moves3Part0789)
/-- Generated certificate helper. -/
noncomputable def moves3Part0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0793 : MoveTable := (.node moves3Part0791 moves3Part0792)
/-- Generated certificate helper. -/
noncomputable def moves3Part0794 : MoveTable := (.node moves3Part0790 moves3Part0793)
/-- Generated certificate helper. -/
noncomputable def moves3Part0795 : MoveTable := (.node moves3Part0787 moves3Part0794)
/-- Generated certificate helper. -/
noncomputable def moves3Part0796 : MoveTable := (.node moves3Part0780 moves3Part0795)
/-- Generated certificate helper. -/
noncomputable def moves3Part0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0799 : MoveTable := (.node moves3Part0797 moves3Part0798)
/-- Generated certificate helper. -/
noncomputable def moves3Part0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0801 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0802 : MoveTable := (.node moves3Part0800 moves3Part0801)
/-- Generated certificate helper. -/
noncomputable def moves3Part0803 : MoveTable := (.node moves3Part0799 moves3Part0802)
/-- Generated certificate helper. -/
noncomputable def moves3Part0804 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0806 : MoveTable := (.node moves3Part0804 moves3Part0805)
/-- Generated certificate helper. -/
noncomputable def moves3Part0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0809 : MoveTable := (.node moves3Part0807 moves3Part0808)
/-- Generated certificate helper. -/
noncomputable def moves3Part0810 : MoveTable := (.node moves3Part0806 moves3Part0809)
/-- Generated certificate helper. -/
noncomputable def moves3Part0811 : MoveTable := (.node moves3Part0803 moves3Part0810)
/-- Generated certificate helper. -/
noncomputable def moves3Part0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0814 : MoveTable := (.node moves3Part0812 moves3Part0813)
/-- Generated certificate helper. -/
noncomputable def moves3Part0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0816 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0817 : MoveTable := (.node moves3Part0815 moves3Part0816)
/-- Generated certificate helper. -/
noncomputable def moves3Part0818 : MoveTable := (.node moves3Part0814 moves3Part0817)
/-- Generated certificate helper. -/
noncomputable def moves3Part0819 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0821 : MoveTable := (.node moves3Part0819 moves3Part0820)
/-- Generated certificate helper. -/
noncomputable def moves3Part0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0824 : MoveTable := (.node moves3Part0822 moves3Part0823)
/-- Generated certificate helper. -/
noncomputable def moves3Part0825 : MoveTable := (.node moves3Part0821 moves3Part0824)
/-- Generated certificate helper. -/
noncomputable def moves3Part0826 : MoveTable := (.node moves3Part0818 moves3Part0825)
/-- Generated certificate helper. -/
noncomputable def moves3Part0827 : MoveTable := (.node moves3Part0811 moves3Part0826)
/-- Generated certificate helper. -/
noncomputable def moves3Part0828 : MoveTable := (.node moves3Part0796 moves3Part0827)
/-- Generated certificate helper. -/
noncomputable def moves3Part0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0, -3)), 0x39, 0, 0xe559068039a64c1f16082a,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0831 : MoveTable := (.node moves3Part0829 moves3Part0830)
/-- Generated certificate helper. -/
noncomputable def moves3Part0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0xa43a5a1608c88ae0a70c0f,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503, 0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0834 : MoveTable := (.node moves3Part0832 moves3Part0833)
/-- Generated certificate helper. -/
noncomputable def moves3Part0835 : MoveTable := (.node moves3Part0831 moves3Part0834)
/-- Generated certificate helper. -/
noncomputable def moves3Part0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x230118e3010a17b1686a5ca, 0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0837 : MoveTable := (.leaf (⟨3, 5, (0, 3,
    0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0838 : MoveTable := (.node moves3Part0836 moves3Part0837)
/-- Generated certificate helper. -/
noncomputable def moves3Part0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0841 : MoveTable := (.node moves3Part0839 moves3Part0840)
/-- Generated certificate helper. -/
noncomputable def moves3Part0842 : MoveTable := (.node moves3Part0838 moves3Part0841)
/-- Generated certificate helper. -/
noncomputable def moves3Part0843 : MoveTable := (.node moves3Part0835 moves3Part0842)
/-- Generated certificate helper. -/
noncomputable def moves3Part0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0846 : MoveTable := (.node moves3Part0844 moves3Part0845)
/-- Generated certificate helper. -/
noncomputable def moves3Part0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0849 : MoveTable := (.node moves3Part0847 moves3Part0848)
/-- Generated certificate helper. -/
noncomputable def moves3Part0850 : MoveTable := (.node moves3Part0846 moves3Part0849)
/-- Generated certificate helper. -/
noncomputable def moves3Part0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0853 : MoveTable := (.node moves3Part0851 moves3Part0852)
/-- Generated certificate helper. -/
noncomputable def moves3Part0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0856 : MoveTable := (.node moves3Part0854 moves3Part0855)
/-- Generated certificate helper. -/
noncomputable def moves3Part0857 : MoveTable := (.node moves3Part0853 moves3Part0856)
/-- Generated certificate helper. -/
noncomputable def moves3Part0858 : MoveTable := (.node moves3Part0850 moves3Part0857)
/-- Generated certificate helper. -/
noncomputable def moves3Part0859 : MoveTable := (.node moves3Part0843 moves3Part0858)
/-- Generated certificate helper. -/
noncomputable def moves3Part0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0862 : MoveTable := (.node moves3Part0860 moves3Part0861)
/-- Generated certificate helper. -/
noncomputable def moves3Part0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0865 : MoveTable := (.node moves3Part0863 moves3Part0864)
/-- Generated certificate helper. -/
noncomputable def moves3Part0866 : MoveTable := (.node moves3Part0862 moves3Part0865)
/-- Generated certificate helper. -/
noncomputable def moves3Part0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0869 : MoveTable := (.node moves3Part0867 moves3Part0868)
/-- Generated certificate helper. -/
noncomputable def moves3Part0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0872 : MoveTable := (.node moves3Part0870 moves3Part0871)
/-- Generated certificate helper. -/
noncomputable def moves3Part0873 : MoveTable := (.node moves3Part0869 moves3Part0872)
/-- Generated certificate helper. -/
noncomputable def moves3Part0874 : MoveTable := (.node moves3Part0866 moves3Part0873)
/-- Generated certificate helper. -/
noncomputable def moves3Part0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0877 : MoveTable := (.node moves3Part0875 moves3Part0876)
/-- Generated certificate helper. -/
noncomputable def moves3Part0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0880 : MoveTable := (.node moves3Part0878 moves3Part0879)
/-- Generated certificate helper. -/
noncomputable def moves3Part0881 : MoveTable := (.node moves3Part0877 moves3Part0880)
/-- Generated certificate helper. -/
noncomputable def moves3Part0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0884 : MoveTable := (.node moves3Part0882 moves3Part0883)
/-- Generated certificate helper. -/
noncomputable def moves3Part0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0887 : MoveTable := (.node moves3Part0885 moves3Part0886)
/-- Generated certificate helper. -/
noncomputable def moves3Part0888 : MoveTable := (.node moves3Part0884 moves3Part0887)
/-- Generated certificate helper. -/
noncomputable def moves3Part0889 : MoveTable := (.node moves3Part0881 moves3Part0888)
/-- Generated certificate helper. -/
noncomputable def moves3Part0890 : MoveTable := (.node moves3Part0874 moves3Part0889)
/-- Generated certificate helper. -/
noncomputable def moves3Part0891 : MoveTable := (.node moves3Part0859 moves3Part0890)
/-- Generated certificate helper. -/
noncomputable def moves3Part0892 : MoveTable := (.node moves3Part0828 moves3Part0891)
/-- Generated certificate helper. -/
noncomputable def moves3Part0893 : MoveTable := (.leaf (⟨8, 3, (9,
    0, 0), ((-15, -8, 0), (8, -15, 0), (0, 0, 17)), 0x4b, 0x11728, 0,
    0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0894 : MoveTable := (.leaf (⟨10, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8, 0, 15)), 0xc6, 0x3855, 0, 0x26d5024f64483ee6c9c1f9736e0572d15a045a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0895 : MoveTable := (.node moves3Part0893 moves3Part0894)
/-- Generated certificate helper. -/
noncomputable def moves3Part0896 : MoveTable := (.leaf (⟨3, 2, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (8, 0, 15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0897 : MoveTable := (.leaf (⟨4, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x23094c22399ee5ab7ae769542738215ac1dae0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0898 : MoveTable := (.node moves3Part0896 moves3Part0897)
/-- Generated certificate helper. -/
noncomputable def moves3Part0899 : MoveTable := (.node moves3Part0895 moves3Part0898)
/-- Generated certificate helper. -/
noncomputable def moves3Part0900 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x62b3a8a604e0c4ea98c16d418ba23ef2de79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0901 : MoveTable := (.leaf (⟨4, 6, (16, 0, 0), ((-1, -12, 12), (12,
    -9,
    -8), (-12, -8, -9)), 0x27, 0x108e9, 0, 0x237dd7513406965148c18a3a76471676d771c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0902 : MoveTable := (.node moves3Part0900 moves3Part0901)
/-- Generated certificate helper. -/
noncomputable def moves3Part0903 : MoveTable := (.leaf (⟨11, 5, (16, 0, 0), ((-1, 12, -12), (-12,
    8, 9), (12, 9, 8)), 0xe4, 0x19115, 0,
    0x220603c27523b9b3b176fa450c3656aed797⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0904 : MoveTable := (.leaf (⟨3, 7, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9), (-12, -9, 8)), 0x1b, 0x86ac, 0, 0x430a80e3d994825b35e2357ea46ba085e7779⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0905 : MoveTable := (.node moves3Part0903 moves3Part0904)
/-- Generated certificate helper. -/
noncomputable def moves3Part0906 : MoveTable := (.node moves3Part0902 moves3Part0905)
/-- Generated certificate helper. -/
noncomputable def moves3Part0907 : MoveTable := (.node moves3Part0899 moves3Part0906)
/-- Generated certificate helper. -/
noncomputable def moves3Part0908 : MoveTable := (.leaf (⟨11, 13, (2, 0, 0), ((9, -12, -8), (8, 12,
    -9), (12, 1, 12)), 0x36,
    0x19aa0, 0, 0x2632bb24dd614c5dea471874b752b0a26007ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0909 : MoveTable := (.leaf (⟨3, 9, (2, 0, 0), ((9, -12,
    8), (-12, -1, 12), (8, 12, 9)), 0x6c, 0x1ab01, 0, 0x4f91915b5f13a6d2ce2c90716390694d0f467⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0910 : MoveTable := (.node moves3Part0908 moves3Part0909)
/-- Generated certificate helper. -/
noncomputable def moves3Part0911 : MoveTable := (.leaf (⟨0, 12, (15, 0, 0), ((-9, 8, 12), (-8, 9,
    -12), (12, 12, 1)), 0x4b, 0x13305, 0,
    0x72c68917d4b47272db197dddd1061e611015c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0912 : MoveTable := (.leaf (⟨10, 9, (2, 0, 0), ((9, -8, 12), (-12,
    -12,
    1), (8, -9, -12)), 0x2d, 0x1306c, 0, 0x1e2bd666c4ac85b21b25389d65a55381119c3d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0913 : MoveTable := (.node moves3Part0911 moves3Part0912)
/-- Generated certificate helper. -/
noncomputable def moves3Part0914 : MoveTable := (.node moves3Part0910 moves3Part0913)
/-- Generated certificate helper. -/
noncomputable def moves3Part0915 : MoveTable := (.leaf (⟨5, 14, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (8, 9, 12)), 0x87, 0x8953, 0,
    0x2013e5b74b3583736ba3e6470e2554ad5e8900⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0916 : MoveTable := (.leaf (⟨6, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12, -12, -1)), 0x1e, 0x8ae2, 0, 0xddab5072eb7e9139958d11311379f14e1461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0917 : MoveTable := (.node moves3Part0915 moves3Part0916)
/-- Generated certificate helper. -/
noncomputable def moves3Part0918 : MoveTable := (.leaf (⟨5, 10, (2, 0, 0), ((9, 12, -8), (-8, 12,
    9), (-12, 1, -12)), 0x9c, 0x10665, 0,
    0xc7ee9ab2d519a0fc816f872721ab4d220ba3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0919 : MoveTable := (.leaf (⟨4, 9, (15, 0, 0), ((-9, -12, -8), (12,
    -1,
    -12), (-8, 12, -9)), 0xc6, 0x13305, 0, 0x1e2c4ed7456462438b4b29b5341a8e5c53f461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0920 : MoveTable := (.node moves3Part0918 moves3Part0919)
/-- Generated certificate helper. -/
noncomputable def moves3Part0921 : MoveTable := (.node moves3Part0917 moves3Part0920)
/-- Generated certificate helper. -/
noncomputable def moves3Part0922 : MoveTable := (.node moves3Part0914 moves3Part0921)
/-- Generated certificate helper. -/
noncomputable def moves3Part0923 : MoveTable := (.node moves3Part0907 moves3Part0922)
/-- Generated certificate helper. -/
noncomputable def moves3Part0924 : MoveTable := (.leaf (⟨2, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4,
    0x2c053, 0, 0x3bc7d31365f70566a64eac59002e8886d220eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0925 : MoveTable := (.leaf (⟨3, 17, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0, 0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0926 : MoveTable := (.node moves3Part0924 moves3Part0925)
/-- Generated certificate helper. -/
noncomputable def moves3Part0927 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0928 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0929 : MoveTable := (.node moves3Part0927 moves3Part0928)
/-- Generated certificate helper. -/
noncomputable def moves3Part0930 : MoveTable := (.node moves3Part0926 moves3Part0929)
/-- Generated certificate helper. -/
noncomputable def moves3Part0931 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0933 : MoveTable := (.node moves3Part0931 moves3Part0932)
/-- Generated certificate helper. -/
noncomputable def moves3Part0934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0936 : MoveTable := (.node moves3Part0934 moves3Part0935)
/-- Generated certificate helper. -/
noncomputable def moves3Part0937 : MoveTable := (.node moves3Part0933 moves3Part0936)
/-- Generated certificate helper. -/
noncomputable def moves3Part0938 : MoveTable := (.node moves3Part0930 moves3Part0937)
/-- Generated certificate helper. -/
noncomputable def moves3Part0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0941 : MoveTable := (.node moves3Part0939 moves3Part0940)
/-- Generated certificate helper. -/
noncomputable def moves3Part0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0943 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0944 : MoveTable := (.node moves3Part0942 moves3Part0943)
/-- Generated certificate helper. -/
noncomputable def moves3Part0945 : MoveTable := (.node moves3Part0941 moves3Part0944)
/-- Generated certificate helper. -/
noncomputable def moves3Part0946 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0948 : MoveTable := (.node moves3Part0946 moves3Part0947)
/-- Generated certificate helper. -/
noncomputable def moves3Part0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0951 : MoveTable := (.node moves3Part0949 moves3Part0950)
/-- Generated certificate helper. -/
noncomputable def moves3Part0952 : MoveTable := (.node moves3Part0948 moves3Part0951)
/-- Generated certificate helper. -/
noncomputable def moves3Part0953 : MoveTable := (.node moves3Part0945 moves3Part0952)
/-- Generated certificate helper. -/
noncomputable def moves3Part0954 : MoveTable := (.node moves3Part0938 moves3Part0953)
/-- Generated certificate helper. -/
noncomputable def moves3Part0955 : MoveTable := (.node moves3Part0923 moves3Part0954)
/-- Generated certificate helper. -/
noncomputable def moves3Part0956 : MoveTable := (.leaf (⟨8, 0, (18, 0, 0), ((21, 20, 0),
    (20, -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x1286b1ee216300894b018e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0957 : MoveTable := (.leaf (⟨10, 1, (18,
    0, 0), ((21, 0, 20), (0, 29, 0), (20, 0, -21)), 0x6c, 0x2c053, 0x14c691f04c5660206e28447,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0958 : MoveTable := (.node moves3Part0956 moves3Part0957)
/-- Generated certificate helper. -/
noncomputable def moves3Part0959 : MoveTable := (.leaf (⟨3, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0960 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650, 0x1098c0857b9ac52c22198e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0961 : MoveTable := (.node moves3Part0959 moves3Part0960)
/-- Generated certificate helper. -/
noncomputable def moves3Part0962 : MoveTable := (.node moves3Part0958 moves3Part0961)
/-- Generated certificate helper. -/
noncomputable def moves3Part0963 : MoveTable := (.leaf (⟨8, 9,
    (19, 0, 0), ((-3, -24, -16), (16, 12, -21), (24, -11, 12)), 0x63, 0x1035c,
    0x1ec6c4650c0ea311cb48900, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0964 : MoveTable := (.leaf (⟨10, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12, 21),
    (-24, 11, 12)), 0xc9, 0x14e5, 0x1ae830838896629d4f42420, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0965 : MoveTable := (.node moves3Part0963 moves3Part0964)
/-- Generated certificate helper. -/
noncomputable def moves3Part0966 : MoveTable := (.leaf (⟨6, 7, (10, 0,
    0), ((3, 16, 24), (16, -21, 12), (-24, -12, 11)), 0xe1, 0x1a868, 0x14900565830f1220cd13c6e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0967 : MoveTable := (.leaf (⟨9, 5, (19, 0, 0), ((-3, -16, 24), (-24,
    -12, -11), (16, -21, -12)), 0x87,
    0x1b1a, 0x16f188a97460469d060054c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0968 : MoveTable := (.node moves3Part0966 moves3Part0967)
/-- Generated certificate helper. -/
noncomputable def moves3Part0969 : MoveTable := (.node moves3Part0965 moves3Part0968)
/-- Generated certificate helper. -/
noncomputable def moves3Part0970 : MoveTable := (.node moves3Part0962 moves3Part0969)
/-- Generated certificate helper. -/
noncomputable def moves3Part0971 : MoveTable := (.leaf (⟨6, 11, (19, 0, 0),
    ((-3, 16, -24), (24, -12, -11), (16, 21, 12)), 0x78, 0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0972 : MoveTable := (.leaf (⟨2, 10, (10, 0, 0), ((3, -16, -24), (-24,
    12, -11), (16, 21, -12)), 0x87, 0x13305,
    0x10c81d313380179544589a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0973 : MoveTable := (.node moves3Part0971 moves3Part0972)
/-- Generated certificate helper. -/
noncomputable def moves3Part0974 : MoveTable := (.leaf (⟨4, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12,
    -21), (24, 11, 12)), 0x36, 0x2959, 0x18f3a830195b172cc400909, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0975 : MoveTable := (.leaf (⟨7, 8, (19, 0, 0),
    ((-3, 24, 16), (16, -12, 21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0976 : MoveTable := (.node moves3Part0974 moves3Part0975)
/-- Generated certificate helper. -/
noncomputable def moves3Part0977 : MoveTable := (.node moves3Part0973 moves3Part0976)
/-- Generated certificate helper. -/
noncomputable def moves3Part0978 : MoveTable := (.leaf (⟨4, 15, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (24, 3, 16)), 0xb1,
    0x466a, 0x28531b010dc7015648a4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0979 : MoveTable := (.leaf (⟨0, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (24, 3, -16)), 0xb1, 0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0980 : MoveTable := (.node moves3Part0978 moves3Part0979)
/-- Generated certificate helper. -/
noncomputable def moves3Part0981 : MoveTable := (.leaf (⟨7, 16,
    (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (24, 16, 3)), 0x72, 0x2340d,
    0x1e2505a9592001b0c774505, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0982 : MoveTable := (.leaf (⟨8, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16, 3),
    (-12, 21, 16)), 0xb1, 0xc615, 0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0983 : MoveTable := (.node moves3Part0981 moves3Part0982)
/-- Generated certificate helper. -/
noncomputable def moves3Part0984 : MoveTable := (.node moves3Part0980 moves3Part0983)
/-- Generated certificate helper. -/
noncomputable def moves3Part0985 : MoveTable := (.node moves3Part0977 moves3Part0984)
/-- Generated certificate helper. -/
noncomputable def moves3Part0986 : MoveTable := (.node moves3Part0970 moves3Part0985)
/-- Generated certificate helper. -/
noncomputable def moves3Part0987 : MoveTable := (.leaf (⟨9, 19, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (-12, -21, -16)), 0xb1, 0x14a58,
    0xb805064a9c33944f2458d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0988 : MoveTable := (.leaf (⟨7, 15, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16), (24,
    -16, -3)), 0x72, 0x20a99, 0x1011c0ec7284d2156033e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0989 : MoveTable := (.node moves3Part0987 moves3Part0988)
/-- Generated certificate helper. -/
noncomputable def moves3Part0990 : MoveTable := (.leaf (⟨1, 15, (21, 0, 0),
    ((-11, -24, 12), (12, -16, -21), (-24, 3, -16)), 0x1b, 0x2046b, 0x10171c436c14c590057a4d1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0991 : MoveTable := (.leaf (⟨5, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16, -21), (-24, 3, 16)), 0xe4,
    0x1d508, 0x2e2a0028ad4c334e3491f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0992 : MoveTable := (.node moves3Part0990 moves3Part0991)
/-- Generated certificate helper. -/
noncomputable def moves3Part0993 : MoveTable := (.node moves3Part0989 moves3Part0992)
/-- Generated certificate helper. -/
noncomputable def moves3Part0994 : MoveTable := (.leaf (⟨3, 20, (18, 0, 0), ((21, -16,
    -12), (-16, -3, -24), (-12, -24, 11)), 0xb4, 0x29622, 0xe02a50a131cd88de132c90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0995 : MoveTable := (.leaf (⟨3, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3, -24), (-12, -24, -11)), 0xb4, 0x14741,
    0x6411696858f1c04e39551, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0996 : MoveTable := (.node moves3Part0994 moves3Part0995)
/-- Generated certificate helper. -/
noncomputable def moves3Part0997 : MoveTable := (.leaf (⟨7, 26, (18, 0, 0), ((21, -12, -16), (16,
    24,
    3), (-12, 11, -24)), 0x36, 0xc615, 0x65708e87ad8a8240169226, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0998 : MoveTable := (.leaf (⟨9, 22, (18, 0, 0),
    ((21, -12, 16), (-12, 11, 24), (-16, -24, 3)), 0x93, 0x202d5, 0xe11a9667b1286c002744a4,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part0999 : MoveTable := (.node moves3Part0997 moves3Part0998)
/-- Generated certificate helper. -/
noncomputable def moves3Part1000 : MoveTable := (.node moves3Part0996 moves3Part0999)
/-- Generated certificate helper. -/
noncomputable def moves3Part1001 : MoveTable := (.node moves3Part0993 moves3Part1000)
/-- Generated certificate helper. -/
noncomputable def moves3Part1002 : MoveTable := (.leaf (⟨5, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12,
    -11, -24)), 0x63, 0x21a13, 0xa3629eb3a1c2006093122d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1003 : MoveTable := (.leaf (⟨6, 20, (18, 0, 0), ((21,
    12, 16), (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x7629a97144808df1240cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1004 : MoveTable := (.node moves3Part1002 moves3Part1003)
/-- Generated certificate helper. -/
noncomputable def moves3Part1005 : MoveTable := (.leaf (⟨9, 21, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x67b02d4ac8870a038a8a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1006 : MoveTable := (.leaf (⟨10, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11), (16,
    -3, -24)), 0x78, 0x28711, 0xc2729034ada703031815e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1007 : MoveTable := (.node moves3Part1005 moves3Part1006)
/-- Generated certificate helper. -/
noncomputable def moves3Part1008 : MoveTable := (.node moves3Part1004 moves3Part1007)
/-- Generated certificate helper. -/
noncomputable def moves3Part1009 : MoveTable := (.leaf (⟨2, 28, (0,
    16, 0), ((29, 0, 0), (0, 20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x2112840438c465a1ec525cd,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1010 : MoveTable := (.leaf (⟨3, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21), (0, 21, -20)), 0xb1, 0x2521a,
    0x211110a0198e14a9ae5bd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1011 : MoveTable := (.node moves3Part1009 moves3Part1010)
/-- Generated certificate helper. -/
noncomputable def moves3Part1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1014 : MoveTable := (.node moves3Part1012 moves3Part1013)
/-- Generated certificate helper. -/
noncomputable def moves3Part1015 : MoveTable := (.node moves3Part1011 moves3Part1014)
/-- Generated certificate helper. -/
noncomputable def moves3Part1016 : MoveTable := (.node moves3Part1008 moves3Part1015)
/-- Generated certificate helper. -/
noncomputable def moves3Part1017 : MoveTable := (.node moves3Part1001 moves3Part1016)
/-- Generated certificate helper. -/
noncomputable def moves3Part1018 : MoveTable := (.node moves3Part0986 moves3Part1017)
/-- Generated certificate helper. -/
noncomputable def moves3Part1019 : MoveTable := (.node moves3Part0955 moves3Part1018)
/-- Generated certificate helper. -/
noncomputable def moves3Part1020 : MoveTable := (.node moves3Part0892 moves3Part1019)
/-- Generated certificate helper. -/
noncomputable def moves3Part1021 : MoveTable := (.node moves3Part0765 moves3Part1020)
/-- Generated certificate helper. -/
noncomputable def moves3Part1022 : MoveTable := (.node moves3Part0510 moves3Part1021)
/-- Generated certificate helper. -/
noncomputable def moves3Part1023 : MoveTable := (.leaf (⟨2, 2,
    (1, 0, 0), ((1, -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1025 : MoveTable := (.node moves3Part1023 moves3Part1024)
/-- Generated certificate helper. -/
noncomputable def moves3Part1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1a88292f1c42b018a2238ec,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1028 : MoveTable := (.node moves3Part1026 moves3Part1027)
/-- Generated certificate helper. -/
noncomputable def moves3Part1029 : MoveTable := (.node moves3Part1025 moves3Part1028)
/-- Generated certificate helper. -/
noncomputable def moves3Part1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1032 : MoveTable := (.node moves3Part1030 moves3Part1031)
/-- Generated certificate helper. -/
noncomputable def moves3Part1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1035 : MoveTable := (.node moves3Part1033 moves3Part1034)
/-- Generated certificate helper. -/
noncomputable def moves3Part1036 : MoveTable := (.node moves3Part1032 moves3Part1035)
/-- Generated certificate helper. -/
noncomputable def moves3Part1037 : MoveTable := (.node moves3Part1029 moves3Part1036)
/-- Generated certificate helper. -/
noncomputable def moves3Part1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1040 : MoveTable := (.node moves3Part1038 moves3Part1039)
/-- Generated certificate helper. -/
noncomputable def moves3Part1041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1043 : MoveTable := (.node moves3Part1041 moves3Part1042)
/-- Generated certificate helper. -/
noncomputable def moves3Part1044 : MoveTable := (.node moves3Part1040 moves3Part1043)
/-- Generated certificate helper. -/
noncomputable def moves3Part1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1047 : MoveTable := (.node moves3Part1045 moves3Part1046)
/-- Generated certificate helper. -/
noncomputable def moves3Part1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1050 : MoveTable := (.node moves3Part1048 moves3Part1049)
/-- Generated certificate helper. -/
noncomputable def moves3Part1051 : MoveTable := (.node moves3Part1047 moves3Part1050)
/-- Generated certificate helper. -/
noncomputable def moves3Part1052 : MoveTable := (.node moves3Part1044 moves3Part1051)
/-- Generated certificate helper. -/
noncomputable def moves3Part1053 : MoveTable := (.node moves3Part1037 moves3Part1052)
/-- Generated certificate helper. -/
noncomputable def moves3Part1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1056 : MoveTable := (.node moves3Part1054 moves3Part1055)
/-- Generated certificate helper. -/
noncomputable def moves3Part1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1059 : MoveTable := (.node moves3Part1057 moves3Part1058)
/-- Generated certificate helper. -/
noncomputable def moves3Part1060 : MoveTable := (.node moves3Part1056 moves3Part1059)
/-- Generated certificate helper. -/
noncomputable def moves3Part1061 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1063 : MoveTable := (.node moves3Part1061 moves3Part1062)
/-- Generated certificate helper. -/
noncomputable def moves3Part1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1066 : MoveTable := (.node moves3Part1064 moves3Part1065)
/-- Generated certificate helper. -/
noncomputable def moves3Part1067 : MoveTable := (.node moves3Part1063 moves3Part1066)
/-- Generated certificate helper. -/
noncomputable def moves3Part1068 : MoveTable := (.node moves3Part1060 moves3Part1067)
/-- Generated certificate helper. -/
noncomputable def moves3Part1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1071 : MoveTable := (.node moves3Part1069 moves3Part1070)
/-- Generated certificate helper. -/
noncomputable def moves3Part1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1074 : MoveTable := (.node moves3Part1072 moves3Part1073)
/-- Generated certificate helper. -/
noncomputable def moves3Part1075 : MoveTable := (.node moves3Part1071 moves3Part1074)
/-- Generated certificate helper. -/
noncomputable def moves3Part1076 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1078 : MoveTable := (.node moves3Part1076 moves3Part1077)
/-- Generated certificate helper. -/
noncomputable def moves3Part1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1081 : MoveTable := (.node moves3Part1079 moves3Part1080)
/-- Generated certificate helper. -/
noncomputable def moves3Part1082 : MoveTable := (.node moves3Part1078 moves3Part1081)
/-- Generated certificate helper. -/
noncomputable def moves3Part1083 : MoveTable := (.node moves3Part1075 moves3Part1082)
/-- Generated certificate helper. -/
noncomputable def moves3Part1084 : MoveTable := (.node moves3Part1068 moves3Part1083)
/-- Generated certificate helper. -/
noncomputable def moves3Part1085 : MoveTable := (.node moves3Part1053 moves3Part1084)
/-- Generated certificate helper. -/
noncomputable def moves3Part1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1088 : MoveTable := (.node moves3Part1086 moves3Part1087)
/-- Generated certificate helper. -/
noncomputable def moves3Part1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4, 0, 3)), 0xc6, 0,
    0xa722d03700cd8262f6044a, 0xc84de98d58f92380c1c9502b77caf57378451⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1090 : MoveTable := (.leaf (⟨8, 0, (3, 0, 0),
    ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1091 : MoveTable := (.node moves3Part1089 moves3Part1090)
/-- Generated certificate helper. -/
noncomputable def moves3Part1092 : MoveTable := (.node moves3Part1088 moves3Part1091)
/-- Generated certificate helper. -/
noncomputable def moves3Part1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0x21138045304647ad884b54e, 0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1095 : MoveTable := (.node moves3Part1093 moves3Part1094)
/-- Generated certificate helper. -/
noncomputable def moves3Part1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1098 : MoveTable := (.node moves3Part1096 moves3Part1097)
/-- Generated certificate helper. -/
noncomputable def moves3Part1099 : MoveTable := (.node moves3Part1095 moves3Part1098)
/-- Generated certificate helper. -/
noncomputable def moves3Part1100 : MoveTable := (.node moves3Part1092 moves3Part1099)
/-- Generated certificate helper. -/
noncomputable def moves3Part1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1103 : MoveTable := (.node moves3Part1101 moves3Part1102)
/-- Generated certificate helper. -/
noncomputable def moves3Part1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1106 : MoveTable := (.node moves3Part1104 moves3Part1105)
/-- Generated certificate helper. -/
noncomputable def moves3Part1107 : MoveTable := (.node moves3Part1103 moves3Part1106)
/-- Generated certificate helper. -/
noncomputable def moves3Part1108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1110 : MoveTable := (.node moves3Part1108 moves3Part1109)
/-- Generated certificate helper. -/
noncomputable def moves3Part1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1112 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1113 : MoveTable := (.node moves3Part1111 moves3Part1112)
/-- Generated certificate helper. -/
noncomputable def moves3Part1114 : MoveTable := (.node moves3Part1110 moves3Part1113)
/-- Generated certificate helper. -/
noncomputable def moves3Part1115 : MoveTable := (.node moves3Part1107 moves3Part1114)
/-- Generated certificate helper. -/
noncomputable def moves3Part1116 : MoveTable := (.node moves3Part1100 moves3Part1115)
/-- Generated certificate helper. -/
noncomputable def moves3Part1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1118 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1119 : MoveTable := (.node moves3Part1117 moves3Part1118)
/-- Generated certificate helper. -/
noncomputable def moves3Part1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1122 : MoveTable := (.node moves3Part1120 moves3Part1121)
/-- Generated certificate helper. -/
noncomputable def moves3Part1123 : MoveTable := (.node moves3Part1119 moves3Part1122)
/-- Generated certificate helper. -/
noncomputable def moves3Part1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1126 : MoveTable := (.node moves3Part1124 moves3Part1125)
/-- Generated certificate helper. -/
noncomputable def moves3Part1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1129 : MoveTable := (.node moves3Part1127 moves3Part1128)
/-- Generated certificate helper. -/
noncomputable def moves3Part1130 : MoveTable := (.node moves3Part1126 moves3Part1129)
/-- Generated certificate helper. -/
noncomputable def moves3Part1131 : MoveTable := (.node moves3Part1123 moves3Part1130)
/-- Generated certificate helper. -/
noncomputable def moves3Part1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1133 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1134 : MoveTable := (.node moves3Part1132 moves3Part1133)
/-- Generated certificate helper. -/
noncomputable def moves3Part1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1137 : MoveTable := (.node moves3Part1135 moves3Part1136)
/-- Generated certificate helper. -/
noncomputable def moves3Part1138 : MoveTable := (.node moves3Part1134 moves3Part1137)
/-- Generated certificate helper. -/
noncomputable def moves3Part1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1141 : MoveTable := (.node moves3Part1139 moves3Part1140)
/-- Generated certificate helper. -/
noncomputable def moves3Part1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1144 : MoveTable := (.node moves3Part1142 moves3Part1143)
/-- Generated certificate helper. -/
noncomputable def moves3Part1145 : MoveTable := (.node moves3Part1141 moves3Part1144)
/-- Generated certificate helper. -/
noncomputable def moves3Part1146 : MoveTable := (.node moves3Part1138 moves3Part1145)
/-- Generated certificate helper. -/
noncomputable def moves3Part1147 : MoveTable := (.node moves3Part1131 moves3Part1146)
/-- Generated certificate helper. -/
noncomputable def moves3Part1148 : MoveTable := (.node moves3Part1116 moves3Part1147)
/-- Generated certificate helper. -/
noncomputable def moves3Part1149 : MoveTable := (.node moves3Part1085 moves3Part1148)
/-- Generated certificate helper. -/
noncomputable def moves3Part1150 : MoveTable := (.leaf (⟨3, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b,
    0x11728, 0, 0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1151 : MoveTable := (.leaf (⟨6, 0, (8, 0, 0), ((15, 0, 8),
    (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0, 0x211309d37c8e1eeaaaa2f9b2e1896a099b8076⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1152 : MoveTable := (.node moves3Part1150 moves3Part1151)
/-- Generated certificate helper. -/
noncomputable def moves3Part1153 : MoveTable := (.leaf (⟨9, 1, (9, 0, 0), ((-15, 0, 8), (0, 17,
    0), (-8, 0, -15)), 0x39, 0x1888d, 0,
    0x1b3029f28b064cf5363e2fcd98b05baa8a083a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1154 : MoveTable := (.leaf (⟨1, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0x192838602adb3322d8ef3375129a49df10eea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1155 : MoveTable := (.node moves3Part1153 moves3Part1154)
/-- Generated certificate helper. -/
noncomputable def moves3Part1156 : MoveTable := (.node moves3Part1152 moves3Part1155)
/-- Generated certificate helper. -/
noncomputable def moves3Part1157 : MoveTable := (.leaf (⟨7, 5, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (-12, 9, -8)), 0x4e, 0xbb10, 0,
    0x40d4b0980c81dbec56ccee5a8d943291bd79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1158 : MoveTable := (.leaf (⟨4, 5, (16, 0, 0), ((-1, -12, 12), (-12,
    9,
    8), (12, 8, 9)), 0xd8, 0xb82a, 0, 0x408609a0c8696d8fb73e6541a8b8a999af6fc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1159 : MoveTable := (.node moves3Part1157 moves3Part1158)
/-- Generated certificate helper. -/
noncomputable def moves3Part1160 : MoveTable := (.leaf (⟨3, 5, (16, 0, 0), ((-1, 12, -12), (-12,
    -9, -8), (12, -8, -9)), 0x27, 0xb544, 0,
    0x4048e41d13102cdeed9ecdcb1515d0c8e5fb5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1161 : MoveTable := (.leaf (⟨10, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1162 : MoveTable := (.node moves3Part1160 moves3Part1161)
/-- Generated certificate helper. -/
noncomputable def moves3Part1163 : MoveTable := (.node moves3Part1159 moves3Part1162)
/-- Generated certificate helper. -/
noncomputable def moves3Part1164 : MoveTable := (.node moves3Part1156 moves3Part1163)
/-- Generated certificate helper. -/
noncomputable def moves3Part1165 : MoveTable := (.leaf (⟨7, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c,
    0x8ae2, 0, 0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1166 : MoveTable := (.leaf (⟨3, 15, (15, 0, 0), ((-9, 12,
    -8), (-12, -1, 12), (-8, -12, -9)), 0xc6, 0x2959, 0,
    0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1167 : MoveTable := (.node moves3Part1165 moves3Part1166)
/-- Generated certificate helper. -/
noncomputable def moves3Part1168 : MoveTable := (.leaf (⟨2, 13, (2, 0, 0), ((9, -8, -12),
    (8, -9, 12), (12, 12, 1)), 0x1e, 0xb544, 0, 0x73cecb0750957a30cb9d5cd593169a420817d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1169 : MoveTable := (.leaf (⟨10, 15, (15, 0, 0), ((-9, 8, -12), (-12,
    -12, 1), (-8, 9, 12)), 0x87, 0x10665, 0,
    0x222ceda8b33062c9d556ba7a5e6b2406f0243c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1170 : MoveTable := (.node moves3Part1168 moves3Part1169)
/-- Generated certificate helper. -/
noncomputable def moves3Part1171 : MoveTable := (.node moves3Part1167 moves3Part1170)
/-- Generated certificate helper. -/
noncomputable def moves3Part1172 : MoveTable := (.leaf (⟨0, 14, (15, 0, 0), ((-9,
    -8, 12), (-12, 12, -1), (8, 9, 12)), 0x87, 0x8953, 0,
    0x2013e5b74b3583736ba3e6470e2554ad5e8900⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1173 : MoveTable := (.leaf (⟨10, 11, (2, 0, 0), ((9, 8, 12), (-8, -9,
    12), (12, -12, -1)), 0x1e, 0x8ae2, 0, 0xddab5072eb7e9139958d11311379f14e1461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1174 : MoveTable := (.node moves3Part1172 moves3Part1173)
/-- Generated certificate helper. -/
noncomputable def moves3Part1175 : MoveTable := (.leaf (⟨9, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (8, -12, -9)), 0xc6, 0x14e5, 0,
    0x3065f19d1d2d7ac9c99a9b916a3b3951403a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1176 : MoveTable := (.leaf (⟨7, 13, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (12, -1, -12)), 0x9c, 0x19115, 0, 0x263a42bb265c53b38853ef834456969a95f420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1177 : MoveTable := (.node moves3Part1175 moves3Part1176)
/-- Generated certificate helper. -/
noncomputable def moves3Part1178 : MoveTable := (.node moves3Part1174 moves3Part1177)
/-- Generated certificate helper. -/
noncomputable def moves3Part1179 : MoveTable := (.node moves3Part1171 moves3Part1178)
/-- Generated certificate helper. -/
noncomputable def moves3Part1180 : MoveTable := (.node moves3Part1164 moves3Part1179)
/-- Generated certificate helper. -/
noncomputable def moves3Part1181 : MoveTable := (.leaf (⟨5, 17, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, -15, -8)), 0x1b,
    0x2c688, 0, 0x3bc86eec9e28f2db493572a68c517041259d04⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1182 : MoveTable := (.leaf (⟨4, 17, (0, 9, 0), ((17, 0,
    0), (0, -15, 8), (0, 8, 15)), 0xd8, 0x2521a, 0, 0x39dc31fba4277aa556c94da0c643035c241167⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1183 : MoveTable := (.node moves3Part1181 moves3Part1182)
/-- Generated certificate helper. -/
noncomputable def moves3Part1184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1185 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1186 : MoveTable := (.node moves3Part1184 moves3Part1185)
/-- Generated certificate helper. -/
noncomputable def moves3Part1187 : MoveTable := (.node moves3Part1183 moves3Part1186)
/-- Generated certificate helper. -/
noncomputable def moves3Part1188 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1190 : MoveTable := (.node moves3Part1188 moves3Part1189)
/-- Generated certificate helper. -/
noncomputable def moves3Part1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1193 : MoveTable := (.node moves3Part1191 moves3Part1192)
/-- Generated certificate helper. -/
noncomputable def moves3Part1194 : MoveTable := (.node moves3Part1190 moves3Part1193)
/-- Generated certificate helper. -/
noncomputable def moves3Part1195 : MoveTable := (.node moves3Part1187 moves3Part1194)
/-- Generated certificate helper. -/
noncomputable def moves3Part1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1198 : MoveTable := (.node moves3Part1196 moves3Part1197)
/-- Generated certificate helper. -/
noncomputable def moves3Part1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1200 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1201 : MoveTable := (.node moves3Part1199 moves3Part1200)
/-- Generated certificate helper. -/
noncomputable def moves3Part1202 : MoveTable := (.node moves3Part1198 moves3Part1201)
/-- Generated certificate helper. -/
noncomputable def moves3Part1203 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1205 : MoveTable := (.node moves3Part1203 moves3Part1204)
/-- Generated certificate helper. -/
noncomputable def moves3Part1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1208 : MoveTable := (.node moves3Part1206 moves3Part1207)
/-- Generated certificate helper. -/
noncomputable def moves3Part1209 : MoveTable := (.node moves3Part1205 moves3Part1208)
/-- Generated certificate helper. -/
noncomputable def moves3Part1210 : MoveTable := (.node moves3Part1202 moves3Part1209)
/-- Generated certificate helper. -/
noncomputable def moves3Part1211 : MoveTable := (.node moves3Part1195 moves3Part1210)
/-- Generated certificate helper. -/
noncomputable def moves3Part1212 : MoveTable := (.node moves3Part1180 moves3Part1211)
/-- Generated certificate helper. -/
noncomputable def moves3Part1213 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((21, 20, 0),
    (-20, 21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1214 : MoveTable := (.leaf (⟨6, 3, (11,
    0, 0), ((-21, 0, -20), (20, 0, -21), (0, 29, 0)), 0x63, 0x254c1, 0x1ee41d515c1261342c28c04,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1215 : MoveTable := (.node moves3Part1213 moves3Part1214)
/-- Generated certificate helper. -/
noncomputable def moves3Part1216 : MoveTable := (.leaf (⟨9, 1, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (20, 0, 21)), 0x93,
    0x2508b, 0x18a2360f8a4cb401c328827, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1217 : MoveTable := (.leaf (⟨1, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29),
    (20, 21, 0)), 0x87, 0x2c419, 0x14c844866ade943803114e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1218 : MoveTable := (.node moves3Part1216 moves3Part1217)
/-- Generated certificate helper. -/
noncomputable def moves3Part1219 : MoveTable := (.node moves3Part1215 moves3Part1218)
/-- Generated certificate helper. -/
noncomputable def moves3Part1220 : MoveTable := (.leaf (⟨9, 9,
    (10, 0, 0), ((3, 24, 16), (-16, -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0x1ec6c4650c0ea311cb48900, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1221 : MoveTable := (.leaf (⟨6, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11, -12), (16,
    12, 21)), 0x93, 0x10665, 0x1ca820a188de43992c5b402, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1222 : MoveTable := (.node moves3Part1220 moves3Part1221)
/-- Generated certificate helper. -/
noncomputable def moves3Part1223 : MoveTable := (.leaf (⟨4, 6, (19, 0, 0),
    ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0, 0x168009448b4d02a4ec0b86f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1224 : MoveTable := (.leaf (⟨4, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (-24, -12, -11)), 0xb4,
    0x13948, 0x12a080ab64227411a610dee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1225 : MoveTable := (.node moves3Part1223 moves3Part1224)
/-- Generated certificate helper. -/
noncomputable def moves3Part1226 : MoveTable := (.node moves3Part1222 moves3Part1225)
/-- Generated certificate helper. -/
noncomputable def moves3Part1227 : MoveTable := (.node moves3Part1219 moves3Part1226)
/-- Generated certificate helper. -/
noncomputable def moves3Part1228 : MoveTable := (.leaf (⟨10, 11, (19, 0, 0),
    ((-3, 16, -24), (24, -12, -11), (16, 21, 12)), 0x78, 0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1229 : MoveTable := (.leaf (⟨3, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11), (-16, -21, 12)), 0x87, 0x13305,
    0x10c81d313380179544589a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1230 : MoveTable := (.node moves3Part1228 moves3Part1229)
/-- Generated certificate helper. -/
noncomputable def moves3Part1231 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11,
    -12), (16, -12, -21)), 0x6c, 0x13948, 0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1232 : MoveTable := (.leaf (⟨8, 11, (10, 0,
    0), ((3, -24, -16), (-24, -11, 12), (-16, 12, -21)), 0xc6, 0x19aa0, 0x1a941e2030a0f72c850a86c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1233 : MoveTable := (.node moves3Part1231 moves3Part1232)
/-- Generated certificate helper. -/
noncomputable def moves3Part1234 : MoveTable := (.node moves3Part1230 moves3Part1233)
/-- Generated certificate helper. -/
noncomputable def moves3Part1235 : MoveTable := (.leaf (⟨8, 15, (21, 0, 0), ((-11, 24, 12), (12,
    16, -21), (-24, -3,
    -16)), 0xb1, 0x466a, 0x28531b010dc7015648a4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1236 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((11, -24,
    12), (12, 16, 21), (-24, -3, 16)), 0x1b, 0x23151, 0x1e25b60a0048930cec895c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1237 : MoveTable := (.node moves3Part1235 moves3Part1236)
/-- Generated certificate helper. -/
noncomputable def moves3Part1238 : MoveTable := (.leaf (⟨11, 18, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (-12, 21, -16)), 0x4e, 0x2909c,
    0x14078d0b49e220b8c4641a5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1239 : MoveTable := (.leaf (⟨3, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16, 3),
    (-12, 21, 16)), 0xb1, 0xc615, 0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1240 : MoveTable := (.node moves3Part1238 moves3Part1239)
/-- Generated certificate helper. -/
noncomputable def moves3Part1241 : MoveTable := (.node moves3Part1237 moves3Part1240)
/-- Generated certificate helper. -/
noncomputable def moves3Part1242 : MoveTable := (.node moves3Part1234 moves3Part1241)
/-- Generated certificate helper. -/
noncomputable def moves3Part1243 : MoveTable := (.node moves3Part1227 moves3Part1242)
/-- Generated certificate helper. -/
noncomputable def moves3Part1244 : MoveTable := (.leaf (⟨2, 12, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (12, 21, 16)), 0x4e, 0xca83,
    0x6c809e573520218283c56a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1245 : MoveTable := (.leaf (⟨10, 15, (21, 0, 0), ((-11, -12, -24),
    (12, 21, -16),
    (-24, 16, 3)), 0x72, 0x20a99, 0x1011c0ec7284d2156033e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1246 : MoveTable := (.node moves3Part1244 moves3Part1245)
/-- Generated certificate helper. -/
noncomputable def moves3Part1247 : MoveTable := (.leaf (⟨11, 16, (21, 0,
    0), ((-11, -24, 12), (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8, 0x1e249020541ab61c66438b1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1248 : MoveTable := (.leaf (⟨9, 15, (8, 0, 0), ((11, 24, 12), (-12,
    16, -21), (24, -3, -16)), 0x4e, 0x454b,
    0x283b8628358a22ca079931, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1249 : MoveTable := (.node moves3Part1247 moves3Part1248)
/-- Generated certificate helper. -/
noncomputable def moves3Part1250 : MoveTable := (.node moves3Part1246 moves3Part1249)
/-- Generated certificate helper. -/
noncomputable def moves3Part1251 : MoveTable := (.leaf (⟨0, 24, (11, 0, 0), ((-21, 16, 12),
    (-12, -24, 11), (16, 3, 24)), 0xd2, 0x2b460, 0xa12298e03da9889633a0d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1252 : MoveTable := (.leaf (⟨4, 25,
    (11, 0, 0), ((-21, 16, -12), (-12, -24, -11), (-16, -3, 24)), 0x2d, 0x1c350,
    0x44595ed7010c0c06a31d31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1253 : MoveTable := (.node moves3Part1251 moves3Part1252)
/-- Generated certificate helper. -/
noncomputable def moves3Part1254 : MoveTable := (.leaf (⟨7, 25, (18, 0, 0), ((21, -12, -16), (12,
    -11,
    24), (16, 24, 3)), 0x93, 0x1c445, 0x44680ac5a1ee8282349a27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1255 : MoveTable := (.leaf (⟨8, 20, (18, 0, 0),
    ((21, -12, 16), (-16, -24, 3), (-12, 11, 24)), 0x63, 0x2909c, 0xe0121c56a58a7c4235c0c4,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1256 : MoveTable := (.node moves3Part1254 moves3Part1255)
/-- Generated certificate helper. -/
noncomputable def moves3Part1257 : MoveTable := (.node moves3Part1253 moves3Part1256)
/-- Generated certificate helper. -/
noncomputable def moves3Part1258 : MoveTable := (.node moves3Part1250 moves3Part1257)
/-- Generated certificate helper. -/
noncomputable def moves3Part1259 : MoveTable := (.leaf (⟨7, 23, (11, 0, 0), ((-21, -12, 16), (12,
    11, 24), (-16,
    24, -3)), 0x93, 0x2885a, 0xc24a1ae3a9630822c2920f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1260 : MoveTable := (.leaf (⟨4, 21, (11, 0, 0), ((-21,
    -12, -16), (16, -24, -3), (-12, -11, 24)), 0x63, 0x14a58, 0x66ad887902910dd02c4ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1261 : MoveTable := (.node moves3Part1259 moves3Part1260)
/-- Generated certificate helper. -/
noncomputable def moves3Part1262 : MoveTable := (.leaf (⟨6, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d,
    0x1d062, 0x256a40f6388a58e22820c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1263 : MoveTable := (.leaf (⟨2, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0xc2729034ada703031815e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1264 : MoveTable := (.node moves3Part1262 moves3Part1263)
/-- Generated certificate helper. -/
noncomputable def moves3Part1265 : MoveTable := (.node moves3Part1261 moves3Part1264)
/-- Generated certificate helper. -/
noncomputable def moves3Part1266 : MoveTable := (.leaf (⟨5, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0x2302080530c27525cd5a1ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1267 : MoveTable := (.leaf (⟨4, 29, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20), (0,
    -20, -21)), 0x27, 0x2508b, 0x211194e2090c06a5ca7b168, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1268 : MoveTable := (.node moves3Part1266 moves3Part1267)
/-- Generated certificate helper. -/
noncomputable def moves3Part1269 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1271 : MoveTable := (.node moves3Part1269 moves3Part1270)
/-- Generated certificate helper. -/
noncomputable def moves3Part1272 : MoveTable := (.node moves3Part1268 moves3Part1271)
/-- Generated certificate helper. -/
noncomputable def moves3Part1273 : MoveTable := (.node moves3Part1265 moves3Part1272)
/-- Generated certificate helper. -/
noncomputable def moves3Part1274 : MoveTable := (.node moves3Part1258 moves3Part1273)
/-- Generated certificate helper. -/
noncomputable def moves3Part1275 : MoveTable := (.node moves3Part1243 moves3Part1274)
/-- Generated certificate helper. -/
noncomputable def moves3Part1276 : MoveTable := (.node moves3Part1212 moves3Part1275)
/-- Generated certificate helper. -/
noncomputable def moves3Part1277 : MoveTable := (.node moves3Part1149 moves3Part1276)
/-- Generated certificate helper. -/
noncomputable def moves3Part1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x1cb0b4107a62c38864520a6, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1279 : MoveTable := (.leaf (⟨6, 1, (2, 0,
    0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x10d48e0152df1014c271187,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1280 : MoveTable := (.node moves3Part1278 moves3Part1279)
/-- Generated certificate helper. -/
noncomputable def moves3Part1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1a88292f1c42b018a2238ec,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1283 : MoveTable := (.node moves3Part1281 moves3Part1282)
/-- Generated certificate helper. -/
noncomputable def moves3Part1284 : MoveTable := (.node moves3Part1280 moves3Part1283)
/-- Generated certificate helper. -/
noncomputable def moves3Part1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1287 : MoveTable := (.node moves3Part1285 moves3Part1286)
/-- Generated certificate helper. -/
noncomputable def moves3Part1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1290 : MoveTable := (.node moves3Part1288 moves3Part1289)
/-- Generated certificate helper. -/
noncomputable def moves3Part1291 : MoveTable := (.node moves3Part1287 moves3Part1290)
/-- Generated certificate helper. -/
noncomputable def moves3Part1292 : MoveTable := (.node moves3Part1284 moves3Part1291)
/-- Generated certificate helper. -/
noncomputable def moves3Part1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1295 : MoveTable := (.node moves3Part1293 moves3Part1294)
/-- Generated certificate helper. -/
noncomputable def moves3Part1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1298 : MoveTable := (.node moves3Part1296 moves3Part1297)
/-- Generated certificate helper. -/
noncomputable def moves3Part1299 : MoveTable := (.node moves3Part1295 moves3Part1298)
/-- Generated certificate helper. -/
noncomputable def moves3Part1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1302 : MoveTable := (.node moves3Part1300 moves3Part1301)
/-- Generated certificate helper. -/
noncomputable def moves3Part1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1305 : MoveTable := (.node moves3Part1303 moves3Part1304)
/-- Generated certificate helper. -/
noncomputable def moves3Part1306 : MoveTable := (.node moves3Part1302 moves3Part1305)
/-- Generated certificate helper. -/
noncomputable def moves3Part1307 : MoveTable := (.node moves3Part1299 moves3Part1306)
/-- Generated certificate helper. -/
noncomputable def moves3Part1308 : MoveTable := (.node moves3Part1292 moves3Part1307)
/-- Generated certificate helper. -/
noncomputable def moves3Part1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1311 : MoveTable := (.node moves3Part1309 moves3Part1310)
/-- Generated certificate helper. -/
noncomputable def moves3Part1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1313 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1314 : MoveTable := (.node moves3Part1312 moves3Part1313)
/-- Generated certificate helper. -/
noncomputable def moves3Part1315 : MoveTable := (.node moves3Part1311 moves3Part1314)
/-- Generated certificate helper. -/
noncomputable def moves3Part1316 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1318 : MoveTable := (.node moves3Part1316 moves3Part1317)
/-- Generated certificate helper. -/
noncomputable def moves3Part1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1321 : MoveTable := (.node moves3Part1319 moves3Part1320)
/-- Generated certificate helper. -/
noncomputable def moves3Part1322 : MoveTable := (.node moves3Part1318 moves3Part1321)
/-- Generated certificate helper. -/
noncomputable def moves3Part1323 : MoveTable := (.node moves3Part1315 moves3Part1322)
/-- Generated certificate helper. -/
noncomputable def moves3Part1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1326 : MoveTable := (.node moves3Part1324 moves3Part1325)
/-- Generated certificate helper. -/
noncomputable def moves3Part1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1328 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1329 : MoveTable := (.node moves3Part1327 moves3Part1328)
/-- Generated certificate helper. -/
noncomputable def moves3Part1330 : MoveTable := (.node moves3Part1326 moves3Part1329)
/-- Generated certificate helper. -/
noncomputable def moves3Part1331 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1333 : MoveTable := (.node moves3Part1331 moves3Part1332)
/-- Generated certificate helper. -/
noncomputable def moves3Part1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1336 : MoveTable := (.node moves3Part1334 moves3Part1335)
/-- Generated certificate helper. -/
noncomputable def moves3Part1337 : MoveTable := (.node moves3Part1333 moves3Part1336)
/-- Generated certificate helper. -/
noncomputable def moves3Part1338 : MoveTable := (.node moves3Part1330 moves3Part1337)
/-- Generated certificate helper. -/
noncomputable def moves3Part1339 : MoveTable := (.node moves3Part1323 moves3Part1338)
/-- Generated certificate helper. -/
noncomputable def moves3Part1340 : MoveTable := (.node moves3Part1308 moves3Part1339)
/-- Generated certificate helper. -/
noncomputable def moves3Part1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1343 : MoveTable := (.node moves3Part1341 moves3Part1342)
/-- Generated certificate helper. -/
noncomputable def moves3Part1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0,
    0x8532182684e982a2b78c0e, 0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1345 : MoveTable := (.leaf (⟨10, 0, (3, 0,
    0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0xa4634c7424418454b1bdc0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1346 : MoveTable := (.node moves3Part1344 moves3Part1345)
/-- Generated certificate helper. -/
noncomputable def moves3Part1347 : MoveTable := (.node moves3Part1343 moves3Part1346)
/-- Generated certificate helper. -/
noncomputable def moves3Part1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x2110188111ca35392d42d8f,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec, 0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1350 : MoveTable := (.node moves3Part1348 moves3Part1349)
/-- Generated certificate helper. -/
noncomputable def moves3Part1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1353 : MoveTable := (.node moves3Part1351 moves3Part1352)
/-- Generated certificate helper. -/
noncomputable def moves3Part1354 : MoveTable := (.node moves3Part1350 moves3Part1353)
/-- Generated certificate helper. -/
noncomputable def moves3Part1355 : MoveTable := (.node moves3Part1347 moves3Part1354)
/-- Generated certificate helper. -/
noncomputable def moves3Part1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1358 : MoveTable := (.node moves3Part1356 moves3Part1357)
/-- Generated certificate helper. -/
noncomputable def moves3Part1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1361 : MoveTable := (.node moves3Part1359 moves3Part1360)
/-- Generated certificate helper. -/
noncomputable def moves3Part1362 : MoveTable := (.node moves3Part1358 moves3Part1361)
/-- Generated certificate helper. -/
noncomputable def moves3Part1363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1365 : MoveTable := (.node moves3Part1363 moves3Part1364)
/-- Generated certificate helper. -/
noncomputable def moves3Part1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1367 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1368 : MoveTable := (.node moves3Part1366 moves3Part1367)
/-- Generated certificate helper. -/
noncomputable def moves3Part1369 : MoveTable := (.node moves3Part1365 moves3Part1368)
/-- Generated certificate helper. -/
noncomputable def moves3Part1370 : MoveTable := (.node moves3Part1362 moves3Part1369)
/-- Generated certificate helper. -/
noncomputable def moves3Part1371 : MoveTable := (.node moves3Part1355 moves3Part1370)
/-- Generated certificate helper. -/
noncomputable def moves3Part1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1373 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1374 : MoveTable := (.node moves3Part1372 moves3Part1373)
/-- Generated certificate helper. -/
noncomputable def moves3Part1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1377 : MoveTable := (.node moves3Part1375 moves3Part1376)
/-- Generated certificate helper. -/
noncomputable def moves3Part1378 : MoveTable := (.node moves3Part1374 moves3Part1377)
/-- Generated certificate helper. -/
noncomputable def moves3Part1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1381 : MoveTable := (.node moves3Part1379 moves3Part1380)
/-- Generated certificate helper. -/
noncomputable def moves3Part1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1384 : MoveTable := (.node moves3Part1382 moves3Part1383)
/-- Generated certificate helper. -/
noncomputable def moves3Part1385 : MoveTable := (.node moves3Part1381 moves3Part1384)
/-- Generated certificate helper. -/
noncomputable def moves3Part1386 : MoveTable := (.node moves3Part1378 moves3Part1385)
/-- Generated certificate helper. -/
noncomputable def moves3Part1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1388 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1389 : MoveTable := (.node moves3Part1387 moves3Part1388)
/-- Generated certificate helper. -/
noncomputable def moves3Part1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1392 : MoveTable := (.node moves3Part1390 moves3Part1391)
/-- Generated certificate helper. -/
noncomputable def moves3Part1393 : MoveTable := (.node moves3Part1389 moves3Part1392)
/-- Generated certificate helper. -/
noncomputable def moves3Part1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1396 : MoveTable := (.node moves3Part1394 moves3Part1395)
/-- Generated certificate helper. -/
noncomputable def moves3Part1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1399 : MoveTable := (.node moves3Part1397 moves3Part1398)
/-- Generated certificate helper. -/
noncomputable def moves3Part1400 : MoveTable := (.node moves3Part1396 moves3Part1399)
/-- Generated certificate helper. -/
noncomputable def moves3Part1401 : MoveTable := (.node moves3Part1393 moves3Part1400)
/-- Generated certificate helper. -/
noncomputable def moves3Part1402 : MoveTable := (.node moves3Part1386 moves3Part1401)
/-- Generated certificate helper. -/
noncomputable def moves3Part1403 : MoveTable := (.node moves3Part1371 moves3Part1402)
/-- Generated certificate helper. -/
noncomputable def moves3Part1404 : MoveTable := (.node moves3Part1340 moves3Part1403)
/-- Generated certificate helper. -/
noncomputable def moves3Part1405 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b,
    0x11728, 0, 0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1406 : MoveTable := (.leaf (⟨7, 3, (9, 0, 0), ((-15, 0,
    -8), (8, 0, -15), (0, 17, 0)), 0x63, 0xa8c5, 0, 0x1ee4862c83502ed745d939455e6691d76c0c19⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1407 : MoveTable := (.node moves3Part1405 moves3Part1406)
/-- Generated certificate helper. -/
noncomputable def moves3Part1408 : MoveTable := (.leaf (⟨5, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x1ee121b064429a709b2eabdb2cf234eeac8078⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1409 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0x192838602adb3322d8ef3375129a49df10eea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1410 : MoveTable := (.node moves3Part1408 moves3Part1409)
/-- Generated certificate helper. -/
noncomputable def moves3Part1411 : MoveTable := (.node moves3Part1407 moves3Part1410)
/-- Generated certificate helper. -/
noncomputable def moves3Part1412 : MoveTable := (.leaf (⟨5, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x20dcf2888ca2d3ae4648cf52cf84b6b0b53bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1413 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (-12, -8, -9)), 0x72, 0x8ae2, 0, 0x43759540b0079e135845ab3234579257df33d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1414 : MoveTable := (.node moves3Part1412 moves3Part1413)
/-- Generated certificate helper. -/
noncomputable def moves3Part1415 : MoveTable := (.leaf (⟨9, 7, (1, 0, 0), ((1, -12, 12), (-12, 8,
    9), (-12, -9, -8)), 0x4e, 0x1754, 0,
    0x62505c0b1e8c4c26dc2eb1d3cd245ca4e6fb9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1416 : MoveTable := (.leaf (⟨11, 7, (16, 0, 0), ((-1, 12, 12), (12,
    -8,
    9), (12, 9, -8)), 0x1b, 0x86ac, 0, 0x430a80e3d994825b35e2357ea46ba085e7779⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1417 : MoveTable := (.node moves3Part1415 moves3Part1416)
/-- Generated certificate helper. -/
noncomputable def moves3Part1418 : MoveTable := (.node moves3Part1414 moves3Part1417)
/-- Generated certificate helper. -/
noncomputable def moves3Part1419 : MoveTable := (.node moves3Part1411 moves3Part1418)
/-- Generated certificate helper. -/
noncomputable def moves3Part1420 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1421 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, 12, -8), (-8,
    -12, -9), (12, 1, -12)), 0x9c, 0x13948, 0, 0x72790b8a6ab1b656eea4cd6227b0dcf00704a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1422 : MoveTable := (.node moves3Part1420 moves3Part1421)
/-- Generated certificate helper. -/
noncomputable def moves3Part1423 : MoveTable := (.leaf (⟨3, 14, (2, 0, 0), ((9, -8, -12), (12, 12,
    1), (-8, 9, -12)), 0x78, 0x1754, 0,
    0x30d612c6dcf99928fdacdcb5552895c30091d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1424 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0), ((-9, 8, -12), (-8, 9,
    12), (12, 12, -1)), 0x1e, 0x1a225, 0, 0x243d6224abe854b9b935babbee083b0331281c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1425 : MoveTable := (.node moves3Part1423 moves3Part1424)
/-- Generated certificate helper. -/
noncomputable def moves3Part1426 : MoveTable := (.node moves3Part1422 moves3Part1425)
/-- Generated certificate helper. -/
noncomputable def moves3Part1427 : MoveTable := (.leaf (⟨8, 12, (15, 0, 0), ((-9, -8, 12), (-8,
    -9, -12), (12, -12, 1)), 0xb4, 0x1ab01,
    0, 0x2432d1f52471a5f6c6cb5c99858744377e0142⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1428 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 8, 12), (8, 9,
    -12), (-12, 12, 1)), 0xe1, 0x13a21, 0, 0x72a16af89358eacd66e52e0ccec822fbe2802⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1429 : MoveTable := (.node moves3Part1427 moves3Part1428)
/-- Generated certificate helper. -/
noncomputable def moves3Part1430 : MoveTable := (.leaf (⟨3, 12, (15, 0, 0), ((-9, -12, 8), (-8,
    12, 9), (12, -1, 12)), 0x36, 0x1306c, 0,
    0x728d754c148f6993d72f3681ee1dcd0c50b80⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1431 : MoveTable := (.leaf (⟨10, 12, (2, 0, 0), ((9, 12, 8), (8, -12,
    9), (-12, 1, 12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1432 : MoveTable := (.node moves3Part1430 moves3Part1431)
/-- Generated certificate helper. -/
noncomputable def moves3Part1433 : MoveTable := (.node moves3Part1429 moves3Part1432)
/-- Generated certificate helper. -/
noncomputable def moves3Part1434 : MoveTable := (.node moves3Part1426 moves3Part1433)
/-- Generated certificate helper. -/
noncomputable def moves3Part1435 : MoveTable := (.node moves3Part1419 moves3Part1434)
/-- Generated certificate helper. -/
noncomputable def moves3Part1436 : MoveTable := (.leaf (⟨4, 16, (0, 9, 0), ((17, 0, 0), (0, -15,
    -8), (0, -8, 15)), 0x27,
    0x254c1, 0, 0x39d6e74e8d6d2452eb26367808736002f4a8a6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1437 : MoveTable := (.leaf (⟨4, 16, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, 15, -8)), 0x1b, 0x2c688, 0, 0x3bcd45b6cc9d5b911ba1d781b20113e60524c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1438 : MoveTable := (.node moves3Part1436 moves3Part1437)
/-- Generated certificate helper. -/
noncomputable def moves3Part1439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1440 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1441 : MoveTable := (.node moves3Part1439 moves3Part1440)
/-- Generated certificate helper. -/
noncomputable def moves3Part1442 : MoveTable := (.node moves3Part1438 moves3Part1441)
/-- Generated certificate helper. -/
noncomputable def moves3Part1443 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1445 : MoveTable := (.node moves3Part1443 moves3Part1444)
/-- Generated certificate helper. -/
noncomputable def moves3Part1446 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1448 : MoveTable := (.node moves3Part1446 moves3Part1447)
/-- Generated certificate helper. -/
noncomputable def moves3Part1449 : MoveTable := (.node moves3Part1445 moves3Part1448)
/-- Generated certificate helper. -/
noncomputable def moves3Part1450 : MoveTable := (.node moves3Part1442 moves3Part1449)
/-- Generated certificate helper. -/
noncomputable def moves3Part1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1453 : MoveTable := (.node moves3Part1451 moves3Part1452)
/-- Generated certificate helper. -/
noncomputable def moves3Part1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1455 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1456 : MoveTable := (.node moves3Part1454 moves3Part1455)
/-- Generated certificate helper. -/
noncomputable def moves3Part1457 : MoveTable := (.node moves3Part1453 moves3Part1456)
/-- Generated certificate helper. -/
noncomputable def moves3Part1458 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1460 : MoveTable := (.node moves3Part1458 moves3Part1459)
/-- Generated certificate helper. -/
noncomputable def moves3Part1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1463 : MoveTable := (.node moves3Part1461 moves3Part1462)
/-- Generated certificate helper. -/
noncomputable def moves3Part1464 : MoveTable := (.node moves3Part1460 moves3Part1463)
/-- Generated certificate helper. -/
noncomputable def moves3Part1465 : MoveTable := (.node moves3Part1457 moves3Part1464)
/-- Generated certificate helper. -/
noncomputable def moves3Part1466 : MoveTable := (.node moves3Part1450 moves3Part1465)
/-- Generated certificate helper. -/
noncomputable def moves3Part1467 : MoveTable := (.node moves3Part1435 moves3Part1466)
/-- Generated certificate helper. -/
noncomputable def moves3Part1468 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((21, 20, 0),
    (-20, 21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1469 : MoveTable := (.leaf (⟨7, 3, (18,
    0, 0), ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x1cf49970545070b04d20c05,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1470 : MoveTable := (.node moves3Part1468 moves3Part1469)
/-- Generated certificate helper. -/
noncomputable def moves3Part1471 : MoveTable := (.leaf (⟨5, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x1cf3a22a82cc96898128064, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1472 : MoveTable := (.leaf (⟨5, 2, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29),
    (20, 21, 0)), 0x78, 0x2c2c2, 0x1ab844e55310e7a46009882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1473 : MoveTable := (.node moves3Part1471 moves3Part1472)
/-- Generated certificate helper. -/
noncomputable def moves3Part1474 : MoveTable := (.node moves3Part1470 moves3Part1473)
/-- Generated certificate helper. -/
noncomputable def moves3Part1475 : MoveTable := (.leaf (⟨5, 6,
    (19, 0, 0), ((-3, -24, -16), (-16, -12, 21), (-24, 11, -12)), 0x9c, 0xb544,
    0x10b544061408d29d2c705e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1476 : MoveTable := (.leaf (⟨11, 6, (10, 0, 0), ((3, 24, -16), (16,
    12, 21), (24,
    -11, -12)), 0x63, 0x1942c, 0x1688a8c0809a43958973c23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1477 : MoveTable := (.node moves3Part1475 moves3Part1476)
/-- Generated certificate helper. -/
noncomputable def moves3Part1478 : MoveTable := (.leaf (⟨5, 4, (19, 0, 0),
    ((-3, -16, -24), (-24, -12, 11), (-16, 21, -12)), 0x78, 0x108e9, 0x1ca08d0483cb1330e902c4d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1479 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (-24, -12, -11)), 0xb4,
    0x13948, 0x12a080ab64227411a610dee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1480 : MoveTable := (.node moves3Part1478 moves3Part1479)
/-- Generated certificate helper. -/
noncomputable def moves3Part1481 : MoveTable := (.node moves3Part1477 moves3Part1480)
/-- Generated certificate helper. -/
noncomputable def moves3Part1482 : MoveTable := (.node moves3Part1474 moves3Part1481)
/-- Generated certificate helper. -/
noncomputable def moves3Part1483 : MoveTable := (.leaf (⟨11, 4, (10, 0, 0),
    ((3, -16, 24), (24, -12, -11), (16, 21, 12)), 0x87, 0x22ec, 0x14e2c60f410233a4cc6ac40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1484 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 16, 24), (-16,
    -21, 12), (24, -12, 11)), 0x4b, 0x1a14c,
    0x14989d902ac206990470de2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1485 : MoveTable := (.node moves3Part1483 moves3Part1484)
/-- Generated certificate helper. -/
noncomputable def moves3Part1486 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, -24, 16), (16,
    -12,
    -21), (-24, -11, -12)), 0x9c, 0x1ab01, 0x1492b03101d7043486189cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1487 : MoveTable := (.leaf (⟨2, 7, (19, 0,
    0), ((-3, 24, 16), (-16, 12, -21), (24, 11, -12)), 0x63, 0x13a21, 0x12a616213820b6a0c41b84f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1488 : MoveTable := (.node moves3Part1486 moves3Part1487)
/-- Generated certificate helper. -/
noncomputable def moves3Part1489 : MoveTable := (.node moves3Part1485 moves3Part1488)
/-- Generated certificate helper. -/
noncomputable def moves3Part1490 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (12, 16, -21)),
    0x27, 0x1422b, 0xb4a1d01854611de58b48c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1491 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16, -21), (-24, -3, 16)), 0xb1, 0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1492 : MoveTable := (.node moves3Part1490 moves3Part1491)
/-- Generated certificate helper. -/
noncomputable def moves3Part1493 : MoveTable := (.leaf (⟨2,
    19, (8, 0, 0), ((11, -12, -24), (24, 16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x16070d2a41a0113ce56c584, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1494 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, 12, -24), (-12,
    21, 16),
    (24, 16, -3)), 0xd8, 0x1c445, 0x4f0a92d22c1060ce672225, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1495 : MoveTable := (.node moves3Part1493 moves3Part1494)
/-- Generated certificate helper. -/
noncomputable def moves3Part1496 : MoveTable := (.node moves3Part1492 moves3Part1495)
/-- Generated certificate helper. -/
noncomputable def moves3Part1497 : MoveTable := (.node moves3Part1489 moves3Part1496)
/-- Generated certificate helper. -/
noncomputable def moves3Part1498 : MoveTable := (.node moves3Part1482 moves3Part1497)
/-- Generated certificate helper. -/
noncomputable def moves3Part1499 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, 12, -24), (-12,
    -21, -16), (-24, 16, -3)), 0x8d, 0x58ca,
    0x4988da65bd812140a3c1c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1500 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -12, -24),
    (-24, 16, 3),
    (-12, -21, 16)), 0xe4, 0x22ac8, 0x1600c0c85246e29de22322d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1501 : MoveTable := (.node moves3Part1499 moves3Part1500)
/-- Generated certificate helper. -/
noncomputable def moves3Part1502 : MoveTable := (.leaf (⟨9, 16, (21,
    0, 0), ((-11, -24, 12), (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8,
    0x1e249020541ab61c66438b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1503 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (-12, 16, -21)), 0xd8, 0x14741, 0xb32823839092bce2611b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1504 : MoveTable := (.node moves3Part1502 moves3Part1503)
/-- Generated certificate helper. -/
noncomputable def moves3Part1505 : MoveTable := (.node moves3Part1501 moves3Part1504)
/-- Generated certificate helper. -/
noncomputable def moves3Part1506 : MoveTable := (.leaf (⟨7, 24,
    (11, 0, 0), ((-21, 16, 12), (-12, -24, 11), (16, 3, 24)), 0xd2, 0x2b460,
    0xa12298e03da9889633a0d0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1507 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21, 16, -12), (-16,
    -3, 24),
    (-12, -24, -11)), 0x1e, 0x15119, 0x64719af585490444829d90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1508 : MoveTable := (.node moves3Part1506 moves3Part1507)
/-- Generated certificate helper. -/
noncomputable def moves3Part1509 : MoveTable := (.leaf (⟨7, 24, (11,
    0, 0), ((-21, 12, 16), (-12, 11, -24), (16, 24, 3)), 0xc6, 0x1d284, 0x256008d525cf8ac4341e06,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1510 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, -12, 16), (12,
    -11, -24), (-16, -24, 3)), 0x39,
    0x2b214, 0xa1031a44a9ee5c462440e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1511 : MoveTable := (.node moves3Part1509 moves3Part1510)
/-- Generated certificate helper. -/
noncomputable def moves3Part1512 : MoveTable := (.node moves3Part1508 moves3Part1511)
/-- Generated certificate helper. -/
noncomputable def moves3Part1513 : MoveTable := (.node moves3Part1505 moves3Part1512)
/-- Generated certificate helper. -/
noncomputable def moves3Part1514 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0),
    ((-21, -12, 16), (-16, 24, -3), (-12, -11, -24)), 0x36, 0x2a80b, 0x836adca325e100a283960c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1515 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12, 11, -24)), 0xc9, 0x15843,
    0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1516 : MoveTable := (.node moves3Part1514 moves3Part1515)
/-- Generated certificate helper. -/
noncomputable def moves3Part1517 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24,
    -11), (-16, 3, -24)), 0x2d, 0x1d062, 0x256a40f6388a58e22820c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1518 : MoveTable := (.leaf (⟨9, 27, (18, 0,
    0), ((21, 16, 12), (16, -3, -24), (12, -24, 11)), 0xe1, 0x2a318, 0x83525616bdc61201181d85,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1519 : MoveTable := (.node moves3Part1517 moves3Part1518)
/-- Generated certificate helper. -/
noncomputable def moves3Part1520 : MoveTable := (.node moves3Part1516 moves3Part1519)
/-- Generated certificate helper. -/
noncomputable def moves3Part1521 : MoveTable := (.leaf (⟨4, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    20), (0, 20, -21)),
    0xd8, 0x2508b, 0x21120c26288074316f729a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1522 : MoveTable := (.leaf (⟨4, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, 21), (0, -21, 20)), 0xe4, 0x2c419, 0x2300948019cc242d8f5392d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1523 : MoveTable := (.node moves3Part1521 moves3Part1522)
/-- Generated certificate helper. -/
noncomputable def moves3Part1524 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1526 : MoveTable := (.node moves3Part1524 moves3Part1525)
/-- Generated certificate helper. -/
noncomputable def moves3Part1527 : MoveTable := (.node moves3Part1523 moves3Part1526)
/-- Generated certificate helper. -/
noncomputable def moves3Part1528 : MoveTable := (.node moves3Part1520 moves3Part1527)
/-- Generated certificate helper. -/
noncomputable def moves3Part1529 : MoveTable := (.node moves3Part1513 moves3Part1528)
/-- Generated certificate helper. -/
noncomputable def moves3Part1530 : MoveTable := (.node moves3Part1498 moves3Part1529)
/-- Generated certificate helper. -/
noncomputable def moves3Part1531 : MoveTable := (.node moves3Part1467 moves3Part1530)
/-- Generated certificate helper. -/
noncomputable def moves3Part1532 : MoveTable := (.node moves3Part1404 moves3Part1531)
/-- Generated certificate helper. -/
noncomputable def moves3Part1533 : MoveTable := (.node moves3Part1277 moves3Part1532)
/-- Generated certificate helper. -/
noncomputable def moves3Part1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x1891a05152e0e200277b4a6, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1535 : MoveTable := (.leaf (⟨5, 2, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1536 : MoveTable := (.node moves3Part1534 moves3Part1535)
/-- Generated certificate helper. -/
noncomputable def moves3Part1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2),
    (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x12c8394b1446809c80334af,
    0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1, -2)), 0, 0xbb10, 0x1ea6c10e8818228c263912b,
    0x37657113eb1d196615a02e2d17033982b491af⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1539 : MoveTable := (.node moves3Part1537 moves3Part1538)
/-- Generated certificate helper. -/
noncomputable def moves3Part1540 : MoveTable := (.node moves3Part1536 moves3Part1539)
/-- Generated certificate helper. -/
noncomputable def moves3Part1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1543 : MoveTable := (.node moves3Part1541 moves3Part1542)
/-- Generated certificate helper. -/
noncomputable def moves3Part1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1546 : MoveTable := (.node moves3Part1544 moves3Part1545)
/-- Generated certificate helper. -/
noncomputable def moves3Part1547 : MoveTable := (.node moves3Part1543 moves3Part1546)
/-- Generated certificate helper. -/
noncomputable def moves3Part1548 : MoveTable := (.node moves3Part1540 moves3Part1547)
/-- Generated certificate helper. -/
noncomputable def moves3Part1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1551 : MoveTable := (.node moves3Part1549 moves3Part1550)
/-- Generated certificate helper. -/
noncomputable def moves3Part1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1554 : MoveTable := (.node moves3Part1552 moves3Part1553)
/-- Generated certificate helper. -/
noncomputable def moves3Part1555 : MoveTable := (.node moves3Part1551 moves3Part1554)
/-- Generated certificate helper. -/
noncomputable def moves3Part1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1558 : MoveTable := (.node moves3Part1556 moves3Part1557)
/-- Generated certificate helper. -/
noncomputable def moves3Part1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1561 : MoveTable := (.node moves3Part1559 moves3Part1560)
/-- Generated certificate helper. -/
noncomputable def moves3Part1562 : MoveTable := (.node moves3Part1558 moves3Part1561)
/-- Generated certificate helper. -/
noncomputable def moves3Part1563 : MoveTable := (.node moves3Part1555 moves3Part1562)
/-- Generated certificate helper. -/
noncomputable def moves3Part1564 : MoveTable := (.node moves3Part1548 moves3Part1563)
/-- Generated certificate helper. -/
noncomputable def moves3Part1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1567 : MoveTable := (.node moves3Part1565 moves3Part1566)
/-- Generated certificate helper. -/
noncomputable def moves3Part1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1569 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1570 : MoveTable := (.node moves3Part1568 moves3Part1569)
/-- Generated certificate helper. -/
noncomputable def moves3Part1571 : MoveTable := (.node moves3Part1567 moves3Part1570)
/-- Generated certificate helper. -/
noncomputable def moves3Part1572 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1574 : MoveTable := (.node moves3Part1572 moves3Part1573)
/-- Generated certificate helper. -/
noncomputable def moves3Part1575 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1577 : MoveTable := (.node moves3Part1575 moves3Part1576)
/-- Generated certificate helper. -/
noncomputable def moves3Part1578 : MoveTable := (.node moves3Part1574 moves3Part1577)
/-- Generated certificate helper. -/
noncomputable def moves3Part1579 : MoveTable := (.node moves3Part1571 moves3Part1578)
/-- Generated certificate helper. -/
noncomputable def moves3Part1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1582 : MoveTable := (.node moves3Part1580 moves3Part1581)
/-- Generated certificate helper. -/
noncomputable def moves3Part1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1584 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1585 : MoveTable := (.node moves3Part1583 moves3Part1584)
/-- Generated certificate helper. -/
noncomputable def moves3Part1586 : MoveTable := (.node moves3Part1582 moves3Part1585)
/-- Generated certificate helper. -/
noncomputable def moves3Part1587 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1589 : MoveTable := (.node moves3Part1587 moves3Part1588)
/-- Generated certificate helper. -/
noncomputable def moves3Part1590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1592 : MoveTable := (.node moves3Part1590 moves3Part1591)
/-- Generated certificate helper. -/
noncomputable def moves3Part1593 : MoveTable := (.node moves3Part1589 moves3Part1592)
/-- Generated certificate helper. -/
noncomputable def moves3Part1594 : MoveTable := (.node moves3Part1586 moves3Part1593)
/-- Generated certificate helper. -/
noncomputable def moves3Part1595 : MoveTable := (.node moves3Part1579 moves3Part1594)
/-- Generated certificate helper. -/
noncomputable def moves3Part1596 : MoveTable := (.node moves3Part1564 moves3Part1595)
/-- Generated certificate helper. -/
noncomputable def moves3Part1597 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0, -3)), 0x93, 0, 0xa76980e1a1647c5305082c,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1599 : MoveTable := (.node moves3Part1597 moves3Part1598)
/-- Generated certificate helper. -/
noncomputable def moves3Part1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0,
    -5, 0), (4, 0, 3)), 0x93, 0, 0x862a923780ec8a20e6882b,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0xa7720c46ac038c1e90a982, 0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1602 : MoveTable := (.node moves3Part1600 moves3Part1601)
/-- Generated certificate helper. -/
noncomputable def moves3Part1603 : MoveTable := (.node moves3Part1599 moves3Part1602)
/-- Generated certificate helper. -/
noncomputable def moves3Part1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x230118e3010a17b1686a5ca, 0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1605 : MoveTable := (.leaf (⟨7, 5, (0, 3,
    0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1606 : MoveTable := (.node moves3Part1604 moves3Part1605)
/-- Generated certificate helper. -/
noncomputable def moves3Part1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1609 : MoveTable := (.node moves3Part1607 moves3Part1608)
/-- Generated certificate helper. -/
noncomputable def moves3Part1610 : MoveTable := (.node moves3Part1606 moves3Part1609)
/-- Generated certificate helper. -/
noncomputable def moves3Part1611 : MoveTable := (.node moves3Part1603 moves3Part1610)
/-- Generated certificate helper. -/
noncomputable def moves3Part1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1614 : MoveTable := (.node moves3Part1612 moves3Part1613)
/-- Generated certificate helper. -/
noncomputable def moves3Part1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1617 : MoveTable := (.node moves3Part1615 moves3Part1616)
/-- Generated certificate helper. -/
noncomputable def moves3Part1618 : MoveTable := (.node moves3Part1614 moves3Part1617)
/-- Generated certificate helper. -/
noncomputable def moves3Part1619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1621 : MoveTable := (.node moves3Part1619 moves3Part1620)
/-- Generated certificate helper. -/
noncomputable def moves3Part1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1624 : MoveTable := (.node moves3Part1622 moves3Part1623)
/-- Generated certificate helper. -/
noncomputable def moves3Part1625 : MoveTable := (.node moves3Part1621 moves3Part1624)
/-- Generated certificate helper. -/
noncomputable def moves3Part1626 : MoveTable := (.node moves3Part1618 moves3Part1625)
/-- Generated certificate helper. -/
noncomputable def moves3Part1627 : MoveTable := (.node moves3Part1611 moves3Part1626)
/-- Generated certificate helper. -/
noncomputable def moves3Part1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1630 : MoveTable := (.node moves3Part1628 moves3Part1629)
/-- Generated certificate helper. -/
noncomputable def moves3Part1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1633 : MoveTable := (.node moves3Part1631 moves3Part1632)
/-- Generated certificate helper. -/
noncomputable def moves3Part1634 : MoveTable := (.node moves3Part1630 moves3Part1633)
/-- Generated certificate helper. -/
noncomputable def moves3Part1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1636 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1637 : MoveTable := (.node moves3Part1635 moves3Part1636)
/-- Generated certificate helper. -/
noncomputable def moves3Part1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1640 : MoveTable := (.node moves3Part1638 moves3Part1639)
/-- Generated certificate helper. -/
noncomputable def moves3Part1641 : MoveTable := (.node moves3Part1637 moves3Part1640)
/-- Generated certificate helper. -/
noncomputable def moves3Part1642 : MoveTable := (.node moves3Part1634 moves3Part1641)
/-- Generated certificate helper. -/
noncomputable def moves3Part1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1645 : MoveTable := (.node moves3Part1643 moves3Part1644)
/-- Generated certificate helper. -/
noncomputable def moves3Part1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1648 : MoveTable := (.node moves3Part1646 moves3Part1647)
/-- Generated certificate helper. -/
noncomputable def moves3Part1649 : MoveTable := (.node moves3Part1645 moves3Part1648)
/-- Generated certificate helper. -/
noncomputable def moves3Part1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1651 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1652 : MoveTable := (.node moves3Part1650 moves3Part1651)
/-- Generated certificate helper. -/
noncomputable def moves3Part1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1655 : MoveTable := (.node moves3Part1653 moves3Part1654)
/-- Generated certificate helper. -/
noncomputable def moves3Part1656 : MoveTable := (.node moves3Part1652 moves3Part1655)
/-- Generated certificate helper. -/
noncomputable def moves3Part1657 : MoveTable := (.node moves3Part1649 moves3Part1656)
/-- Generated certificate helper. -/
noncomputable def moves3Part1658 : MoveTable := (.node moves3Part1642 moves3Part1657)
/-- Generated certificate helper. -/
noncomputable def moves3Part1659 : MoveTable := (.node moves3Part1627 moves3Part1658)
/-- Generated certificate helper. -/
noncomputable def moves3Part1660 : MoveTable := (.node moves3Part1596 moves3Part1659)
/-- Generated certificate helper. -/
noncomputable def moves3Part1661 : MoveTable := (.leaf (⟨4, 1, (8,
    0, 0), ((15, 8, 0), (0, 0, 17), (8, -15, 0)), 0x78, 0x3362, 0,
    0x26d6488a1822fc5b9dbe4e974106aed650ea82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1662 : MoveTable := (.leaf (⟨8, 1, (9, 0, 0), ((-15, 0, -8), (0, -17,
    0), (-8, 0, 15)), 0x6c, 0x18a54, 0, 0x1b320d9193d40e5f07b27b9455cb814dbd0454⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1663 : MoveTable := (.node moves3Part1661 moves3Part1662)
/-- Generated certificate helper. -/
noncomputable def moves3Part1664 : MoveTable := (.leaf (⟨6, 2, (9, 0, 0), ((-15, 0, 8), (0, -17,
    0), (8, 0, 15)), 0xc6, 0x3855, 0,
    0x24c1960d74c0bb74d945f1ca254f24747d8455⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1665 : MoveTable := (.leaf (⟨4, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8, 15, 0)), 0x87, 0x18561, 0, 0x1b38bc60229923a6f9e7716596bb419d016a81⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1666 : MoveTable := (.node moves3Part1664 moves3Part1665)
/-- Generated certificate helper. -/
noncomputable def moves3Part1667 : MoveTable := (.node moves3Part1663 moves3Part1666)
/-- Generated certificate helper. -/
noncomputable def moves3Part1668 : MoveTable := (.leaf (⟨6, 6, (16, 0, 0), ((-1, -12, -12), (12,
    -9, 8), (-12, -8, 9)), 0x8d, 0x2959,
    0, 0x61bbeab688c0cca888454c49c9b2bad3d63bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1669 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, 12, -12), (12,
    -9, -8), (12, 8, 9)), 0x8d, 0x13a21, 0, 0x208e4bb14c6865cda7ba4449eaa82db8a72dd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1670 : MoveTable := (.node moves3Part1668 moves3Part1669)
/-- Generated certificate helper. -/
noncomputable def moves3Part1671 : MoveTable := (.leaf (⟨6, 4, (16, 0, 0), ((-1, 12, -12), (-12,
    -9, -8), (-12, 8, 9)), 0x72, 0x13305, 0,
    0x2040e62d9731249cfd1aecc3570554e9edb94⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1672 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1673 : MoveTable := (.node moves3Part1671 moves3Part1672)
/-- Generated certificate helper. -/
noncomputable def moves3Part1674 : MoveTable := (.node moves3Part1670 moves3Part1673)
/-- Generated certificate helper. -/
noncomputable def moves3Part1675 : MoveTable := (.node moves3Part1667 moves3Part1674)
/-- Generated certificate helper. -/
noncomputable def moves3Part1676 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (-12, -1, -12)), 0xc9,
    0x2a63, 0, 0x180546cba69fbbe2053f26834aadc85c918ba4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1677 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, -12,
    8), (-8, -12, -9), (12, 1, -12)), 0x63, 0x8953, 0, 0xd82d57dd74ecd891e993299d941610f1f025⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1678 : MoveTable := (.node moves3Part1676 moves3Part1677)
/-- Generated certificate helper. -/
noncomputable def moves3Part1679 : MoveTable := (.leaf (⟨7, 15, (15, 0, 0), ((-9, 8, 12), (-12,
    -12, -1), (-8, 9, -12)), 0x2d, 0x270d,
    0, 0x51de50d658d8916aed28fdbd173811e30053c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1680 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12, 12, -1)), 0x4b, 0x1942c, 0, 0x263de605a3aa443d983df8ab6a29334520ac1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1681 : MoveTable := (.node moves3Part1679 moves3Part1680)
/-- Generated certificate helper. -/
noncomputable def moves3Part1682 : MoveTable := (.node moves3Part1678 moves3Part1681)
/-- Generated certificate helper. -/
noncomputable def moves3Part1683 : MoveTable := (.leaf (⟨7, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2,
    0x10b0b, 0, 0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1684 : MoveTable := (.leaf (⟨3, 13, (2, 0, 0), ((9, 8,
    12), (8, 9, -12), (12, -12, -1)), 0xb4, 0xb82a, 0, 0x73a928e81779e28f76610f148cd8a6daeac01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1685 : MoveTable := (.node moves3Part1683 moves3Part1684)
/-- Generated certificate helper. -/
noncomputable def moves3Part1686 : MoveTable := (.leaf (⟨11, 10, (2, 0, 0), ((9, 12, -8), (-8, 12,
    9), (-12, 1, -12)), 0x9c, 0x10665,
    0, 0xc7ee9ab2d519a0fc816f872721ab4d220ba3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1687 : MoveTable := (.leaf (⟨8, 11, (2, 0, 0), ((9, 12, 8), (-8, 12,
    -9), (12, -1, -12)), 0x36, 0x1754, 0, 0x1a0d3b7555e0b4cba62473643c58652672f023⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1688 : MoveTable := (.node moves3Part1686 moves3Part1687)
/-- Generated certificate helper. -/
noncomputable def moves3Part1689 : MoveTable := (.node moves3Part1685 moves3Part1688)
/-- Generated certificate helper. -/
noncomputable def moves3Part1690 : MoveTable := (.node moves3Part1682 moves3Part1689)
/-- Generated certificate helper. -/
noncomputable def moves3Part1691 : MoveTable := (.node moves3Part1675 moves3Part1690)
/-- Generated certificate helper. -/
noncomputable def moves3Part1692 : MoveTable := (.leaf (⟨7, 17, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, 15, 8)), 0xe4,
    0x2c053, 0, 0x3bc7d31365f70566a64eac59002e8886d220eb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1693 : MoveTable := (.leaf (⟨7, 17, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0, 0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1694 : MoveTable := (.node moves3Part1692 moves3Part1693)
/-- Generated certificate helper. -/
noncomputable def moves3Part1695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1696 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1697 : MoveTable := (.node moves3Part1695 moves3Part1696)
/-- Generated certificate helper. -/
noncomputable def moves3Part1698 : MoveTable := (.node moves3Part1694 moves3Part1697)
/-- Generated certificate helper. -/
noncomputable def moves3Part1699 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1701 : MoveTable := (.node moves3Part1699 moves3Part1700)
/-- Generated certificate helper. -/
noncomputable def moves3Part1702 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1704 : MoveTable := (.node moves3Part1702 moves3Part1703)
/-- Generated certificate helper. -/
noncomputable def moves3Part1705 : MoveTable := (.node moves3Part1701 moves3Part1704)
/-- Generated certificate helper. -/
noncomputable def moves3Part1706 : MoveTable := (.node moves3Part1698 moves3Part1705)
/-- Generated certificate helper. -/
noncomputable def moves3Part1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1709 : MoveTable := (.node moves3Part1707 moves3Part1708)
/-- Generated certificate helper. -/
noncomputable def moves3Part1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1712 : MoveTable := (.node moves3Part1710 moves3Part1711)
/-- Generated certificate helper. -/
noncomputable def moves3Part1713 : MoveTable := (.node moves3Part1709 moves3Part1712)
/-- Generated certificate helper. -/
noncomputable def moves3Part1714 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1716 : MoveTable := (.node moves3Part1714 moves3Part1715)
/-- Generated certificate helper. -/
noncomputable def moves3Part1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1719 : MoveTable := (.node moves3Part1717 moves3Part1718)
/-- Generated certificate helper. -/
noncomputable def moves3Part1720 : MoveTable := (.node moves3Part1716 moves3Part1719)
/-- Generated certificate helper. -/
noncomputable def moves3Part1721 : MoveTable := (.node moves3Part1713 moves3Part1720)
/-- Generated certificate helper. -/
noncomputable def moves3Part1722 : MoveTable := (.node moves3Part1706 moves3Part1721)
/-- Generated certificate helper. -/
noncomputable def moves3Part1723 : MoveTable := (.node moves3Part1691 moves3Part1722)
/-- Generated certificate helper. -/
noncomputable def moves3Part1724 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, -20, 0),
    (0, 0, 29), (-20, 21, 0)), 0xd2, 0x2c2c2, 0x14c4bd6d31230181c809ca2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1725 : MoveTable := (.leaf (⟨8, 1, (18,
    0, 0), ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x18a599317c1a41b80838445,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1726 : MoveTable := (.node moves3Part1724 moves3Part1725)
/-- Generated certificate helper. -/
noncomputable def moves3Part1727 : MoveTable := (.leaf (⟨6, 2, (18, 0, 0), ((21, 0, -20), (0, -29,
    0), (-20, 0, -21)), 0x6c,
    0x25650, 0x16d3aa088b8ac78d2030444, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1728 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29),
    (-20, -21, 0)), 0x2d, 0x254c1, 0x18a8c0c45b52f7206011ca1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1729 : MoveTable := (.node moves3Part1727 moves3Part1728)
/-- Generated certificate helper. -/
noncomputable def moves3Part1730 : MoveTable := (.node moves3Part1726 moves3Part1729)
/-- Generated certificate helper. -/
noncomputable def moves3Part1731 : MoveTable := (.leaf (⟨4, 5,
    (10, 0, 0), ((3, 24, 16), (24, -11, 12), (-16, -12, 21)), 0x39, 0x1754,
    0x16f4c4441c0ae399a850181, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1732 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12, 21), (-24,
    11, 12)), 0xc9, 0x14e5, 0x1ae830838896629d4f42420, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1733 : MoveTable := (.node moves3Part1731 moves3Part1732)
/-- Generated certificate helper. -/
noncomputable def moves3Part1734 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0),
    ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2, 0x1eb10d258b8903b4c80282c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1735 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (24, 12, 11)), 0xe1, 0xbb10,
    0x10b1008a6c6064958708dcf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1736 : MoveTable := (.node moves3Part1734 moves3Part1735)
/-- Generated certificate helper. -/
noncomputable def moves3Part1737 : MoveTable := (.node moves3Part1733 moves3Part1736)
/-- Generated certificate helper. -/
noncomputable def moves3Part1738 : MoveTable := (.node moves3Part1730 moves3Part1737)
/-- Generated certificate helper. -/
noncomputable def moves3Part1739 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0), ((3, -16,
    24), (24, -12, -11), (-16, -21, -12)), 0xd2, 0x14e5, 0x16f2422e49443320ed62820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1740 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12), (24, -12, 11)), 0x1e, 0x19115,
    0x168819b12284061d2578dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1741 : MoveTable := (.node moves3Part1739 moves3Part1740)
/-- Generated certificate helper. -/
noncomputable def moves3Part1742 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, -24, 16), (24, 11,
    12), (-16, 12, 21)), 0x93, 0x8953, 0x1eb2b870111316a0e60818a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1743 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0),
    ((-3, 24, 16), (16, -12, 21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1744 : MoveTable := (.node moves3Part1742 moves3Part1743)
/-- Generated certificate helper. -/
noncomputable def moves3Part1745 : MoveTable := (.node moves3Part1741 moves3Part1744)
/-- Generated certificate helper. -/
noncomputable def moves3Part1746 : MoveTable := (.leaf (⟨6, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)), 0x72,
    0xd423, 0xa425f118967099c4830ad, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1747 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, 24, -12), (-24,
    -3,
    16), (12, 16, 21)), 0xd8, 0x29503, 0x1404a22f10ceb3048e8158d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1748 : MoveTable := (.node moves3Part1746 moves3Part1747)
/-- Generated certificate helper. -/
noncomputable def moves3Part1749 : MoveTable := (.leaf (⟨10, 17,
    (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (-24, -16, -3)), 0x27, 0x2b214,
    0x1c158988516201b4e67c124, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1750 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, -12, 24), (24,
    16, -3),
    (-12, 21, 16)), 0x1b, 0xd0d4, 0xa1bd683a4517048663605, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1751 : MoveTable := (.node moves3Part1749 moves3Part1750)
/-- Generated certificate helper. -/
noncomputable def moves3Part1752 : MoveTable := (.node moves3Part1748 moves3Part1751)
/-- Generated certificate helper. -/
noncomputable def moves3Part1753 : MoveTable := (.node moves3Part1745 moves3Part1752)
/-- Generated certificate helper. -/
noncomputable def moves3Part1754 : MoveTable := (.node moves3Part1738 moves3Part1753)
/-- Generated certificate helper. -/
noncomputable def moves3Part1755 : MoveTable := (.leaf (⟨10, 17, (21, 0, 0), ((-11, -12, 24),
    (-12, -21, -16), (-24, 16, -3)), 0x72, 0x1d811,
    0x2e88145621623986d2412f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1756 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, 12, 24), (24,
    -16, -3), (-12,
    -21, 16)), 0xb1, 0x298d0, 0x140144e95a06f219c12b60c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1757 : MoveTable := (.node moves3Part1755 moves3Part1756)
/-- Generated certificate helper. -/
noncomputable def moves3Part1758 : MoveTable := (.leaf (⟨6, 12, (8, 0, 0),
    ((11, 24, -12), (-24, 3, -16), (-12, 16, 21)), 0x8d, 0x210ea, 0x183694024c1cf418245a8f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1759 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (12, -16, 21)), 0x8d, 0xd702,
    0xa3ac438bd28238c169590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1760 : MoveTable := (.node moves3Part1758 moves3Part1759)
/-- Generated certificate helper. -/
noncomputable def moves3Part1761 : MoveTable := (.node moves3Part1757 moves3Part1760)
/-- Generated certificate helper. -/
noncomputable def moves3Part1762 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, -16, -12),
    (12, 24, -11), (16, 3, 24)), 0x87, 0x232a8, 0x822adaf0398880543324f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1763 : MoveTable := (.leaf (⟨10, 22,
    (11, 0, 0), ((-21, 16, -12), (12, 24, 11), (16, 3, -24)), 0xd2, 0x454b,
    0x276190a48deb1400d291d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1764 : MoveTable := (.node moves3Part1762 moves3Part1763)
/-- Generated certificate helper. -/
noncomputable def moves3Part1765 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, -12, -16), (16,
    24,
    3), (-12, 11, -24)), 0x36, 0xc615, 0x65708e87ad8a8240169226, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1766 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0),
    ((21, -12, 16), (-16, -24, 3), (-12, 11, 24)), 0x63, 0x2909c, 0xe0121c56a58a7c4235c0c4,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1767 : MoveTable := (.node moves3Part1765 moves3Part1766)
/-- Generated certificate helper. -/
noncomputable def moves3Part1768 : MoveTable := (.node moves3Part1764 moves3Part1767)
/-- Generated certificate helper. -/
noncomputable def moves3Part1769 : MoveTable := (.node moves3Part1761 moves3Part1768)
/-- Generated certificate helper. -/
noncomputable def moves3Part1770 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12,
    -11, -24)), 0x63, 0x21a13, 0xa3629eb3a1c2006093122d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1771 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21,
    12, 16), (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x7629a97144808df1240cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1772 : MoveTable := (.node moves3Part1770 moves3Part1771)
/-- Generated certificate helper. -/
noncomputable def moves3Part1773 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (16, -3, 24)), 0x78, 0x1c0a9,
    0x446200e6bcab50e018a4e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1774 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, -16, -12),
    (12, -24, 11),
    (16, -3, -24)), 0x2d, 0x2074a, 0xe17ad234298603450891c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1775 : MoveTable := (.node moves3Part1773 moves3Part1774)
/-- Generated certificate helper. -/
noncomputable def moves3Part1776 : MoveTable := (.node moves3Part1772 moves3Part1775)
/-- Generated certificate helper. -/
noncomputable def moves3Part1777 : MoveTable := (.leaf (⟨7, 29,
    (0, 13, 0), ((29, 0, 0), (0, -20, 21), (0, -21, -20)), 0x1b, 0x2c419,
    0x23038466280446b92a63d0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1778 : MoveTable := (.leaf (⟨7, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21), (0, 21,
    -20)), 0xb1, 0x2521a, 0x211110a0198e14a9ae5bd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1779 : MoveTable := (.node moves3Part1777 moves3Part1778)
/-- Generated certificate helper. -/
noncomputable def moves3Part1780 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1782 : MoveTable := (.node moves3Part1780 moves3Part1781)
/-- Generated certificate helper. -/
noncomputable def moves3Part1783 : MoveTable := (.node moves3Part1779 moves3Part1782)
/-- Generated certificate helper. -/
noncomputable def moves3Part1784 : MoveTable := (.node moves3Part1776 moves3Part1783)
/-- Generated certificate helper. -/
noncomputable def moves3Part1785 : MoveTable := (.node moves3Part1769 moves3Part1784)
/-- Generated certificate helper. -/
noncomputable def moves3Part1786 : MoveTable := (.node moves3Part1754 moves3Part1785)
/-- Generated certificate helper. -/
noncomputable def moves3Part1787 : MoveTable := (.node moves3Part1723 moves3Part1786)
/-- Generated certificate helper. -/
noncomputable def moves3Part1788 : MoveTable := (.node moves3Part1660 moves3Part1787)
/-- Generated certificate helper. -/
noncomputable def moves3Part1789 : MoveTable := (.leaf (⟨7,
    0, (1, 0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x1891a05152e0e200277b4a6,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0), ((-1, 2, -2), (2, 2,
    1), (2, -1, -2)), 0, 0x1754, 0x18950a0372171090e0699e5,
    0x31583f923349dc8b4376d9709528b028b8aa67⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1791 : MoveTable := (.node moves3Part1789 moves3Part1790)
/-- Generated certificate helper. -/
noncomputable def moves3Part1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1794 : MoveTable := (.node moves3Part1792 moves3Part1793)
/-- Generated certificate helper. -/
noncomputable def moves3Part1795 : MoveTable := (.node moves3Part1791 moves3Part1794)
/-- Generated certificate helper. -/
noncomputable def moves3Part1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1798 : MoveTable := (.node moves3Part1796 moves3Part1797)
/-- Generated certificate helper. -/
noncomputable def moves3Part1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1801 : MoveTable := (.node moves3Part1799 moves3Part1800)
/-- Generated certificate helper. -/
noncomputable def moves3Part1802 : MoveTable := (.node moves3Part1798 moves3Part1801)
/-- Generated certificate helper. -/
noncomputable def moves3Part1803 : MoveTable := (.node moves3Part1795 moves3Part1802)
/-- Generated certificate helper. -/
noncomputable def moves3Part1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1806 : MoveTable := (.node moves3Part1804 moves3Part1805)
/-- Generated certificate helper. -/
noncomputable def moves3Part1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1809 : MoveTable := (.node moves3Part1807 moves3Part1808)
/-- Generated certificate helper. -/
noncomputable def moves3Part1810 : MoveTable := (.node moves3Part1806 moves3Part1809)
/-- Generated certificate helper. -/
noncomputable def moves3Part1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1813 : MoveTable := (.node moves3Part1811 moves3Part1812)
/-- Generated certificate helper. -/
noncomputable def moves3Part1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1816 : MoveTable := (.node moves3Part1814 moves3Part1815)
/-- Generated certificate helper. -/
noncomputable def moves3Part1817 : MoveTable := (.node moves3Part1813 moves3Part1816)
/-- Generated certificate helper. -/
noncomputable def moves3Part1818 : MoveTable := (.node moves3Part1810 moves3Part1817)
/-- Generated certificate helper. -/
noncomputable def moves3Part1819 : MoveTable := (.node moves3Part1803 moves3Part1818)
/-- Generated certificate helper. -/
noncomputable def moves3Part1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1822 : MoveTable := (.node moves3Part1820 moves3Part1821)
/-- Generated certificate helper. -/
noncomputable def moves3Part1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1824 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1825 : MoveTable := (.node moves3Part1823 moves3Part1824)
/-- Generated certificate helper. -/
noncomputable def moves3Part1826 : MoveTable := (.node moves3Part1822 moves3Part1825)
/-- Generated certificate helper. -/
noncomputable def moves3Part1827 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1829 : MoveTable := (.node moves3Part1827 moves3Part1828)
/-- Generated certificate helper. -/
noncomputable def moves3Part1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1832 : MoveTable := (.node moves3Part1830 moves3Part1831)
/-- Generated certificate helper. -/
noncomputable def moves3Part1833 : MoveTable := (.node moves3Part1829 moves3Part1832)
/-- Generated certificate helper. -/
noncomputable def moves3Part1834 : MoveTable := (.node moves3Part1826 moves3Part1833)
/-- Generated certificate helper. -/
noncomputable def moves3Part1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1837 : MoveTable := (.node moves3Part1835 moves3Part1836)
/-- Generated certificate helper. -/
noncomputable def moves3Part1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1840 : MoveTable := (.node moves3Part1838 moves3Part1839)
/-- Generated certificate helper. -/
noncomputable def moves3Part1841 : MoveTable := (.node moves3Part1837 moves3Part1840)
/-- Generated certificate helper. -/
noncomputable def moves3Part1842 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1844 : MoveTable := (.node moves3Part1842 moves3Part1843)
/-- Generated certificate helper. -/
noncomputable def moves3Part1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1847 : MoveTable := (.node moves3Part1845 moves3Part1846)
/-- Generated certificate helper. -/
noncomputable def moves3Part1848 : MoveTable := (.node moves3Part1844 moves3Part1847)
/-- Generated certificate helper. -/
noncomputable def moves3Part1849 : MoveTable := (.node moves3Part1841 moves3Part1848)
/-- Generated certificate helper. -/
noncomputable def moves3Part1850 : MoveTable := (.node moves3Part1834 moves3Part1849)
/-- Generated certificate helper. -/
noncomputable def moves3Part1851 : MoveTable := (.node moves3Part1819 moves3Part1850)
/-- Generated certificate helper. -/
noncomputable def moves3Part1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0xc400d8a395e9722110ada2,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0xc45146903d87445d06844b, 0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1854 : MoveTable := (.node moves3Part1852 moves3Part1853)
/-- Generated certificate helper. -/
noncomputable def moves3Part1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4, 0, 3),
    (0, 5, 0)), 0x36, 0,
    0xa43a5a1608c88ae0a70c0f, 0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1856 : MoveTable := (.leaf (⟨10, 3, (3, 0,
    0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1857 : MoveTable := (.node moves3Part1855 moves3Part1856)
/-- Generated certificate helper. -/
noncomputable def moves3Part1858 : MoveTable := (.node moves3Part1854 moves3Part1857)
/-- Generated certificate helper. -/
noncomputable def moves3Part1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0x211110a0198e14a9ae5bd0c,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x23038466280446b92a63d0b, 0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1861 : MoveTable := (.node moves3Part1859 moves3Part1860)
/-- Generated certificate helper. -/
noncomputable def moves3Part1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1864 : MoveTable := (.node moves3Part1862 moves3Part1863)
/-- Generated certificate helper. -/
noncomputable def moves3Part1865 : MoveTable := (.node moves3Part1861 moves3Part1864)
/-- Generated certificate helper. -/
noncomputable def moves3Part1866 : MoveTable := (.node moves3Part1858 moves3Part1865)
/-- Generated certificate helper. -/
noncomputable def moves3Part1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1869 : MoveTable := (.node moves3Part1867 moves3Part1868)
/-- Generated certificate helper. -/
noncomputable def moves3Part1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1872 : MoveTable := (.node moves3Part1870 moves3Part1871)
/-- Generated certificate helper. -/
noncomputable def moves3Part1873 : MoveTable := (.node moves3Part1869 moves3Part1872)
/-- Generated certificate helper. -/
noncomputable def moves3Part1874 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1876 : MoveTable := (.node moves3Part1874 moves3Part1875)
/-- Generated certificate helper. -/
noncomputable def moves3Part1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1878 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1879 : MoveTable := (.node moves3Part1877 moves3Part1878)
/-- Generated certificate helper. -/
noncomputable def moves3Part1880 : MoveTable := (.node moves3Part1876 moves3Part1879)
/-- Generated certificate helper. -/
noncomputable def moves3Part1881 : MoveTable := (.node moves3Part1873 moves3Part1880)
/-- Generated certificate helper. -/
noncomputable def moves3Part1882 : MoveTable := (.node moves3Part1866 moves3Part1881)
/-- Generated certificate helper. -/
noncomputable def moves3Part1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1884 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1885 : MoveTable := (.node moves3Part1883 moves3Part1884)
/-- Generated certificate helper. -/
noncomputable def moves3Part1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1888 : MoveTable := (.node moves3Part1886 moves3Part1887)
/-- Generated certificate helper. -/
noncomputable def moves3Part1889 : MoveTable := (.node moves3Part1885 moves3Part1888)
/-- Generated certificate helper. -/
noncomputable def moves3Part1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1892 : MoveTable := (.node moves3Part1890 moves3Part1891)
/-- Generated certificate helper. -/
noncomputable def moves3Part1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1895 : MoveTable := (.node moves3Part1893 moves3Part1894)
/-- Generated certificate helper. -/
noncomputable def moves3Part1896 : MoveTable := (.node moves3Part1892 moves3Part1895)
/-- Generated certificate helper. -/
noncomputable def moves3Part1897 : MoveTable := (.node moves3Part1889 moves3Part1896)
/-- Generated certificate helper. -/
noncomputable def moves3Part1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1899 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1900 : MoveTable := (.node moves3Part1898 moves3Part1899)
/-- Generated certificate helper. -/
noncomputable def moves3Part1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1903 : MoveTable := (.node moves3Part1901 moves3Part1902)
/-- Generated certificate helper. -/
noncomputable def moves3Part1904 : MoveTable := (.node moves3Part1900 moves3Part1903)
/-- Generated certificate helper. -/
noncomputable def moves3Part1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1907 : MoveTable := (.node moves3Part1905 moves3Part1906)
/-- Generated certificate helper. -/
noncomputable def moves3Part1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1910 : MoveTable := (.node moves3Part1908 moves3Part1909)
/-- Generated certificate helper. -/
noncomputable def moves3Part1911 : MoveTable := (.node moves3Part1907 moves3Part1910)
/-- Generated certificate helper. -/
noncomputable def moves3Part1912 : MoveTable := (.node moves3Part1904 moves3Part1911)
/-- Generated certificate helper. -/
noncomputable def moves3Part1913 : MoveTable := (.node moves3Part1897 moves3Part1912)
/-- Generated certificate helper. -/
noncomputable def moves3Part1914 : MoveTable := (.node moves3Part1882 moves3Part1913)
/-- Generated certificate helper. -/
noncomputable def moves3Part1915 : MoveTable := (.node moves3Part1851 moves3Part1914)
/-- Generated certificate helper. -/
noncomputable def moves3Part1916 : MoveTable := (.leaf (⟨10, 3, (9, 0, 0), ((-15, -8, 0), (8, -15,
    0), (0, 0, 17)), 0x4b,
    0x11728, 0, 0x1cf8c1280898dd6fbcad0a49c94bbd8c71e320⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1917 : MoveTable := (.leaf (⟨11, 3, (8, 0, 0), ((15, 0,
    8), (-8, 0, 15), (0, 17, 0)), 0x36, 0x11ac4, 0, 0x1cf40a0d8b121e5364d17b55da4799957c8c18⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1918 : MoveTable := (.node moves3Part1916 moves3Part1917)
/-- Generated certificate helper. -/
noncomputable def moves3Part1919 : MoveTable := (.leaf (⟨2, 0, (9, 0, 0), ((-15, 0, 8), (-8, 0,
    -15), (0, 17, 0)), 0x36, 0x11ac4, 0,
    0x21109e4f9b846df1745575dc910d4b305b0c17⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1920 : MoveTable := (.leaf (⟨5, 1, (9, 0, 0), ((-15, 8, 0), (0, 0,
    17), (-8, -15, 0)), 0x2d, 0x3529, 0, 0x26d7c4035124c49f37ef2d82af753220e15341⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1921 : MoveTable := (.node moves3Part1919 moves3Part1920)
/-- Generated certificate helper. -/
noncomputable def moves3Part1922 : MoveTable := (.node moves3Part1918 moves3Part1921)
/-- Generated certificate helper. -/
noncomputable def moves3Part1923 : MoveTable := (.leaf (⟨0, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x62b3a8a604e0c4ea98c16d418ba23ef2de79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1924 : MoveTable := (.leaf (⟨4, 4, (1, 0, 0), ((1, 12, -12), (12, 8,
    9), (12, -9, -8)), 0x4e, 0x1a868, 0, 0x19ed191c44576897931e65ab076a615b769c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1925 : MoveTable := (.node moves3Part1923 moves3Part1924)
/-- Generated certificate helper. -/
noncomputable def moves3Part1926 : MoveTable := (.leaf (⟨2, 6, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (-12, -9, -8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1927 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -12, -12), (12, 9,
    -8), (12, -8, 9)), 0xd8, 0x1a225, 0, 0x11a0532ee39911ee369976e20baa927ef2d4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1928 : MoveTable := (.node moves3Part1926 moves3Part1927)
/-- Generated certificate helper. -/
noncomputable def moves3Part1929 : MoveTable := (.node moves3Part1925 moves3Part1928)
/-- Generated certificate helper. -/
noncomputable def moves3Part1930 : MoveTable := (.node moves3Part1922 moves3Part1929)
/-- Generated certificate helper. -/
noncomputable def moves3Part1931 : MoveTable := (.leaf (⟨2, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c,
    0x8ae2, 0, 0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1932 : MoveTable := (.leaf (⟨9, 10, (15, 0, 0), ((-9, 12,
    -8), (8, 12, 9), (12, 1, -12)), 0x36, 0x10b0b, 0, 0xc8a976d536fc5cb0e1d13919b50e52e1f444⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1933 : MoveTable := (.node moves3Part1931 moves3Part1932)
/-- Generated certificate helper. -/
noncomputable def moves3Part1934 : MoveTable := (.leaf (⟨8, 8, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (8, -9, 12)), 0xd2, 0x19115, 0,
    0x2ea58f29e5376ab51a951dc6c8c7ae00188dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1935 : MoveTable := (.leaf (⟨10, 14, (2, 0, 0), ((9, -8, 12), (12, 12,
    -1), (-8, 9, 12)), 0xd2, 0x86ac, 0, 0x201c6989bb72724df45ef86ada4a2c46e0205d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1936 : MoveTable := (.node moves3Part1934 moves3Part1935)
/-- Generated certificate helper. -/
noncomputable def moves3Part1937 : MoveTable := (.node moves3Part1933 moves3Part1936)
/-- Generated certificate helper. -/
noncomputable def moves3Part1938 : MoveTable := (.leaf (⟨9, 9, (2, 0, 0), ((9, 8, -12), (-12, 12,
    -1), (8, 9, 12)), 0x78, 0x13948, 0,
    0x1e245a5834eb74f284dc18b881ca2b73ae84e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1939 : MoveTable := (.leaf (⟨4, 15, (2, 0, 0), ((9, 8, 12), (12, -12,
    -1), (8, 9, -12)), 0x78, 0x2a63, 0, 0x51c1acc6a33be9d5a754b21bc909ae97e2420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1940 : MoveTable := (.node moves3Part1938 moves3Part1939)
/-- Generated certificate helper. -/
noncomputable def moves3Part1941 : MoveTable := (.leaf (⟨4, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x2e966d7a24f38955d6a35562f60c408f30f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1942 : MoveTable := (.leaf (⟨6, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1943 : MoveTable := (.node moves3Part1941 moves3Part1942)
/-- Generated certificate helper. -/
noncomputable def moves3Part1944 : MoveTable := (.node moves3Part1940 moves3Part1943)
/-- Generated certificate helper. -/
noncomputable def moves3Part1945 : MoveTable := (.node moves3Part1937 moves3Part1944)
/-- Generated certificate helper. -/
noncomputable def moves3Part1946 : MoveTable := (.node moves3Part1930 moves3Part1945)
/-- Generated certificate helper. -/
noncomputable def moves3Part1947 : MoveTable := (.leaf (⟨7, 16, (0, 2, 0), ((17, 0, 0), (0, -8,
    15), (0, 15, 8)),
    0x4e, 0x25650, 0, 0x39d8eacd966ae25f683d30b60c307881351925⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1948 : MoveTable := (.leaf (⟨6, 17, (0, 2, 0), ((17,
    0, 0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0,
    0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1949 : MoveTable := (.node moves3Part1947 moves3Part1948)
/-- Generated certificate helper. -/
noncomputable def moves3Part1950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1951 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1952 : MoveTable := (.node moves3Part1950 moves3Part1951)
/-- Generated certificate helper. -/
noncomputable def moves3Part1953 : MoveTable := (.node moves3Part1949 moves3Part1952)
/-- Generated certificate helper. -/
noncomputable def moves3Part1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1956 : MoveTable := (.node moves3Part1954 moves3Part1955)
/-- Generated certificate helper. -/
noncomputable def moves3Part1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1958 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1959 : MoveTable := (.node moves3Part1957 moves3Part1958)
/-- Generated certificate helper. -/
noncomputable def moves3Part1960 : MoveTable := (.node moves3Part1956 moves3Part1959)
/-- Generated certificate helper. -/
noncomputable def moves3Part1961 : MoveTable := (.node moves3Part1953 moves3Part1960)
/-- Generated certificate helper. -/
noncomputable def moves3Part1962 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1964 : MoveTable := (.node moves3Part1962 moves3Part1963)
/-- Generated certificate helper. -/
noncomputable def moves3Part1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1967 : MoveTable := (.node moves3Part1965 moves3Part1966)
/-- Generated certificate helper. -/
noncomputable def moves3Part1968 : MoveTable := (.node moves3Part1964 moves3Part1967)
/-- Generated certificate helper. -/
noncomputable def moves3Part1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1971 : MoveTable := (.node moves3Part1969 moves3Part1970)
/-- Generated certificate helper. -/
noncomputable def moves3Part1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1973 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1974 : MoveTable := (.node moves3Part1972 moves3Part1973)
/-- Generated certificate helper. -/
noncomputable def moves3Part1975 : MoveTable := (.node moves3Part1971 moves3Part1974)
/-- Generated certificate helper. -/
noncomputable def moves3Part1976 : MoveTable := (.node moves3Part1968 moves3Part1975)
/-- Generated certificate helper. -/
noncomputable def moves3Part1977 : MoveTable := (.node moves3Part1961 moves3Part1976)
/-- Generated certificate helper. -/
noncomputable def moves3Part1978 : MoveTable := (.node moves3Part1946 moves3Part1977)
/-- Generated certificate helper. -/
noncomputable def moves3Part1979 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0, 0, 29)), 0x1e, 0x25650,
    0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1980 : MoveTable := (.leaf (⟨11, 3, (11, 0, 0), ((-21, 0, -20), (20,
    0, -21), (0,
    29, 0)), 0x63, 0x254c1, 0x1ee41d515c1261342c28c04, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1981 : MoveTable := (.node moves3Part1979 moves3Part1980)
/-- Generated certificate helper. -/
noncomputable def moves3Part1982 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0),
    ((21, 0, -20), (-20, 0, -21), (0, 29, 0)), 0xc9, 0x2521a, 0x1ee3260b8a8e8605a220065, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1983 : MoveTable := (.leaf (⟨5, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (20, 21, 0)), 0x87, 0x2c419,
    0x14c844866ade943803114e1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1984 : MoveTable := (.node moves3Part1982 moves3Part1983)
/-- Generated certificate helper. -/
noncomputable def moves3Part1985 : MoveTable := (.node moves3Part1981 moves3Part1984)
/-- Generated certificate helper. -/
noncomputable def moves3Part1986 : MoveTable := (.leaf (⟨2, 5, (10, 0, 0), ((3, 24, 16), (24,
    -11, 12), (-16, -12, 21)), 0x39, 0x1754, 0x16f4c4441c0ae399a850181, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1987 : MoveTable := (.leaf (⟨7, 5, (19,
    0, 0), ((-3, -24, 16), (-24, 11, 12), (16, 12, 21)), 0xc6, 0x86ac, 0x1eb8a48280dc531d0d53001,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1988 : MoveTable := (.node moves3Part1986 moves3Part1987)
/-- Generated certificate helper. -/
noncomputable def moves3Part1989 : MoveTable := (.leaf (⟨7, 6, (19, 0, 0), ((-3, -16, -24), (-16,
    21, -12), (-24, -12, 11)),
    0xb4, 0x19aa0, 0x168009448b4d02a4ec0b86f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1990 : MoveTable := (.leaf (⟨5, 10, (10, 0, 0), ((3, 16, -24),
    (-24, -12, -11), (16, -21, -12)), 0x78, 0x1ab01, 0x188004ce4c607511e5189ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1991 : MoveTable := (.node moves3Part1989 moves3Part1990)
/-- Generated certificate helper. -/
noncomputable def moves3Part1992 : MoveTable := (.node moves3Part1988 moves3Part1991)
/-- Generated certificate helper. -/
noncomputable def moves3Part1993 : MoveTable := (.node moves3Part1985 moves3Part1992)
/-- Generated certificate helper. -/
noncomputable def moves3Part1994 : MoveTable := (.leaf (⟨3, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x1a93460879c40238ab53023, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1995 : MoveTable := (.leaf (⟨9, 6, (10, 0, 0), ((3, -16, -24), (16,
    21,
    -12), (24, -12, 11)), 0x1e, 0x19115, 0x168819b12284061d2578dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1996 : MoveTable := (.node moves3Part1994 moves3Part1995)
/-- Generated certificate helper. -/
noncomputable def moves3Part1997 : MoveTable := (.leaf (⟨8, 10,
    (10, 0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1998 : MoveTable := (.leaf (⟨0, 7, (10, 0, 0), ((3, -24, -16), (16,
    -12, 21),
    (-24, -11, 12)), 0x63, 0x13a21, 0x12a616213820b6a0c41b84f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part1999 : MoveTable := (.node moves3Part1997 moves3Part1998)
/-- Generated certificate helper. -/
noncomputable def moves3Part2000 : MoveTable := (.node moves3Part1996 moves3Part1999)
/-- Generated certificate helper. -/
noncomputable def moves3Part2001 : MoveTable := (.leaf (⟨0,
    13, (21, 0, 0), ((-11, 24, 12), (24, 3, 16), (-12, -16, 21)), 0x8d, 0x152e0,
    0x6d7b911005841152782cca, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2002 : MoveTable := (.leaf (⟨7, 13, (8, 0, 0), ((11, -24, 12), (-24,
    -3, 16), (12,
    16, 21)), 0x27, 0x2a318, 0x1a373e280808c288e98196a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2003 : MoveTable := (.node moves3Part2001 moves3Part2002)
/-- Generated certificate helper. -/
noncomputable def moves3Part2004 : MoveTable := (.leaf (⟨10, 13, (21, 0, 0),
    ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2005 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((11, -12, 24), (12,
    -21, -16), (24, 16, -3)), 0x8d, 0x1d284,
    0x2e12d0c2a81168cc77a604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2006 : MoveTable := (.node moves3Part2004 moves3Part2005)
/-- Generated certificate helper. -/
noncomputable def moves3Part2007 : MoveTable := (.node moves3Part2003 moves3Part2006)
/-- Generated certificate helper. -/
noncomputable def moves3Part2008 : MoveTable := (.node moves3Part2000 moves3Part2007)
/-- Generated certificate helper. -/
noncomputable def moves3Part2009 : MoveTable := (.node moves3Part1993 moves3Part2008)
/-- Generated certificate helper. -/
noncomputable def moves3Part2010 : MoveTable := (.leaf (⟨3, 14, (21, 0, 0),
    ((-11, -12, 24), (12, 21, 16), (24, -16, 3)), 0x8d, 0x58ca, 0x4988da65bd812140a3c1c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2011 : MoveTable := (.leaf (⟨10, 14, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16), (-24, 16, 3)), 0x27, 0x2885a,
    0x1221c4cd7ac2c291403ba08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2012 : MoveTable := (.node moves3Part2010 moves3Part2011)
/-- Generated certificate helper. -/
noncomputable def moves3Part2013 : MoveTable := (.leaf (⟨6, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3,
    -16), (-12, 16, 21)), 0x72, 0x22629, 0x16051861741287944763491, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2014 : MoveTable := (.leaf (⟨1, 17, (21, 0,
    0), ((-11, -24, -12), (-12, 16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x2e2a0028ad4c334e3491f0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2015 : MoveTable := (.node moves3Part2013 moves3Part2014)
/-- Generated certificate helper. -/
noncomputable def moves3Part2016 : MoveTable := (.node moves3Part2012 moves3Part2015)
/-- Generated certificate helper. -/
noncomputable def moves3Part2017 : MoveTable := (.leaf (⟨7, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24,
    11)), 0xb4, 0x29622, 0xe02a50a131cd88de132c90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2018 : MoveTable := (.leaf (⟨10, 21, (11, 0, 0), ((-21, 16,
    -12), (16, 3, -24), (-12, -24, -11)), 0xb4, 0x14741, 0x6411696858f1c04e39551, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2019 : MoveTable := (.node moves3Part2017 moves3Part2018)
/-- Generated certificate helper. -/
noncomputable def moves3Part2020 : MoveTable := (.leaf (⟨10, 27, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x64784c9729ab8a00261607, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2021 : MoveTable := (.leaf (⟨4, 24, (11, 0, 0), ((-21, 12, -16), (-12,
    11, 24),
    (16, 24, -3)), 0x39, 0x2b214, 0xa1031a44a9ee5c462440e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2022 : MoveTable := (.node moves3Part2020 moves3Part2021)
/-- Generated certificate helper. -/
noncomputable def moves3Part2023 : MoveTable := (.node moves3Part2019 moves3Part2022)
/-- Generated certificate helper. -/
noncomputable def moves3Part2024 : MoveTable := (.node moves3Part2016 moves3Part2023)
/-- Generated certificate helper. -/
noncomputable def moves3Part2025 : MoveTable := (.leaf (⟨5, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9, 0x298d0,
    0xe05312d2b9021862f21a0b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2026 : MoveTable := (.leaf (⟨4, 22, (18, 0, 0), ((21, 12, 16), (-12,
    -11, 24),
    (-16, 24, 3)), 0x39, 0x4ad1, 0x274a1ec5986a009b0244ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2027 : MoveTable := (.node moves3Part2025 moves3Part2026)
/-- Generated certificate helper. -/
noncomputable def moves3Part2028 : MoveTable := (.leaf (⟨3, 22, (18, 0,
    0), ((21, 16, -12), (-12, 24, 11), (-16, 3, -24)), 0x87, 0x466a, 0x275bc69520cc682028b885,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2029 : MoveTable := (.leaf (⟨9, 26, (18, 0, 0), ((21, 16, 12), (16,
    -3, -24), (-12, 24, -11)), 0xb4, 0x21558,
    0xa35a142639e70a410899a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2030 : MoveTable := (.node moves3Part2028 moves3Part2029)
/-- Generated certificate helper. -/
noncomputable def moves3Part2031 : MoveTable := (.node moves3Part2027 moves3Part2030)
/-- Generated certificate helper. -/
noncomputable def moves3Part2032 : MoveTable := (.leaf (⟨7, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x2112840438c465a1ec525cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2033 : MoveTable := (.leaf (⟨6, 28, (0,
    13, 0), ((29, 0, 0), (0, -20, -21), (0, 21, -20)), 0x1b, 0x2c2c2, 0x230118e3010a17b1686a5ca,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2034 : MoveTable := (.node moves3Part2032 moves3Part2033)
/-- Generated certificate helper. -/
noncomputable def moves3Part2035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2037 : MoveTable := (.node moves3Part2035 moves3Part2036)
/-- Generated certificate helper. -/
noncomputable def moves3Part2038 : MoveTable := (.node moves3Part2034 moves3Part2037)
/-- Generated certificate helper. -/
noncomputable def moves3Part2039 : MoveTable := (.node moves3Part2031 moves3Part2038)
/-- Generated certificate helper. -/
noncomputable def moves3Part2040 : MoveTable := (.node moves3Part2024 moves3Part2039)
/-- Generated certificate helper. -/
noncomputable def moves3Part2041 : MoveTable := (.node moves3Part2009 moves3Part2040)
/-- Generated certificate helper. -/
noncomputable def moves3Part2042 : MoveTable := (.node moves3Part1978 moves3Part2041)
/-- Generated certificate helper. -/
noncomputable def moves3Part2043 : MoveTable := (.node moves3Part1915 moves3Part2042)
/-- Generated certificate helper. -/
noncomputable def moves3Part2044 : MoveTable := (.node moves3Part1788 moves3Part2043)
/-- Generated certificate helper. -/
noncomputable def moves3Part2045 : MoveTable := (.node moves3Part1533 moves3Part2044)
/-- Generated certificate helper. -/
noncomputable def moves3Part2046 : MoveTable := (.node moves3Part1022 moves3Part2045)
/-- Generated certificate helper. -/
noncomputable def moves3Part2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2,
    2), (-2, 1, -2), (2, 2, -1)), 0, 0x1942c, 0x14f038506362830c254ace4,
    0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305, 0x1cb782216353019c8241945,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2049 : MoveTable := (.node moves3Part2047 moves3Part2048)
/-- Generated certificate helper. -/
noncomputable def moves3Part2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959, 0x1a87c54b80523308053918e,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2052 : MoveTable := (.node moves3Part2050 moves3Part2051)
/-- Generated certificate helper. -/
noncomputable def moves3Part2053 : MoveTable := (.node moves3Part2049 moves3Part2052)
/-- Generated certificate helper. -/
noncomputable def moves3Part2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2056 : MoveTable := (.node moves3Part2054 moves3Part2055)
/-- Generated certificate helper. -/
noncomputable def moves3Part2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2059 : MoveTable := (.node moves3Part2057 moves3Part2058)
/-- Generated certificate helper. -/
noncomputable def moves3Part2060 : MoveTable := (.node moves3Part2056 moves3Part2059)
/-- Generated certificate helper. -/
noncomputable def moves3Part2061 : MoveTable := (.node moves3Part2053 moves3Part2060)
/-- Generated certificate helper. -/
noncomputable def moves3Part2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2064 : MoveTable := (.node moves3Part2062 moves3Part2063)
/-- Generated certificate helper. -/
noncomputable def moves3Part2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2067 : MoveTable := (.node moves3Part2065 moves3Part2066)
/-- Generated certificate helper. -/
noncomputable def moves3Part2068 : MoveTable := (.node moves3Part2064 moves3Part2067)
/-- Generated certificate helper. -/
noncomputable def moves3Part2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2071 : MoveTable := (.node moves3Part2069 moves3Part2070)
/-- Generated certificate helper. -/
noncomputable def moves3Part2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2074 : MoveTable := (.node moves3Part2072 moves3Part2073)
/-- Generated certificate helper. -/
noncomputable def moves3Part2075 : MoveTable := (.node moves3Part2071 moves3Part2074)
/-- Generated certificate helper. -/
noncomputable def moves3Part2076 : MoveTable := (.node moves3Part2068 moves3Part2075)
/-- Generated certificate helper. -/
noncomputable def moves3Part2077 : MoveTable := (.node moves3Part2061 moves3Part2076)
/-- Generated certificate helper. -/
noncomputable def moves3Part2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2080 : MoveTable := (.node moves3Part2078 moves3Part2079)
/-- Generated certificate helper. -/
noncomputable def moves3Part2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2083 : MoveTable := (.node moves3Part2081 moves3Part2082)
/-- Generated certificate helper. -/
noncomputable def moves3Part2084 : MoveTable := (.node moves3Part2080 moves3Part2083)
/-- Generated certificate helper. -/
noncomputable def moves3Part2085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2087 : MoveTable := (.node moves3Part2085 moves3Part2086)
/-- Generated certificate helper. -/
noncomputable def moves3Part2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2090 : MoveTable := (.node moves3Part2088 moves3Part2089)
/-- Generated certificate helper. -/
noncomputable def moves3Part2091 : MoveTable := (.node moves3Part2087 moves3Part2090)
/-- Generated certificate helper. -/
noncomputable def moves3Part2092 : MoveTable := (.node moves3Part2084 moves3Part2091)
/-- Generated certificate helper. -/
noncomputable def moves3Part2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2095 : MoveTable := (.node moves3Part2093 moves3Part2094)
/-- Generated certificate helper. -/
noncomputable def moves3Part2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2098 : MoveTable := (.node moves3Part2096 moves3Part2097)
/-- Generated certificate helper. -/
noncomputable def moves3Part2099 : MoveTable := (.node moves3Part2095 moves3Part2098)
/-- Generated certificate helper. -/
noncomputable def moves3Part2100 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2102 : MoveTable := (.node moves3Part2100 moves3Part2101)
/-- Generated certificate helper. -/
noncomputable def moves3Part2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2105 : MoveTable := (.node moves3Part2103 moves3Part2104)
/-- Generated certificate helper. -/
noncomputable def moves3Part2106 : MoveTable := (.node moves3Part2102 moves3Part2105)
/-- Generated certificate helper. -/
noncomputable def moves3Part2107 : MoveTable := (.node moves3Part2099 moves3Part2106)
/-- Generated certificate helper. -/
noncomputable def moves3Part2108 : MoveTable := (.node moves3Part2092 moves3Part2107)
/-- Generated certificate helper. -/
noncomputable def moves3Part2109 : MoveTable := (.node moves3Part2077 moves3Part2108)
/-- Generated certificate helper. -/
noncomputable def moves3Part2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, -4, 0), (4,
    -3, 0), (0, 0, 5)), 0x1e, 0, 0xc7105cf2154b636301a500,
    0x85ad35b5aad773d8d31c22ef211427381ca60⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0),
    (4, 0, -3)), 0x93, 0, 0xa76980e1a1647c5305082c, 0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2112 : MoveTable := (.node moves3Part2110 moves3Part2111)
/-- Generated certificate helper. -/
noncomputable def moves3Part2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0,
    0xc43b1e048caa83a285882d, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2114 : MoveTable := (.leaf (⟨4, 3, (3, 0,
    0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2115 : MoveTable := (.node moves3Part2113 moves3Part2114)
/-- Generated certificate helper. -/
noncomputable def moves3Part2116 : MoveTable := (.node moves3Part2112 moves3Part2115)
/-- Generated certificate helper. -/
noncomputable def moves3Part2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x2302080530c27525cd5a1ec, 0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2119 : MoveTable := (.node moves3Part2117 moves3Part2118)
/-- Generated certificate helper. -/
noncomputable def moves3Part2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2121 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2122 : MoveTable := (.node moves3Part2120 moves3Part2121)
/-- Generated certificate helper. -/
noncomputable def moves3Part2123 : MoveTable := (.node moves3Part2119 moves3Part2122)
/-- Generated certificate helper. -/
noncomputable def moves3Part2124 : MoveTable := (.node moves3Part2116 moves3Part2123)
/-- Generated certificate helper. -/
noncomputable def moves3Part2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2127 : MoveTable := (.node moves3Part2125 moves3Part2126)
/-- Generated certificate helper. -/
noncomputable def moves3Part2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2129 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2130 : MoveTable := (.node moves3Part2128 moves3Part2129)
/-- Generated certificate helper. -/
noncomputable def moves3Part2131 : MoveTable := (.node moves3Part2127 moves3Part2130)
/-- Generated certificate helper. -/
noncomputable def moves3Part2132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2134 : MoveTable := (.node moves3Part2132 moves3Part2133)
/-- Generated certificate helper. -/
noncomputable def moves3Part2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2136 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2137 : MoveTable := (.node moves3Part2135 moves3Part2136)
/-- Generated certificate helper. -/
noncomputable def moves3Part2138 : MoveTable := (.node moves3Part2134 moves3Part2137)
/-- Generated certificate helper. -/
noncomputable def moves3Part2139 : MoveTable := (.node moves3Part2131 moves3Part2138)
/-- Generated certificate helper. -/
noncomputable def moves3Part2140 : MoveTable := (.node moves3Part2124 moves3Part2139)
/-- Generated certificate helper. -/
noncomputable def moves3Part2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2142 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2143 : MoveTable := (.node moves3Part2141 moves3Part2142)
/-- Generated certificate helper. -/
noncomputable def moves3Part2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2146 : MoveTable := (.node moves3Part2144 moves3Part2145)
/-- Generated certificate helper. -/
noncomputable def moves3Part2147 : MoveTable := (.node moves3Part2143 moves3Part2146)
/-- Generated certificate helper. -/
noncomputable def moves3Part2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2150 : MoveTable := (.node moves3Part2148 moves3Part2149)
/-- Generated certificate helper. -/
noncomputable def moves3Part2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2153 : MoveTable := (.node moves3Part2151 moves3Part2152)
/-- Generated certificate helper. -/
noncomputable def moves3Part2154 : MoveTable := (.node moves3Part2150 moves3Part2153)
/-- Generated certificate helper. -/
noncomputable def moves3Part2155 : MoveTable := (.node moves3Part2147 moves3Part2154)
/-- Generated certificate helper. -/
noncomputable def moves3Part2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2157 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2158 : MoveTable := (.node moves3Part2156 moves3Part2157)
/-- Generated certificate helper. -/
noncomputable def moves3Part2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2161 : MoveTable := (.node moves3Part2159 moves3Part2160)
/-- Generated certificate helper. -/
noncomputable def moves3Part2162 : MoveTable := (.node moves3Part2158 moves3Part2161)
/-- Generated certificate helper. -/
noncomputable def moves3Part2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2165 : MoveTable := (.node moves3Part2163 moves3Part2164)
/-- Generated certificate helper. -/
noncomputable def moves3Part2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2168 : MoveTable := (.node moves3Part2166 moves3Part2167)
/-- Generated certificate helper. -/
noncomputable def moves3Part2169 : MoveTable := (.node moves3Part2165 moves3Part2168)
/-- Generated certificate helper. -/
noncomputable def moves3Part2170 : MoveTable := (.node moves3Part2162 moves3Part2169)
/-- Generated certificate helper. -/
noncomputable def moves3Part2171 : MoveTable := (.node moves3Part2155 moves3Part2170)
/-- Generated certificate helper. -/
noncomputable def moves3Part2172 : MoveTable := (.node moves3Part2140 moves3Part2171)
/-- Generated certificate helper. -/
noncomputable def moves3Part2173 : MoveTable := (.node moves3Part2109 moves3Part2172)
/-- Generated certificate helper. -/
noncomputable def moves3Part2174 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, -8, 0), (-8, 15,
    0), (0, 0, 17)), 0xe1,
    0x11163, 0, 0x2117b8e608a53a579dde96a6b085ce10905ae3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2175 : MoveTable := (.leaf (⟨6, 1, (9, 0, 0), ((-15, 0,
    -8), (0, -17, 0), (-8, 0, 15)), 0x6c, 0x18a54, 0, 0x1b320d9193d40e5f07b27b9455cb814dbd0454⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2176 : MoveTable := (.node moves3Part2174 moves3Part2175)
/-- Generated certificate helper. -/
noncomputable def moves3Part2177 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((15, 0, -8), (0, -17,
    0), (-8, 0, -15)), 0x6c, 0x18a54, 0,
    0x19202dd383465c7117366ddd1c9153e89a845b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2178 : MoveTable := (.leaf (⟨3, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x23094c22399ee5ab7ae769542738215ac1dae0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2179 : MoveTable := (.node moves3Part2177 moves3Part2178)
/-- Generated certificate helper. -/
noncomputable def moves3Part2180 : MoveTable := (.node moves3Part2176 moves3Part2179)
/-- Generated certificate helper. -/
noncomputable def moves3Part2181 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (-12, 9, -8)), 0x4e, 0xbb10, 0,
    0x40d4b0980c81dbec56ccee5a8d943291bd79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2182 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, 12, -12), (-12, 9,
    8), (12, 8, 9)), 0x27, 0x108e9, 0, 0x237dd7513406965148c18a3a76471676d771c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2183 : MoveTable := (.node moves3Part2181 moves3Part2182)
/-- Generated certificate helper. -/
noncomputable def moves3Part2184 : MoveTable := (.leaf (⟨10, 5, (1, 0, 0), ((1, -12, 12), (12, -8,
    -9), (-12, -9, -8)), 0xe4, 0x19115, 0,
    0x220603c27523b9b3b176fa450c3656aed797⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2185 : MoveTable := (.leaf (⟨0, 6, (1, 0, 0), ((1, -12, -12), (-12,
    -9,
    8), (12, -8, 9)), 0x72, 0x22ec, 0, 0x610184d5d5f762a30452599d9c5d90e9e771a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2186 : MoveTable := (.node moves3Part2184 moves3Part2185)
/-- Generated certificate helper. -/
noncomputable def moves3Part2187 : MoveTable := (.node moves3Part2183 moves3Part2186)
/-- Generated certificate helper. -/
noncomputable def moves3Part2188 : MoveTable := (.node moves3Part2180 moves3Part2187)
/-- Generated certificate helper. -/
noncomputable def moves3Part2189 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, 12, 8), (8, 12,
    -9), (12, 1, 12)), 0xc9, 0x2a63, 0,
    0x180546cba69fbbe2053f26834aadc85c918ba4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2190 : MoveTable := (.leaf (⟨8, 15, (2, 0, 0), ((9, -12, 8), (12, 1,
    -12), (8, 12, 9)), 0xc6, 0x2959, 0, 0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2191 : MoveTable := (.node moves3Part2189 moves3Part2190)
/-- Generated certificate helper. -/
noncomputable def moves3Part2192 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (-8, 9, -12)), 0x87, 0x1a14c, 0,
    0x4fadcd39611662f70a113cce8ad72a20184fd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2193 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (8, -9, -12)), 0x2d, 0x1306c, 0, 0x1e2bd666c4ac85b21b25389d65a55381119c3d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2194 : MoveTable := (.node moves3Part2192 moves3Part2193)
/-- Generated certificate helper. -/
noncomputable def moves3Part2195 : MoveTable := (.node moves3Part2191 moves3Part2194)
/-- Generated certificate helper. -/
noncomputable def moves3Part2196 : MoveTable := (.leaf (⟨5, 9, (15, 0, 0), ((-9, -8, 12), (12,
    -12, 1), (-8, -9, -12)), 0x78, 0x13948,
    0, 0x1e245a5834eb74f284dc18b881ca2b73ae84e3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2197 : MoveTable := (.leaf (⟨6, 9, (2, 0, 0), ((9, 8, 12), (-12,
    12, 1), (8, 9, -12)), 0xd2, 0x1a868, 0, 0x4fb231299af5e249486d6c0454e69759e9c23⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2198 : MoveTable := (.node moves3Part2196 moves3Part2197)
/-- Generated certificate helper. -/
noncomputable def moves3Part2199 : MoveTable := (.leaf (⟨7, 10, (15, 0, 0), ((-9, -12, 8), (8,
    -12, -9), (12, -1, 12)), 0x9c, 0x10665, 0,
    0xc7ee9ab2d519a0fc816f872721ab4d220ba3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2200 : MoveTable := (.leaf (⟨8, 9, (2, 0, 0), ((9, 12, 8), (-12, 1,
    12),
    (8, -12, 9)), 0xc6, 0x13305, 0, 0x1e2c4ed7456462438b4b29b5341a8e5c53f461⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2201 : MoveTable := (.node moves3Part2199 moves3Part2200)
/-- Generated certificate helper. -/
noncomputable def moves3Part2202 : MoveTable := (.node moves3Part2198 moves3Part2201)
/-- Generated certificate helper. -/
noncomputable def moves3Part2203 : MoveTable := (.node moves3Part2195 moves3Part2202)
/-- Generated certificate helper. -/
noncomputable def moves3Part2204 : MoveTable := (.node moves3Part2188 moves3Part2203)
/-- Generated certificate helper. -/
noncomputable def moves3Part2205 : MoveTable := (.leaf (⟨9, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)), 0xb1,
    0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2206 : MoveTable := (.leaf (⟨9, 16, (0, 2, 0), ((17, 0,
    0), (0, -8, -15), (0, 15, -8)), 0x1b, 0x2c688, 0, 0x3bcd45b6cc9d5b911ba1d781b20113e60524c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2207 : MoveTable := (.node moves3Part2205 moves3Part2206)
/-- Generated certificate helper. -/
noncomputable def moves3Part2208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2209 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2210 : MoveTable := (.node moves3Part2208 moves3Part2209)
/-- Generated certificate helper. -/
noncomputable def moves3Part2211 : MoveTable := (.node moves3Part2207 moves3Part2210)
/-- Generated certificate helper. -/
noncomputable def moves3Part2212 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2214 : MoveTable := (.node moves3Part2212 moves3Part2213)
/-- Generated certificate helper. -/
noncomputable def moves3Part2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2217 : MoveTable := (.node moves3Part2215 moves3Part2216)
/-- Generated certificate helper. -/
noncomputable def moves3Part2218 : MoveTable := (.node moves3Part2214 moves3Part2217)
/-- Generated certificate helper. -/
noncomputable def moves3Part2219 : MoveTable := (.node moves3Part2211 moves3Part2218)
/-- Generated certificate helper. -/
noncomputable def moves3Part2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2222 : MoveTable := (.node moves3Part2220 moves3Part2221)
/-- Generated certificate helper. -/
noncomputable def moves3Part2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2224 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2225 : MoveTable := (.node moves3Part2223 moves3Part2224)
/-- Generated certificate helper. -/
noncomputable def moves3Part2226 : MoveTable := (.node moves3Part2222 moves3Part2225)
/-- Generated certificate helper. -/
noncomputable def moves3Part2227 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2229 : MoveTable := (.node moves3Part2227 moves3Part2228)
/-- Generated certificate helper. -/
noncomputable def moves3Part2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2232 : MoveTable := (.node moves3Part2230 moves3Part2231)
/-- Generated certificate helper. -/
noncomputable def moves3Part2233 : MoveTable := (.node moves3Part2229 moves3Part2232)
/-- Generated certificate helper. -/
noncomputable def moves3Part2234 : MoveTable := (.node moves3Part2226 moves3Part2233)
/-- Generated certificate helper. -/
noncomputable def moves3Part2235 : MoveTable := (.node moves3Part2219 moves3Part2234)
/-- Generated certificate helper. -/
noncomputable def moves3Part2236 : MoveTable := (.node moves3Part2204 moves3Part2235)
/-- Generated certificate helper. -/
noncomputable def moves3Part2237 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, 20, 0),
    (20, -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x1286b1ee216300894b018e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2238 : MoveTable := (.leaf (⟨6, 1, (18,
    0, 0), ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x18a599317c1a41b80838445,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2239 : MoveTable := (.node moves3Part2237 moves3Part2238)
/-- Generated certificate helper. -/
noncomputable def moves3Part2240 : MoveTable := (.leaf (⟨2, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2241 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650, 0x1098c0857b9ac52c22198e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2242 : MoveTable := (.node moves3Part2240 moves3Part2241)
/-- Generated certificate helper. -/
noncomputable def moves3Part2243 : MoveTable := (.node moves3Part2239 moves3Part2242)
/-- Generated certificate helper. -/
noncomputable def moves3Part2244 : MoveTable := (.leaf (⟨7,
    10, (10, 0, 0), ((3, 24, 16), (-24, 11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x18874427040c92154f68d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2245 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, 24, -16), (-24,
    11, 12),
    (-16, -12, -21)), 0x6c, 0xb0a5, 0x12d83cc288107215cb62861, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2246 : MoveTable := (.node moves3Part2244 moves3Part2245)
/-- Generated certificate helper. -/
noncomputable def moves3Part2247 : MoveTable := (.leaf (⟨10, 5, (19,
    0, 0), ((-3, -16, -24), (-24, -12, 11), (16, -21, 12)), 0x2d, 0x8ae2,
    0x1eb10d258b8903b4c80282c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2248 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, -16, 24), (-24,
    -12, -11),
    (-16, 21, 12)), 0xd2, 0x2959, 0x14e184887c225619270096d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2249 : MoveTable := (.node moves3Part2247 moves3Part2248)
/-- Generated certificate helper. -/
noncomputable def moves3Part2250 : MoveTable := (.node moves3Part2246 moves3Part2249)
/-- Generated certificate helper. -/
noncomputable def moves3Part2251 : MoveTable := (.node moves3Part2243 moves3Part2250)
/-- Generated certificate helper. -/
noncomputable def moves3Part2252 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0x16f2422e49443320ed62820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2253 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, 16, 24), (-24,
    12, -11),
    (-16, -21, 12)), 0x2d, 0x1035c, 0x1ca895f02206149d8668960, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2254 : MoveTable := (.node moves3Part2252 moves3Part2253)
/-- Generated certificate helper. -/
noncomputable def moves3Part2255 : MoveTable := (.leaf (⟨7, 10, (10,
    0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2256 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11, 12),
    (-16, 12, -21)), 0xc6, 0x19aa0, 0x1a941e2030a0f72c850a86c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2257 : MoveTable := (.node moves3Part2255 moves3Part2256)
/-- Generated certificate helper. -/
noncomputable def moves3Part2258 : MoveTable := (.node moves3Part2254 moves3Part2257)
/-- Generated certificate helper. -/
noncomputable def moves3Part2259 : MoveTable := (.leaf (⟨3,
    15, (8, 0, 0), ((11, -24, -12), (-12, -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x28531b010dc7015648a4cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2260 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, 24, -12), (-12,
    -16, -21),
    (24, 3, -16)), 0x1b, 0x23151, 0x1e25b60a0048930cec895c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2261 : MoveTable := (.node moves3Part2259 moves3Part2260)
/-- Generated certificate helper. -/
noncomputable def moves3Part2262 : MoveTable := (.leaf (⟨5, 13, (8, 0,
    0), ((11, -12, -24), (-24, -16, -3), (12, -21, 16)), 0xb1, 0x2a644, 0x1a3401ec71221124a75c146,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2263 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, 12, -24), (24,
    16, -3), (12, -21, -16)), 0xb1, 0xc615,
    0x6c025ae2bc50404c452e27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2264 : MoveTable := (.node moves3Part2262 moves3Part2263)
/-- Generated certificate helper. -/
noncomputable def moves3Part2265 : MoveTable := (.node moves3Part2261 moves3Part2264)
/-- Generated certificate helper. -/
noncomputable def moves3Part2266 : MoveTable := (.node moves3Part2258 moves3Part2265)
/-- Generated certificate helper. -/
noncomputable def moves3Part2267 : MoveTable := (.node moves3Part2251 moves3Part2266)
/-- Generated certificate helper. -/
noncomputable def moves3Part2268 : MoveTable := (.leaf (⟨5, 13, (8, 0, 0),
    ((11, 12, -24), (-24, 16, -3), (12, 21, 16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2269 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, -12, -24), (24,
    -16, -3), (12, 21, -16)), 0x1b, 0x21a13,
    0x183140af6b809311013ae2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2270 : MoveTable := (.node moves3Part2268 moves3Part2269)
/-- Generated certificate helper. -/
noncomputable def moves3Part2271 : MoveTable := (.leaf (⟨3, 15, (8, 0, 0), ((11, 24, -12), (-12,
    16,
    21), (24, -3, 16)), 0x1b, 0x2046b, 0x10171c436c14c590057a4d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2272 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0),
    ((-11, -24, -12), (-12, 16, -21), (24, -3, -16)), 0xb1, 0x1c350, 0x4f224018296d3b0c3415d1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2273 : MoveTable := (.node moves3Part2271 moves3Part2272)
/-- Generated certificate helper. -/
noncomputable def moves3Part2274 : MoveTable := (.node moves3Part2270 moves3Part2273)
/-- Generated certificate helper. -/
noncomputable def moves3Part2275 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, -16, -12), (-12,
    -24, 11), (16, 3,
    24)), 0x2d, 0x282a3, 0xc23b5691a14e8858023cb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2276 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, 16,
    -12), (-12, -24, -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x44595ed7010c0c06a31d31, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2277 : MoveTable := (.node moves3Part2275 moves3Part2276)
/-- Generated certificate helper. -/
noncomputable def moves3Part2278 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x64848f4316d8386251e25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2279 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11, -24),
    (-16, -24, 3)), 0xc6, 0x284cc, 0xc21ad4773509644017c085, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2280 : MoveTable := (.node moves3Part2278 moves3Part2279)
/-- Generated certificate helper. -/
noncomputable def moves3Part2281 : MoveTable := (.node moves3Part2277 moves3Part2280)
/-- Generated certificate helper. -/
noncomputable def moves3Part2282 : MoveTable := (.node moves3Part2274 moves3Part2281)
/-- Generated certificate helper. -/
noncomputable def moves3Part2283 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (-12, -11, -24)), 0x9c, 0x22ac8,
    0xc05b50c23d2118a0e29e2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2284 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, -12, -16), (12,
    11, -24),
    (-16, 24, 3)), 0x6c, 0x58ca, 0x46425cd51c6b005912c08f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2285 : MoveTable := (.node moves3Part2283 moves3Part2284)
/-- Generated certificate helper. -/
noncomputable def moves3Part2286 : MoveTable := (.leaf (⟨4, 23, (18, 0,
    0), ((21, 16, -12), (-12, 24, 11), (16, -3, 24)), 0xd2, 0x56a1, 0x46538685a4ed6022183ca4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2287 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, -16, -12),
    (-12, 24, -11), (-16, 3, 24)), 0xd2, 0x23151,
    0x82431c07b5651a83089d26, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2288 : MoveTable := (.node moves3Part2286 moves3Part2287)
/-- Generated certificate helper. -/
noncomputable def moves3Part2289 : MoveTable := (.node moves3Part2285 moves3Part2288)
/-- Generated certificate helper. -/
noncomputable def moves3Part2290 : MoveTable := (.leaf (⟨9, 28, (0, 13, 0), ((29, 0, 0), (0,
    -20, 21), (0, 21, 20)), 0x4e, 0x2521a, 0x211308672002563d0b6b92a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2291 : MoveTable := (.leaf (⟨9, 28, (0, 16,
    0), ((29, 0, 0), (0, 20, 21), (0, -21, 20)), 0xe4, 0x2c419, 0x2300948019cc242d8f5392d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2292 : MoveTable := (.node moves3Part2290 moves3Part2291)
/-- Generated certificate helper. -/
noncomputable def moves3Part2293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2294 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2295 : MoveTable := (.node moves3Part2293 moves3Part2294)
/-- Generated certificate helper. -/
noncomputable def moves3Part2296 : MoveTable := (.node moves3Part2292 moves3Part2295)
/-- Generated certificate helper. -/
noncomputable def moves3Part2297 : MoveTable := (.node moves3Part2289 moves3Part2296)
/-- Generated certificate helper. -/
noncomputable def moves3Part2298 : MoveTable := (.node moves3Part2282 moves3Part2297)
/-- Generated certificate helper. -/
noncomputable def moves3Part2299 : MoveTable := (.node moves3Part2267 moves3Part2298)
/-- Generated certificate helper. -/
noncomputable def moves3Part2300 : MoveTable := (.node moves3Part2236 moves3Part2299)
/-- Generated certificate helper. -/
noncomputable def moves3Part2301 : MoveTable := (.node moves3Part2173 moves3Part2300)
/-- Generated certificate helper. -/
noncomputable def moves3Part2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)),
    0, 0x1942c, 0x14f038506362830c254ace4, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2303 : MoveTable := (.leaf (⟨4,
    3, (1, 0, 0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0x1cb782216353019c8241945,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2304 : MoveTable := (.node moves3Part2302 moves3Part2303)
/-- Generated certificate helper. -/
noncomputable def moves3Part2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2307 : MoveTable := (.node moves3Part2305 moves3Part2306)
/-- Generated certificate helper. -/
noncomputable def moves3Part2308 : MoveTable := (.node moves3Part2304 moves3Part2307)
/-- Generated certificate helper. -/
noncomputable def moves3Part2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2311 : MoveTable := (.node moves3Part2309 moves3Part2310)
/-- Generated certificate helper. -/
noncomputable def moves3Part2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2314 : MoveTable := (.node moves3Part2312 moves3Part2313)
/-- Generated certificate helper. -/
noncomputable def moves3Part2315 : MoveTable := (.node moves3Part2311 moves3Part2314)
/-- Generated certificate helper. -/
noncomputable def moves3Part2316 : MoveTable := (.node moves3Part2308 moves3Part2315)
/-- Generated certificate helper. -/
noncomputable def moves3Part2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2319 : MoveTable := (.node moves3Part2317 moves3Part2318)
/-- Generated certificate helper. -/
noncomputable def moves3Part2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2322 : MoveTable := (.node moves3Part2320 moves3Part2321)
/-- Generated certificate helper. -/
noncomputable def moves3Part2323 : MoveTable := (.node moves3Part2319 moves3Part2322)
/-- Generated certificate helper. -/
noncomputable def moves3Part2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2326 : MoveTable := (.node moves3Part2324 moves3Part2325)
/-- Generated certificate helper. -/
noncomputable def moves3Part2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2329 : MoveTable := (.node moves3Part2327 moves3Part2328)
/-- Generated certificate helper. -/
noncomputable def moves3Part2330 : MoveTable := (.node moves3Part2326 moves3Part2329)
/-- Generated certificate helper. -/
noncomputable def moves3Part2331 : MoveTable := (.node moves3Part2323 moves3Part2330)
/-- Generated certificate helper. -/
noncomputable def moves3Part2332 : MoveTable := (.node moves3Part2316 moves3Part2331)
/-- Generated certificate helper. -/
noncomputable def moves3Part2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2335 : MoveTable := (.node moves3Part2333 moves3Part2334)
/-- Generated certificate helper. -/
noncomputable def moves3Part2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2338 : MoveTable := (.node moves3Part2336 moves3Part2337)
/-- Generated certificate helper. -/
noncomputable def moves3Part2339 : MoveTable := (.node moves3Part2335 moves3Part2338)
/-- Generated certificate helper. -/
noncomputable def moves3Part2340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2342 : MoveTable := (.node moves3Part2340 moves3Part2341)
/-- Generated certificate helper. -/
noncomputable def moves3Part2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2345 : MoveTable := (.node moves3Part2343 moves3Part2344)
/-- Generated certificate helper. -/
noncomputable def moves3Part2346 : MoveTable := (.node moves3Part2342 moves3Part2345)
/-- Generated certificate helper. -/
noncomputable def moves3Part2347 : MoveTable := (.node moves3Part2339 moves3Part2346)
/-- Generated certificate helper. -/
noncomputable def moves3Part2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2350 : MoveTable := (.node moves3Part2348 moves3Part2349)
/-- Generated certificate helper. -/
noncomputable def moves3Part2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2353 : MoveTable := (.node moves3Part2351 moves3Part2352)
/-- Generated certificate helper. -/
noncomputable def moves3Part2354 : MoveTable := (.node moves3Part2350 moves3Part2353)
/-- Generated certificate helper. -/
noncomputable def moves3Part2355 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2357 : MoveTable := (.node moves3Part2355 moves3Part2356)
/-- Generated certificate helper. -/
noncomputable def moves3Part2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2360 : MoveTable := (.node moves3Part2358 moves3Part2359)
/-- Generated certificate helper. -/
noncomputable def moves3Part2361 : MoveTable := (.node moves3Part2357 moves3Part2360)
/-- Generated certificate helper. -/
noncomputable def moves3Part2362 : MoveTable := (.node moves3Part2354 moves3Part2361)
/-- Generated certificate helper. -/
noncomputable def moves3Part2363 : MoveTable := (.node moves3Part2347 moves3Part2362)
/-- Generated certificate helper. -/
noncomputable def moves3Part2364 : MoveTable := (.node moves3Part2332 moves3Part2363)
/-- Generated certificate helper. -/
noncomputable def moves3Part2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xe500dab311c87a63012981,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)), 0xc6, 0, 0x8661c0f1a545741115844d, 0xe9c1afbcd6c88ae63681e592b94ee9848044e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2367 : MoveTable := (.node moves3Part2365 moves3Part2366)
/-- Generated certificate helper. -/
noncomputable def moves3Part2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0,
    0xe62bd615088e8362c40069, 0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2369 : MoveTable := (.leaf (⟨10, 1, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (-4, -3, 0)), 0x87, 0, 0xc44bca7530608c10e13561,
    0x127aed06b633700cab7c5b3d508a64bbc13a01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2370 : MoveTable := (.node moves3Part2368 moves3Part2369)
/-- Generated certificate helper. -/
noncomputable def moves3Part2371 : MoveTable := (.node moves3Part2367 moves3Part2370)
/-- Generated certificate helper. -/
noncomputable def moves3Part2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0x2112840438c465a1ec525cd, 0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2374 : MoveTable := (.node moves3Part2372 moves3Part2373)
/-- Generated certificate helper. -/
noncomputable def moves3Part2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2376 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2377 : MoveTable := (.node moves3Part2375 moves3Part2376)
/-- Generated certificate helper. -/
noncomputable def moves3Part2378 : MoveTable := (.node moves3Part2374 moves3Part2377)
/-- Generated certificate helper. -/
noncomputable def moves3Part2379 : MoveTable := (.node moves3Part2371 moves3Part2378)
/-- Generated certificate helper. -/
noncomputable def moves3Part2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2382 : MoveTable := (.node moves3Part2380 moves3Part2381)
/-- Generated certificate helper. -/
noncomputable def moves3Part2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2384 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2385 : MoveTable := (.node moves3Part2383 moves3Part2384)
/-- Generated certificate helper. -/
noncomputable def moves3Part2386 : MoveTable := (.node moves3Part2382 moves3Part2385)
/-- Generated certificate helper. -/
noncomputable def moves3Part2387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2389 : MoveTable := (.node moves3Part2387 moves3Part2388)
/-- Generated certificate helper. -/
noncomputable def moves3Part2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2391 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2392 : MoveTable := (.node moves3Part2390 moves3Part2391)
/-- Generated certificate helper. -/
noncomputable def moves3Part2393 : MoveTable := (.node moves3Part2389 moves3Part2392)
/-- Generated certificate helper. -/
noncomputable def moves3Part2394 : MoveTable := (.node moves3Part2386 moves3Part2393)
/-- Generated certificate helper. -/
noncomputable def moves3Part2395 : MoveTable := (.node moves3Part2379 moves3Part2394)
/-- Generated certificate helper. -/
noncomputable def moves3Part2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2397 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2398 : MoveTable := (.node moves3Part2396 moves3Part2397)
/-- Generated certificate helper. -/
noncomputable def moves3Part2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2401 : MoveTable := (.node moves3Part2399 moves3Part2400)
/-- Generated certificate helper. -/
noncomputable def moves3Part2402 : MoveTable := (.node moves3Part2398 moves3Part2401)
/-- Generated certificate helper. -/
noncomputable def moves3Part2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2405 : MoveTable := (.node moves3Part2403 moves3Part2404)
/-- Generated certificate helper. -/
noncomputable def moves3Part2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2408 : MoveTable := (.node moves3Part2406 moves3Part2407)
/-- Generated certificate helper. -/
noncomputable def moves3Part2409 : MoveTable := (.node moves3Part2405 moves3Part2408)
/-- Generated certificate helper. -/
noncomputable def moves3Part2410 : MoveTable := (.node moves3Part2402 moves3Part2409)
/-- Generated certificate helper. -/
noncomputable def moves3Part2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2412 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2413 : MoveTable := (.node moves3Part2411 moves3Part2412)
/-- Generated certificate helper. -/
noncomputable def moves3Part2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2416 : MoveTable := (.node moves3Part2414 moves3Part2415)
/-- Generated certificate helper. -/
noncomputable def moves3Part2417 : MoveTable := (.node moves3Part2413 moves3Part2416)
/-- Generated certificate helper. -/
noncomputable def moves3Part2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2420 : MoveTable := (.node moves3Part2418 moves3Part2419)
/-- Generated certificate helper. -/
noncomputable def moves3Part2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2423 : MoveTable := (.node moves3Part2421 moves3Part2422)
/-- Generated certificate helper. -/
noncomputable def moves3Part2424 : MoveTable := (.node moves3Part2420 moves3Part2423)
/-- Generated certificate helper. -/
noncomputable def moves3Part2425 : MoveTable := (.node moves3Part2417 moves3Part2424)
/-- Generated certificate helper. -/
noncomputable def moves3Part2426 : MoveTable := (.node moves3Part2410 moves3Part2425)
/-- Generated certificate helper. -/
noncomputable def moves3Part2427 : MoveTable := (.node moves3Part2395 moves3Part2426)
/-- Generated certificate helper. -/
noncomputable def moves3Part2428 : MoveTable := (.node moves3Part2364 moves3Part2427)
/-- Generated certificate helper. -/
noncomputable def moves3Part2429 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4,
    0xa12b, 0, 0x23073cc710672ad3bcd6d4b634a4c652805ec3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2430 : MoveTable := (.leaf (⟨4, 2, (9, 0, 0), ((-15, 0,
    -8), (0, 17, 0), (8, 0, -15)), 0x93, 0x3a8c, 0, 0x24c5826e6c0a3e62e8c9bb63ea247a934a883b⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2431 : MoveTable := (.node moves3Part2429 moves3Part2430)
/-- Generated certificate helper. -/
noncomputable def moves3Part2432 : MoveTable := (.leaf (⟨0, 1, (8, 0, 0), ((15, 0, -8), (0, 17,
    0), (8, 0, 15)), 0x93, 0x3a8c, 0,
    0x26d1922c7c80abf0f84db3daa16e2c366d0834⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2433 : MoveTable := (.leaf (⟨10, 2, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (-8, -15, 0)), 0xd2, 0x1832a, 0, 0x192838602adb3322d8ef3375129a49df10eea2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2434 : MoveTable := (.node moves3Part2432 moves3Part2433)
/-- Generated certificate helper. -/
noncomputable def moves3Part2435 : MoveTable := (.node moves3Part2431 moves3Part2434)
/-- Generated certificate helper. -/
noncomputable def moves3Part2436 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 12, 12), (12, -9,
    8), (-12, -8, 9)), 0x72, 0x19942, 0,
    0x2c434490523b37677b8b3321745472cadfbc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2437 : MoveTable := (.leaf (⟨10, 7, (16, 0, 0), ((-1, -12, 12), (12,
    -9,
    -8), (12, 8, 9)), 0x72, 0x8ae2, 0, 0x43759540b0079e135845ab3234579257df33d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2438 : MoveTable := (.node moves3Part2436 moves3Part2437)
/-- Generated certificate helper. -/
noncomputable def moves3Part2439 : MoveTable := (.leaf (⟨2, 7, (16, 0, 0), ((-1, 12, -12), (12,
    -8, -9), (12, 9, 8)), 0x4e, 0x1754, 0,
    0x62505c0b1e8c4c26dc2eb1d3cd245ca4e6fb9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2440 : MoveTable := (.leaf (⟨5, 6, (1, 0, 0), ((1, -12, -12), (-12, 8,
    -9), (12, 9, -8)), 0x4e, 0x10665, 0, 0x2312c0f35db58a1925661476e67b24a4ef358⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2441 : MoveTable := (.node moves3Part2439 moves3Part2440)
/-- Generated certificate helper. -/
noncomputable def moves3Part2442 : MoveTable := (.node moves3Part2438 moves3Part2441)
/-- Generated certificate helper. -/
noncomputable def moves3Part2443 : MoveTable := (.node moves3Part2435 moves3Part2442)
/-- Generated certificate helper. -/
noncomputable def moves3Part2444 : MoveTable := (.leaf (⟨11, 11, (2, 0, 0), ((9, -12, -8), (-8,
    -12, 9), (12, 1, 12)), 0x9c,
    0x18ab, 0, 0x1a05c2eaaeddab6624376493ce8cc09e818785⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2445 : MoveTable := (.leaf (⟨7, 12, (2, 0, 0), ((9, -12,
    8), (8, 12, 9), (-12, -1, 12)), 0x9c, 0x13948, 0, 0x72790b8a6ab1b656eea4cd6227b0dcf00704a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2446 : MoveTable := (.node moves3Part2444 moves3Part2445)
/-- Generated certificate helper. -/
noncomputable def moves3Part2447 : MoveTable := (.leaf (⟨7, 9, (15, 0, 0), ((-9, 8, 12), (12, 12,
    1), (-8, 9, -12)), 0x87, 0x1a14c, 0,
    0x4fadcd39611662f70a113cce8ad72a20184fd⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2448 : MoveTable := (.leaf (⟨10, 10, (2, 0, 0), ((9, -8, 12), (-8, 9,
    12), (-12, -12, 1)), 0xb4, 0x22ec, 0, 0x180a59eadc74b3c27746385cd5c64c82d1107d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2449 : MoveTable := (.node moves3Part2447 moves3Part2448)
/-- Generated certificate helper. -/
noncomputable def moves3Part2450 : MoveTable := (.node moves3Part2446 moves3Part2449)
/-- Generated certificate helper. -/
noncomputable def moves3Part2451 : MoveTable := (.leaf (⟨9, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2,
    0x10b0b, 0, 0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2452 : MoveTable := (.leaf (⟨9, 13, (2, 0, 0), ((9, 8,
    12), (8, 9, -12), (12, -12, -1)), 0xb4, 0xb82a, 0, 0x73a928e81779e28f76610f148cd8a6daeac01⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2453 : MoveTable := (.node moves3Part2451 moves3Part2452)
/-- Generated certificate helper. -/
noncomputable def moves3Part2454 : MoveTable := (.leaf (⟨4, 14, (15, 0, 0), ((-9, -12, 8), (-12,
    1, -12), (8, -12, -9)), 0xc6, 0x14e5,
    0, 0x3065f19d1d2d7ac9c99a9b916a3b3951403a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2455 : MoveTable := (.leaf (⟨9, 12, (15, 0, 0), ((-9, -12, -8), (-8,
    12, -9), (12, -1, -12)), 0xc9, 0x1a14c, 0, 0x243ac69a2e1e4337a95bad93c0379ed8857040⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2456 : MoveTable := (.node moves3Part2454 moves3Part2455)
/-- Generated certificate helper. -/
noncomputable def moves3Part2457 : MoveTable := (.node moves3Part2453 moves3Part2456)
/-- Generated certificate helper. -/
noncomputable def moves3Part2458 : MoveTable := (.node moves3Part2450 moves3Part2457)
/-- Generated certificate helper. -/
noncomputable def moves3Part2459 : MoveTable := (.node moves3Part2443 moves3Part2458)
/-- Generated certificate helper. -/
noncomputable def moves3Part2460 : MoveTable := (.leaf (⟨8, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15,
    -8)), 0xb1, 0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2461 : MoveTable := (.leaf (⟨9, 17, (0, 2, 0),
    ((17, 0, 0), (0, -8, -15), (0, -15, 8)), 0x4e, 0x25650, 0,
    0x39ddc197c4df4b153aa99591b6220ba405a0e4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2462 : MoveTable := (.node moves3Part2460 moves3Part2461)
/-- Generated certificate helper. -/
noncomputable def moves3Part2463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2464 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2465 : MoveTable := (.node moves3Part2463 moves3Part2464)
/-- Generated certificate helper. -/
noncomputable def moves3Part2466 : MoveTable := (.node moves3Part2462 moves3Part2465)
/-- Generated certificate helper. -/
noncomputable def moves3Part2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2469 : MoveTable := (.node moves3Part2467 moves3Part2468)
/-- Generated certificate helper. -/
noncomputable def moves3Part2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2471 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2472 : MoveTable := (.node moves3Part2470 moves3Part2471)
/-- Generated certificate helper. -/
noncomputable def moves3Part2473 : MoveTable := (.node moves3Part2469 moves3Part2472)
/-- Generated certificate helper. -/
noncomputable def moves3Part2474 : MoveTable := (.node moves3Part2466 moves3Part2473)
/-- Generated certificate helper. -/
noncomputable def moves3Part2475 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2477 : MoveTable := (.node moves3Part2475 moves3Part2476)
/-- Generated certificate helper. -/
noncomputable def moves3Part2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2480 : MoveTable := (.node moves3Part2478 moves3Part2479)
/-- Generated certificate helper. -/
noncomputable def moves3Part2481 : MoveTable := (.node moves3Part2477 moves3Part2480)
/-- Generated certificate helper. -/
noncomputable def moves3Part2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2484 : MoveTable := (.node moves3Part2482 moves3Part2483)
/-- Generated certificate helper. -/
noncomputable def moves3Part2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2486 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2487 : MoveTable := (.node moves3Part2485 moves3Part2486)
/-- Generated certificate helper. -/
noncomputable def moves3Part2488 : MoveTable := (.node moves3Part2484 moves3Part2487)
/-- Generated certificate helper. -/
noncomputable def moves3Part2489 : MoveTable := (.node moves3Part2481 moves3Part2488)
/-- Generated certificate helper. -/
noncomputable def moves3Part2490 : MoveTable := (.node moves3Part2474 moves3Part2489)
/-- Generated certificate helper. -/
noncomputable def moves3Part2491 : MoveTable := (.node moves3Part2459 moves3Part2490)
/-- Generated certificate helper. -/
noncomputable def moves3Part2492 : MoveTable := (.leaf (⟨9, 0, (11, 0, 0), ((-21, -20, 0), (-20,
    21, 0), (0, 0, 29)), 0xe1, 0x2508b,
    0x109635cf292111056a01cc3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2493 : MoveTable := (.leaf (⟨4, 2, (18, 0, 0), ((21, 0, 20), (0, 29,
    0), (-20, 0,
    21)), 0x39, 0x2508b, 0x16d615d1441470246f20826, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2494 : MoveTable := (.node moves3Part2492 moves3Part2493)
/-- Generated certificate helper. -/
noncomputable def moves3Part2495 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((21,
    0, -20), (0, 29, 0), (-20, 0, -21)), 0xc6, 0x2c053, 0x1ab2b22e820ea481e320446, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2496 : MoveTable := (.leaf (⟨10, 2, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29), (20, 21, 0)), 0x78, 0x2c2c2,
    0x1ab844e55310e7a46009882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2497 : MoveTable := (.node moves3Part2495 moves3Part2496)
/-- Generated certificate helper. -/
noncomputable def moves3Part2498 : MoveTable := (.node moves3Part2494 moves3Part2497)
/-- Generated certificate helper. -/
noncomputable def moves3Part2499 : MoveTable := (.leaf (⟨11, 8, (10, 0, 0), ((3, 24, 16),
    (-16, -12, 21), (24, -11, 12)), 0x36, 0x851d, 0x1cd64064144cb395ea40520, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2500 : MoveTable := (.leaf (⟨3, 7,
    (19, 0, 0), ((-3, -24, 16), (-16, -12, -21), (24, -11, -12)), 0x36, 0x1a225,
    0x14982ce088585311a87b843, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2501 : MoveTable := (.node moves3Part2499 moves3Part2500)
/-- Generated certificate helper. -/
noncomputable def moves3Part2502 : MoveTable := (.leaf (⟨7, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63, 0x18f185a78a8b03388b12408, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2503 : MoveTable := (.leaf (⟨10, 9, (10, 0,
    0), ((3, 16, -24), (-16, 21, 12), (-24, -12, -11)), 0x1e, 0x10b0b, 0x1ec08ced546057196410128,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2504 : MoveTable := (.node moves3Part2502 moves3Part2503)
/-- Generated certificate helper. -/
noncomputable def moves3Part2505 : MoveTable := (.node moves3Part2501 moves3Part2504)
/-- Generated certificate helper. -/
noncomputable def moves3Part2506 : MoveTable := (.node moves3Part2498 moves3Part2505)
/-- Generated certificate helper. -/
noncomputable def moves3Part2507 : MoveTable := (.leaf (⟨0, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16,
    21, 12)), 0x87, 0x22ec, 0x14e2c60f410233a4cc6ac40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2508 : MoveTable := (.leaf (⟨4, 4, (10, 0, 0), ((3, -16,
    -24), (24, -12, 11), (16, 21, -12)), 0x2d, 0x1035c, 0x1ca895f02206149d8668960, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2509 : MoveTable := (.node moves3Part2507 moves3Part2508)
/-- Generated certificate helper. -/
noncomputable def moves3Part2510 : MoveTable := (.leaf (⟨11, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x18f3a830195b172cc400909, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2511 : MoveTable := (.leaf (⟨1, 6, (10, 0, 0), ((3, -24, -16), (16,
    -12, 21), (24,
    11, -12)), 0x36, 0xb82a, 0x10b692023022a624e51bc2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2512 : MoveTable := (.node moves3Part2510 moves3Part2511)
/-- Generated certificate helper. -/
noncomputable def moves3Part2513 : MoveTable := (.node moves3Part2509 moves3Part2512)
/-- Generated certificate helper. -/
noncomputable def moves3Part2514 : MoveTable := (.leaf (⟨2, 17, (8,
    0, 0), ((11, -24, -12), (12, 16, -21), (24, 3, 16)), 0x1b, 0x1d062, 0x2e629711010519da683c89,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2515 : MoveTable := (.leaf (⟨0, 15, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21), (-24, -3, 16)), 0xe4, 0x2074a,
    0x10162a0d188ee2808b8992f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2516 : MoveTable := (.node moves3Part2514 moves3Part2515)
/-- Generated certificate helper. -/
noncomputable def moves3Part2517 : MoveTable := (.leaf (⟨9, 14, (8, 0, 0), ((11, -12, -24), (-12,
    21,
    -16), (-24, -16, -3)), 0xd8, 0x284cc, 0x1226056f69a2302885441c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2518 : MoveTable := (.leaf (⟨4, 19, (8, 0,
    0), ((11, -12, 24), (24, 16, -3), (12, -21, -16)), 0x4e, 0x140cd, 0xb1b94932030788a76b224,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2519 : MoveTable := (.node moves3Part2517 moves3Part2518)
/-- Generated certificate helper. -/
noncomputable def moves3Part2520 : MoveTable := (.node moves3Part2516 moves3Part2519)
/-- Generated certificate helper. -/
noncomputable def moves3Part2521 : MoveTable := (.node moves3Part2513 moves3Part2520)
/-- Generated certificate helper. -/
noncomputable def moves3Part2522 : MoveTable := (.node moves3Part2506 moves3Part2521)
/-- Generated certificate helper. -/
noncomputable def moves3Part2523 : MoveTable := (.leaf (⟨5, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16,
    -3), (12, 21, 16)), 0xe4, 0xd898, 0xa8892742de33102e2c1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2524 : MoveTable := (.leaf (⟨9, 17, (21, 0, 0),
    ((-11, -12, -24), (-12, -21, 16), (-24, 16, 3)), 0xd8, 0x2b881, 0x1c1044aa4304b31da32260f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2525 : MoveTable := (.node moves3Part2523 moves3Part2524)
/-- Generated certificate helper. -/
noncomputable def moves3Part2526 : MoveTable := (.leaf (⟨0, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (-12, 16, 21)), 0x72,
    0x22629, 0x16051861741287944763491, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2527 : MoveTable := (.leaf (⟨3, 16, (21, 0, 0), ((-11, -24, -12),
    (-12,
    16, -21), (24, -3, -16)), 0xb1, 0x1c350, 0x4f224018296d3b0c3415d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2528 : MoveTable := (.node moves3Part2526 moves3Part2527)
/-- Generated certificate helper. -/
noncomputable def moves3Part2529 : MoveTable := (.node moves3Part2525 moves3Part2528)
/-- Generated certificate helper. -/
noncomputable def moves3Part2530 : MoveTable := (.leaf (⟨1, 23, (11, 0, 0), ((-21, 16, 12), (12,
    24, -11), (-16, -3, -24)), 0x2d, 0x282a3,
    0xc23b5691a14e8858023cb0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2531 : MoveTable := (.leaf (⟨3, 26, (11, 0, 0), ((-21, 16, -12), (-16,
    -3, 24),
    (12, 24, 11)), 0x4b, 0xc15a, 0x6579d8e5096804029219b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2532 : MoveTable := (.node moves3Part2530 moves3Part2531)
/-- Generated certificate helper. -/
noncomputable def moves3Part2533 : MoveTable := (.leaf (⟨3, 23, (18, 0,
    0), ((21, -12, -16), (-12, 11, -24), (16, 24, 3)), 0x39, 0x545c, 0x4658cea6b9288b02079205,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2534 : MoveTable := (.leaf (⟨8, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11, -24), (-16, -24, 3)), 0xc6,
    0x284cc, 0xc21ad4773509644017c085, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2535 : MoveTable := (.node moves3Part2533 moves3Part2534)
/-- Generated certificate helper. -/
noncomputable def moves3Part2536 : MoveTable := (.node moves3Part2532 moves3Part2535)
/-- Generated certificate helper. -/
noncomputable def moves3Part2537 : MoveTable := (.node moves3Part2529 moves3Part2536)
/-- Generated certificate helper. -/
noncomputable def moves3Part2538 : MoveTable := (.leaf (⟨10, 24, (11, 0, 0),
    ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881, 0xa173d492358010e2b31e08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2539 : MoveTable := (.leaf (⟨2, 22, (18, 0, 0), ((21, 12, 16), (-12,
    -11, 24), (-16, 24, 3)), 0x39, 0x4ad1,
    0x274a1ec5986a009b0244ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2540 : MoveTable := (.node moves3Part2538 moves3Part2539)
/-- Generated certificate helper. -/
noncomputable def moves3Part2541 : MoveTable := (.leaf (⟨7, 27, (18, 0, 0), ((21, 16, -12), (16,
    -3,
    24), (12, -24, -11)), 0xb4, 0x152e0, 0x644a82b7b4ce40a20830e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2542 : MoveTable := (.leaf (⟨5, 25, (18, 0,
    0), ((21, 16, 12), (12, -24, 11), (16, -3, -24)), 0xd2, 0x23151, 0x82431c07b5651a83089d26,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2543 : MoveTable := (.node moves3Part2541 moves3Part2542)
/-- Generated certificate helper. -/
noncomputable def moves3Part2544 : MoveTable := (.node moves3Part2540 moves3Part2543)
/-- Generated certificate helper. -/
noncomputable def moves3Part2545 : MoveTable := (.leaf (⟨8, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)),
    0xe4, 0x2c2c2, 0x2302080530c27525cd5a1ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2546 : MoveTable := (.leaf (⟨9, 29, (0, 16, 0), ((29, 0, 0), (0,
    20, 21), (0, 21, -20)), 0xb1, 0x2521a, 0x211110a0198e14a9ae5bd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2547 : MoveTable := (.node moves3Part2545 moves3Part2546)
/-- Generated certificate helper. -/
noncomputable def moves3Part2548 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2550 : MoveTable := (.node moves3Part2548 moves3Part2549)
/-- Generated certificate helper. -/
noncomputable def moves3Part2551 : MoveTable := (.node moves3Part2547 moves3Part2550)
/-- Generated certificate helper. -/
noncomputable def moves3Part2552 : MoveTable := (.node moves3Part2544 moves3Part2551)
/-- Generated certificate helper. -/
noncomputable def moves3Part2553 : MoveTable := (.node moves3Part2537 moves3Part2552)
/-- Generated certificate helper. -/
noncomputable def moves3Part2554 : MoveTable := (.node moves3Part2522 moves3Part2553)
/-- Generated certificate helper. -/
noncomputable def moves3Part2555 : MoveTable := (.node moves3Part2491 moves3Part2554)
/-- Generated certificate helper. -/
noncomputable def moves3Part2556 : MoveTable := (.node moves3Part2428 moves3Part2555)
/-- Generated certificate helper. -/
noncomputable def moves3Part2557 : MoveTable := (.node moves3Part2301 moves3Part2556)
/-- Generated certificate helper. -/
noncomputable def moves3Part2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665,
    0x10d0ac714be0a28806638e4, 0x2997467d61f850e07bd3ecd2092805d5584966⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2559 : MoveTable := (.leaf (⟨0, 2, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x14f60a20439b0098a359127,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2560 : MoveTable := (.node moves3Part2558 moves3Part2559)
/-- Generated certificate helper. -/
noncomputable def moves3Part2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2562 : MoveTable := (.leaf (⟨2, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x1cb6452f801a120c473150a,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2563 : MoveTable := (.node moves3Part2561 moves3Part2562)
/-- Generated certificate helper. -/
noncomputable def moves3Part2564 : MoveTable := (.node moves3Part2560 moves3Part2563)
/-- Generated certificate helper. -/
noncomputable def moves3Part2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2567 : MoveTable := (.node moves3Part2565 moves3Part2566)
/-- Generated certificate helper. -/
noncomputable def moves3Part2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2570 : MoveTable := (.node moves3Part2568 moves3Part2569)
/-- Generated certificate helper. -/
noncomputable def moves3Part2571 : MoveTable := (.node moves3Part2567 moves3Part2570)
/-- Generated certificate helper. -/
noncomputable def moves3Part2572 : MoveTable := (.node moves3Part2564 moves3Part2571)
/-- Generated certificate helper. -/
noncomputable def moves3Part2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2575 : MoveTable := (.node moves3Part2573 moves3Part2574)
/-- Generated certificate helper. -/
noncomputable def moves3Part2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2578 : MoveTable := (.node moves3Part2576 moves3Part2577)
/-- Generated certificate helper. -/
noncomputable def moves3Part2579 : MoveTable := (.node moves3Part2575 moves3Part2578)
/-- Generated certificate helper. -/
noncomputable def moves3Part2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2582 : MoveTable := (.node moves3Part2580 moves3Part2581)
/-- Generated certificate helper. -/
noncomputable def moves3Part2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2585 : MoveTable := (.node moves3Part2583 moves3Part2584)
/-- Generated certificate helper. -/
noncomputable def moves3Part2586 : MoveTable := (.node moves3Part2582 moves3Part2585)
/-- Generated certificate helper. -/
noncomputable def moves3Part2587 : MoveTable := (.node moves3Part2579 moves3Part2586)
/-- Generated certificate helper. -/
noncomputable def moves3Part2588 : MoveTable := (.node moves3Part2572 moves3Part2587)
/-- Generated certificate helper. -/
noncomputable def moves3Part2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2591 : MoveTable := (.node moves3Part2589 moves3Part2590)
/-- Generated certificate helper. -/
noncomputable def moves3Part2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2594 : MoveTable := (.node moves3Part2592 moves3Part2593)
/-- Generated certificate helper. -/
noncomputable def moves3Part2595 : MoveTable := (.node moves3Part2591 moves3Part2594)
/-- Generated certificate helper. -/
noncomputable def moves3Part2596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2598 : MoveTable := (.node moves3Part2596 moves3Part2597)
/-- Generated certificate helper. -/
noncomputable def moves3Part2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2601 : MoveTable := (.node moves3Part2599 moves3Part2600)
/-- Generated certificate helper. -/
noncomputable def moves3Part2602 : MoveTable := (.node moves3Part2598 moves3Part2601)
/-- Generated certificate helper. -/
noncomputable def moves3Part2603 : MoveTable := (.node moves3Part2595 moves3Part2602)
/-- Generated certificate helper. -/
noncomputable def moves3Part2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2606 : MoveTable := (.node moves3Part2604 moves3Part2605)
/-- Generated certificate helper. -/
noncomputable def moves3Part2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2608 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2609 : MoveTable := (.node moves3Part2607 moves3Part2608)
/-- Generated certificate helper. -/
noncomputable def moves3Part2610 : MoveTable := (.node moves3Part2606 moves3Part2609)
/-- Generated certificate helper. -/
noncomputable def moves3Part2611 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2613 : MoveTable := (.node moves3Part2611 moves3Part2612)
/-- Generated certificate helper. -/
noncomputable def moves3Part2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2616 : MoveTable := (.node moves3Part2614 moves3Part2615)
/-- Generated certificate helper. -/
noncomputable def moves3Part2617 : MoveTable := (.node moves3Part2613 moves3Part2616)
/-- Generated certificate helper. -/
noncomputable def moves3Part2618 : MoveTable := (.node moves3Part2610 moves3Part2617)
/-- Generated certificate helper. -/
noncomputable def moves3Part2619 : MoveTable := (.node moves3Part2603 moves3Part2618)
/-- Generated certificate helper. -/
noncomputable def moves3Part2620 : MoveTable := (.node moves3Part2588 moves3Part2619)
/-- Generated certificate helper. -/
noncomputable def moves3Part2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0), ((-3, -4, 0), (0,
    0, 5), (4, -3, 0)), 0x2d, 0, 0xa71816d2190e4be1113141,
    0xc8c5af949e9a649d022803e75b32af7513e21⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3),
    (0, 5, 0)), 0x36, 0, 0xe67104a0ade5645b048c08, 0xa4d2eb6a5f6a619c1789a7823b9e622990c13⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2623 : MoveTable := (.node moves3Part2621 moves3Part2622)
/-- Generated certificate helper. -/
noncomputable def moves3Part2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4, 0, -3)), 0x93, 0,
    0x862a923780ec8a20e6882b, 0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0),
    ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0xe652c8573c418c18d02503,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2626 : MoveTable := (.node moves3Part2624 moves3Part2625)
/-- Generated certificate helper. -/
noncomputable def moves3Part2627 : MoveTable := (.node moves3Part2623 moves3Part2626)
/-- Generated certificate helper. -/
noncomputable def moves3Part2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, 3, 4)), 0x1b, 0, 0x23001ca2098835bd0c4a9ae,
    0x3bc200274086b8a4b26a8ce7d6d366750a62fb⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x21120c26288074316f729a9,
    0x39d1ad0209c80339aa2ca29d4199b4df5de2f4⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2630 : MoveTable := (.node moves3Part2628 moves3Part2629)
/-- Generated certificate helper. -/
noncomputable def moves3Part2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2633 : MoveTable := (.node moves3Part2631 moves3Part2632)
/-- Generated certificate helper. -/
noncomputable def moves3Part2634 : MoveTable := (.node moves3Part2630 moves3Part2633)
/-- Generated certificate helper. -/
noncomputable def moves3Part2635 : MoveTable := (.node moves3Part2627 moves3Part2634)
/-- Generated certificate helper. -/
noncomputable def moves3Part2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2638 : MoveTable := (.node moves3Part2636 moves3Part2637)
/-- Generated certificate helper. -/
noncomputable def moves3Part2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2641 : MoveTable := (.node moves3Part2639 moves3Part2640)
/-- Generated certificate helper. -/
noncomputable def moves3Part2642 : MoveTable := (.node moves3Part2638 moves3Part2641)
/-- Generated certificate helper. -/
noncomputable def moves3Part2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2645 : MoveTable := (.node moves3Part2643 moves3Part2644)
/-- Generated certificate helper. -/
noncomputable def moves3Part2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2648 : MoveTable := (.node moves3Part2646 moves3Part2647)
/-- Generated certificate helper. -/
noncomputable def moves3Part2649 : MoveTable := (.node moves3Part2645 moves3Part2648)
/-- Generated certificate helper. -/
noncomputable def moves3Part2650 : MoveTable := (.node moves3Part2642 moves3Part2649)
/-- Generated certificate helper. -/
noncomputable def moves3Part2651 : MoveTable := (.node moves3Part2635 moves3Part2650)
/-- Generated certificate helper. -/
noncomputable def moves3Part2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2654 : MoveTable := (.node moves3Part2652 moves3Part2653)
/-- Generated certificate helper. -/
noncomputable def moves3Part2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2657 : MoveTable := (.node moves3Part2655 moves3Part2656)
/-- Generated certificate helper. -/
noncomputable def moves3Part2658 : MoveTable := (.node moves3Part2654 moves3Part2657)
/-- Generated certificate helper. -/
noncomputable def moves3Part2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2661 : MoveTable := (.node moves3Part2659 moves3Part2660)
/-- Generated certificate helper. -/
noncomputable def moves3Part2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2664 : MoveTable := (.node moves3Part2662 moves3Part2663)
/-- Generated certificate helper. -/
noncomputable def moves3Part2665 : MoveTable := (.node moves3Part2661 moves3Part2664)
/-- Generated certificate helper. -/
noncomputable def moves3Part2666 : MoveTable := (.node moves3Part2658 moves3Part2665)
/-- Generated certificate helper. -/
noncomputable def moves3Part2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2669 : MoveTable := (.node moves3Part2667 moves3Part2668)
/-- Generated certificate helper. -/
noncomputable def moves3Part2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2672 : MoveTable := (.node moves3Part2670 moves3Part2671)
/-- Generated certificate helper. -/
noncomputable def moves3Part2673 : MoveTable := (.node moves3Part2669 moves3Part2672)
/-- Generated certificate helper. -/
noncomputable def moves3Part2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2676 : MoveTable := (.node moves3Part2674 moves3Part2675)
/-- Generated certificate helper. -/
noncomputable def moves3Part2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2679 : MoveTable := (.node moves3Part2677 moves3Part2678)
/-- Generated certificate helper. -/
noncomputable def moves3Part2680 : MoveTable := (.node moves3Part2676 moves3Part2679)
/-- Generated certificate helper. -/
noncomputable def moves3Part2681 : MoveTable := (.node moves3Part2673 moves3Part2680)
/-- Generated certificate helper. -/
noncomputable def moves3Part2682 : MoveTable := (.node moves3Part2666 moves3Part2681)
/-- Generated certificate helper. -/
noncomputable def moves3Part2683 : MoveTable := (.node moves3Part2651 moves3Part2682)
/-- Generated certificate helper. -/
noncomputable def moves3Part2684 : MoveTable := (.node moves3Part2620 moves3Part2683)
/-- Generated certificate helper. -/
noncomputable def moves3Part2685 : MoveTable := (.leaf (⟨10, 0, (9,
    0, 0), ((-15, -8, 0), (-8, 15, 0), (0, 0, 17)), 0xe1, 0x11163, 0,
    0x2117b8e608a53a579dde96a6b085ce10905ae3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2686 : MoveTable := (.leaf (⟨3, 1, (9, 0, 0), ((-15, 0, -8), (0, 17,
    0), (-8, 0, 15)), 0xc6, 0x3855, 0, 0x26d5024f64483ee6c9c1f9736e0572d15a045a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2687 : MoveTable := (.node moves3Part2685 moves3Part2686)
/-- Generated certificate helper. -/
noncomputable def moves3Part2688 : MoveTable := (.leaf (⟨9, 3, (8, 0, 0), ((15, 0, -8), (-8, 0,
    -15), (0, 17, 0)), 0xc9, 0xaa1c, 0,
    0x1ee121b064429a709b2eabdb2cf234eeac8078⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2689 : MoveTable := (.leaf (⟨7, 0, (9, 0, 0), ((-15, 8, 0), (-8, -15,
    0), (0, 0, 17)), 0x1e, 0xa760, 0, 0x23094c22399ee5ab7ae769542738215ac1dae0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2690 : MoveTable := (.node moves3Part2688 moves3Part2689)
/-- Generated certificate helper. -/
noncomputable def moves3Part2691 : MoveTable := (.node moves3Part2687 moves3Part2690)
/-- Generated certificate helper. -/
noncomputable def moves3Part2692 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 12, 12), (-12, 9,
    -8), (-12, -8, 9)), 0xd8, 0x1b1a, 0,
    0x62b3a8a604e0c4ea98c16d418ba23ef2de79d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2693 : MoveTable := (.leaf (⟨8, 6, (1, 0, 0), ((1, 12, -12), (-12, -8,
    -9), (12, -9, -8)), 0xe4, 0x2a63, 0, 0x616d4d703c4b8515964a28292c999ddbc735d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2694 : MoveTable := (.node moves3Part2692 moves3Part2693)
/-- Generated certificate helper. -/
noncomputable def moves3Part2695 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -12, 12), (-12, 8,
    9), (12, 9, 8)), 0x1b, 0x270d, 0,
    0x61589e0b9aad4464ccaa90db8f34d885eeb98⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2696 : MoveTable := (.leaf (⟨9, 5, (16, 0, 0), ((-1, 12, 12), (-12,
    -9,
    8), (12, -8, 9)), 0x8d, 0x1942c, 0, 0x21a43226a18995cf3edb66662aa2d06e76f5⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2697 : MoveTable := (.node moves3Part2695 moves3Part2696)
/-- Generated certificate helper. -/
noncomputable def moves3Part2698 : MoveTable := (.node moves3Part2694 moves3Part2697)
/-- Generated certificate helper. -/
noncomputable def moves3Part2699 : MoveTable := (.node moves3Part2691 moves3Part2698)
/-- Generated certificate helper. -/
noncomputable def moves3Part2700 : MoveTable := (.leaf (⟨10, 8, (15, 0, 0), ((-9, 12, 8), (12, 1,
    12), (8, 12, -9)), 0xc6, 0xb82a, 0,
    0x1c13ce89b5e59d55a85762523f10d818b10f86⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2701 : MoveTable := (.leaf (⟨3, 11, (2, 0, 0), ((9, -12, 8), (-8, -12,
    -9), (12, 1, -12)), 0x63, 0x8953, 0, 0xd82d57dd74ecd891e993299d941610f1f025⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2702 : MoveTable := (.node moves3Part2700 moves3Part2701)
/-- Generated certificate helper. -/
noncomputable def moves3Part2703 : MoveTable := (.leaf (⟨9, 11, (2, 0, 0), ((9, -8, -12), (-8, 9,
    -12), (12, 12, 1)), 0xb4, 0x851d, 0,
    0xdbd56e8695b89ad2ca49da60ef9a18208cbc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2704 : MoveTable := (.leaf (⟨4, 13, (2, 0, 0), ((9, -8, 12), (8, -9,
    -12), (12, 12, -1)), 0x4b, 0x1942c, 0, 0x263de605a3aa443d983df8ab6a29334520ac1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2705 : MoveTable := (.node moves3Part2703 moves3Part2704)
/-- Generated certificate helper. -/
noncomputable def moves3Part2706 : MoveTable := (.node moves3Part2702 moves3Part2705)
/-- Generated certificate helper. -/
noncomputable def moves3Part2707 : MoveTable := (.leaf (⟨5, 15, (2, 0, 0), ((9, 8, -12), (12, -12,
    1), (8, 9, 12)), 0xd2, 0x10b0b, 0,
    0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2708 : MoveTable := (.leaf (⟨1, 15, (15, 0, 0), ((-9, -8, -12), (-12,
    12, 1), (-8, -9, 12)), 0x78, 0x2a63, 0, 0x51c1acc6a33be9d5a754b21bc909ae97e2420⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2709 : MoveTable := (.node moves3Part2707 moves3Part2708)
/-- Generated certificate helper. -/
noncomputable def moves3Part2710 : MoveTable := (.leaf (⟨7, 11, (2, 0, 0), ((9, 12, -8), (-8, 12,
    9), (12, -1, 12)), 0xc9, 0x86ac, 0,
    0xd76abbba970924dd892d97a302a30f328783⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2711 : MoveTable := (.leaf (⟨4, 11, (15, 0, 0), ((-9, -12, -8), (8,
    -12,
    9), (-12, 1, 12)), 0x36, 0x1754, 0, 0x1a0d3b7555e0b4cba62473643c58652672f023⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2712 : MoveTable := (.node moves3Part2710 moves3Part2711)
/-- Generated certificate helper. -/
noncomputable def moves3Part2713 : MoveTable := (.node moves3Part2709 moves3Part2712)
/-- Generated certificate helper. -/
noncomputable def moves3Part2714 : MoveTable := (.node moves3Part2706 moves3Part2713)
/-- Generated certificate helper. -/
noncomputable def moves3Part2715 : MoveTable := (.node moves3Part2699 moves3Part2714)
/-- Generated certificate helper. -/
noncomputable def moves3Part2716 : MoveTable := (.leaf (⟨11, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)),
    0xb1, 0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2717 : MoveTable := (.leaf (⟨10, 17, (0, 8, 0),
    ((17, 0, 0), (0, 15, -8), (0, -8, -15)), 0x27, 0x254c1, 0,
    0x39dbce14dbd98d18b9b2935139a01ca213ac88⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2718 : MoveTable := (.node moves3Part2716 moves3Part2717)
/-- Generated certificate helper. -/
noncomputable def moves3Part2719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2720 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2721 : MoveTable := (.node moves3Part2719 moves3Part2720)
/-- Generated certificate helper. -/
noncomputable def moves3Part2722 : MoveTable := (.node moves3Part2718 moves3Part2721)
/-- Generated certificate helper. -/
noncomputable def moves3Part2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2725 : MoveTable := (.node moves3Part2723 moves3Part2724)
/-- Generated certificate helper. -/
noncomputable def moves3Part2726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2727 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2728 : MoveTable := (.node moves3Part2726 moves3Part2727)
/-- Generated certificate helper. -/
noncomputable def moves3Part2729 : MoveTable := (.node moves3Part2725 moves3Part2728)
/-- Generated certificate helper. -/
noncomputable def moves3Part2730 : MoveTable := (.node moves3Part2722 moves3Part2729)
/-- Generated certificate helper. -/
noncomputable def moves3Part2731 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2733 : MoveTable := (.node moves3Part2731 moves3Part2732)
/-- Generated certificate helper. -/
noncomputable def moves3Part2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2736 : MoveTable := (.node moves3Part2734 moves3Part2735)
/-- Generated certificate helper. -/
noncomputable def moves3Part2737 : MoveTable := (.node moves3Part2733 moves3Part2736)
/-- Generated certificate helper. -/
noncomputable def moves3Part2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2740 : MoveTable := (.node moves3Part2738 moves3Part2739)
/-- Generated certificate helper. -/
noncomputable def moves3Part2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2742 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2743 : MoveTable := (.node moves3Part2741 moves3Part2742)
/-- Generated certificate helper. -/
noncomputable def moves3Part2744 : MoveTable := (.node moves3Part2740 moves3Part2743)
/-- Generated certificate helper. -/
noncomputable def moves3Part2745 : MoveTable := (.node moves3Part2737 moves3Part2744)
/-- Generated certificate helper. -/
noncomputable def moves3Part2746 : MoveTable := (.node moves3Part2730 moves3Part2745)
/-- Generated certificate helper. -/
noncomputable def moves3Part2747 : MoveTable := (.node moves3Part2715 moves3Part2746)
/-- Generated certificate helper. -/
noncomputable def moves3Part2748 : MoveTable := (.leaf (⟨10, 0, (18, 0, 0), ((21, 20, 0), (20,
    -21, 0), (0, 0, 29)), 0xb4, 0x2c053,
    0x1286b1ee216300894b018e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2749 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((21, 0, 20), (0, 29,
    0), (20, 0,
    -21)), 0x6c, 0x2c053, 0x14c691f04c5660206e28447, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2750 : MoveTable := (.node moves3Part2748 moves3Part2749)
/-- Generated certificate helper. -/
noncomputable def moves3Part2751 : MoveTable := (.leaf (⟨9, 3, (11, 0, 0),
    ((-21, 0, 20), (20, 0, 21), (0, 29, 0)), 0x9c, 0x2c419, 0x1cf3a22a82cc96898128064, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2752 : MoveTable := (.leaf (⟨7, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650,
    0x1098c0857b9ac52c22198e0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2753 : MoveTable := (.node moves3Part2751 moves3Part2752)
/-- Generated certificate helper. -/
noncomputable def moves3Part2754 : MoveTable := (.node moves3Part2750 moves3Part2753)
/-- Generated certificate helper. -/
noncomputable def moves3Part2755 : MoveTable := (.leaf (⟨0, 10, (10, 0, 0), ((3, 24, 16),
    (-24, 11, -12), (16, 12, -21)), 0xc6, 0x1a14c, 0x18874427040c92154f68d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2756 : MoveTable := (.leaf (⟨8, 6,
    (19, 0, 0), ((-3, -24, 16), (-16, -12, -21), (-24, 11, 12)), 0x63, 0x1942c,
    0x1688a8c0809a43958973c23, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2757 : MoveTable := (.node moves3Part2755 moves3Part2756)
/-- Generated certificate helper. -/
noncomputable def moves3Part2758 : MoveTable := (.leaf (⟨11, 10, (10, 0, 0), ((3, 16, 24), (-24,
    -12,
    11), (16, -21, 12)), 0xd2, 0x13a21, 0x10c081c68a4f0228af1b44b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2759 : MoveTable := (.leaf (⟨2, 8, (19, 0, 0),
    ((-3, -16, 24), (16, -21, -12), (-24, -12, -11)), 0x4b, 0x8953, 0x1cd10ccc5c22479d4508109,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2760 : MoveTable := (.node moves3Part2758 moves3Part2759)
/-- Generated certificate helper. -/
noncomputable def moves3Part2761 : MoveTable := (.node moves3Part2757 moves3Part2760)
/-- Generated certificate helper. -/
noncomputable def moves3Part2762 : MoveTable := (.node moves3Part2754 moves3Part2761)
/-- Generated certificate helper. -/
noncomputable def moves3Part2763 : MoveTable := (.leaf (⟨3, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16,
    21, 12)), 0xd2, 0x14e5, 0x16f2422e49443320ed62820, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2764 : MoveTable := (.leaf (⟨9, 7, (10, 0, 0), ((3, -16,
    -24), (16, 21, -12), (-24, 12, -11)), 0x4b, 0x1a14c, 0x14989d902ac206990470de2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2765 : MoveTable := (.node moves3Part2763 moves3Part2764)
/-- Generated certificate helper. -/
noncomputable def moves3Part2766 : MoveTable := (.leaf (⟨4, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x10c3241009dd153c8510d6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2767 : MoveTable := (.leaf (⟨4, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21), (-24,
    -11, 12)), 0x9c, 0x8ae2, 0x1cd59a2220e0c53ca702428, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2768 : MoveTable := (.node moves3Part2766 moves3Part2767)
/-- Generated certificate helper. -/
noncomputable def moves3Part2769 : MoveTable := (.node moves3Part2765 moves3Part2768)
/-- Generated certificate helper. -/
noncomputable def moves3Part2770 : MoveTable := (.leaf (⟨10, 12, (8,
    0, 0), ((11, -24, -12), (-24, -3, -16), (-12, -16, 21)), 0xd8, 0xc4e8,
    0x6c73d30009a5091068a8eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2771 : MoveTable := (.leaf (⟨7, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21), (24,
    3, -16)), 0xb1, 0x28711, 0x1226ae2c184cf200aa81d0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2772 : MoveTable := (.node moves3Part2770 moves3Part2771)
/-- Generated certificate helper. -/
noncomputable def moves3Part2773 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0),
    ((11, -12, -24), (12, -21, 16), (24, 16, 3)), 0x27, 0x2b214, 0x1c158988516201b4e67c124, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2774 : MoveTable := (.leaf (⟨4, 17, (21, 0, 0), ((-11, 12, -24), (-12,
    21, 16), (-24, -16, 3)), 0x8d, 0x1d284,
    0x2e12d0c2a81168cc77a604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2775 : MoveTable := (.node moves3Part2773 moves3Part2774)
/-- Generated certificate helper. -/
noncomputable def moves3Part2776 : MoveTable := (.node moves3Part2772 moves3Part2775)
/-- Generated certificate helper. -/
noncomputable def moves3Part2777 : MoveTable := (.node moves3Part2769 moves3Part2776)
/-- Generated certificate helper. -/
noncomputable def moves3Part2778 : MoveTable := (.node moves3Part2762 moves3Part2777)
/-- Generated certificate helper. -/
noncomputable def moves3Part2779 : MoveTable := (.leaf (⟨4, 13, (8, 0, 0),
    ((11, 12, -24), (-24, 16, -3), (12, 21, 16)), 0x1b, 0x15843, 0x6d885c47b10029c493414b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2780 : MoveTable := (.leaf (⟨6, 16, (21, 0, 0), ((-11, -12, -24),
    (-12, -21, 16), (24, -16, -3)), 0x8d, 0x23a42,
    0x1e20408b4b42a399832a22e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2781 : MoveTable := (.node moves3Part2779 moves3Part2780)
/-- Generated certificate helper. -/
noncomputable def moves3Part2782 : MoveTable := (.leaf (⟨6, 17, (8, 0, 0), ((11, 24, -12), (12,
    -16,
    -21), (24, -3, 16)), 0xb1, 0x2b460, 0x1c1414405c58a698674bc90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2783 : MoveTable := (.leaf (⟨11, 17, (21, 0,
    0), ((-11, -24, -12), (-12, 16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x2e2a0028ad4c334e3491f0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2784 : MoveTable := (.node moves3Part2782 moves3Part2783)
/-- Generated certificate helper. -/
noncomputable def moves3Part2785 : MoveTable := (.node moves3Part2781 moves3Part2784)
/-- Generated certificate helper. -/
noncomputable def moves3Part2786 : MoveTable := (.leaf (⟨10, 20, (18, 0, 0), ((21, -16, -12),
    (-16, -3, -24), (-12, -24,
    11)), 0xb4, 0x29622, 0xe02a50a131cd88de132c90, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2787 : MoveTable := (.leaf (⟨7, 21, (11, 0, 0), ((-21, 16,
    -12), (16, 3, -24), (-12, -24, -11)), 0xb4, 0x14741, 0x6411696858f1c04e39551, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2788 : MoveTable := (.node moves3Part2786 moves3Part2787)
/-- Generated certificate helper. -/
noncomputable def moves3Part2789 : MoveTable := (.leaf (⟨6, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x64848f4316d8386251e25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2790 : MoveTable := (.leaf (⟨3, 27, (18, 0, 0), ((21, -12, 16), (16,
    24, -3), (12,
    -11, -24)), 0x9c, 0x2a644, 0x830bd265396d44440640a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2791 : MoveTable := (.node moves3Part2789 moves3Part2790)
/-- Generated certificate helper. -/
noncomputable def moves3Part2792 : MoveTable := (.node moves3Part2788 moves3Part2791)
/-- Generated certificate helper. -/
noncomputable def moves3Part2793 : MoveTable := (.node moves3Part2785 moves3Part2792)
/-- Generated certificate helper. -/
noncomputable def moves3Part2794 : MoveTable := (.leaf (⟨9,
    24, (11, 0, 0), ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881,
    0xa173d492358010e2b31e08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2795 : MoveTable := (.leaf (⟨1, 20, (11, 0, 0), ((-21, -12, -16), (16,
    -24, -3),
    (12, 11, -24)), 0x36, 0xd898, 0x7629a97144808df1240cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2796 : MoveTable := (.node moves3Part2794 moves3Part2795)
/-- Generated certificate helper. -/
noncomputable def moves3Part2797 : MoveTable := (.leaf (⟨0, 21, (11, 0,
    0), ((-21, -16, 12), (16, -3, 24), (-12, 24, 11)), 0x1e, 0x1422b, 0x67b02d4ac8870a038a8a7,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2798 : MoveTable := (.leaf (⟨7, 22, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11), (-16, 3, 24)), 0x2d, 0x2074a,
    0xe17ad234298603450891c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2799 : MoveTable := (.node moves3Part2797 moves3Part2798)
/-- Generated certificate helper. -/
noncomputable def moves3Part2800 : MoveTable := (.node moves3Part2796 moves3Part2799)
/-- Generated certificate helper. -/
noncomputable def moves3Part2801 : MoveTable := (.leaf (⟨11, 28, (0, 13, 0), ((29, 0, 0), (0,
    -20, 21), (0, 21, 20)), 0x4e, 0x2521a, 0x211308672002563d0b6b92a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2802 : MoveTable := (.leaf (⟨10, 29, (0,
    11, 0), ((29, 0, 0), (0, -21, 20), (0, 20, 21)), 0xd8, 0x25650, 0x2110188111ca35392d42d8f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2803 : MoveTable := (.node moves3Part2801 moves3Part2802)
/-- Generated certificate helper. -/
noncomputable def moves3Part2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2806 : MoveTable := (.node moves3Part2804 moves3Part2805)
/-- Generated certificate helper. -/
noncomputable def moves3Part2807 : MoveTable := (.node moves3Part2803 moves3Part2806)
/-- Generated certificate helper. -/
noncomputable def moves3Part2808 : MoveTable := (.node moves3Part2800 moves3Part2807)
/-- Generated certificate helper. -/
noncomputable def moves3Part2809 : MoveTable := (.node moves3Part2793 moves3Part2808)
/-- Generated certificate helper. -/
noncomputable def moves3Part2810 : MoveTable := (.node moves3Part2778 moves3Part2809)
/-- Generated certificate helper. -/
noncomputable def moves3Part2811 : MoveTable := (.node moves3Part2747 moves3Part2810)
/-- Generated certificate helper. -/
noncomputable def moves3Part2812 : MoveTable := (.node moves3Part2684 moves3Part2811)
/-- Generated certificate helper. -/
noncomputable def moves3Part2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2,
    1, -2)), 0, 0x86ac, 0x12c1287043a2b204076bcc5, 0x2b87c25c69ba41647adbaec28509059748cd47⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2814 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115,
    0x14f60a20439b0098a359127, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2815 : MoveTable := (.node moves3Part2813 moves3Part2814)
/-- Generated certificate helper. -/
noncomputable def moves3Part2816 : MoveTable := (.leaf (⟨4, 2,
    (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x1ea8a18d1400e094c322ce9,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1, 2, 2), (-2, 2, -1),
    (-2, -1, 2)), 0, 0x8953, 0x12c5c5c880d4238024299ed,
    0x2b8274cde4a0f65ddbd0f22a2ec04a0253aa71⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2818 : MoveTable := (.node moves3Part2816 moves3Part2817)
/-- Generated certificate helper. -/
noncomputable def moves3Part2819 : MoveTable := (.node moves3Part2815 moves3Part2818)
/-- Generated certificate helper. -/
noncomputable def moves3Part2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2822 : MoveTable := (.node moves3Part2820 moves3Part2821)
/-- Generated certificate helper. -/
noncomputable def moves3Part2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2825 : MoveTable := (.node moves3Part2823 moves3Part2824)
/-- Generated certificate helper. -/
noncomputable def moves3Part2826 : MoveTable := (.node moves3Part2822 moves3Part2825)
/-- Generated certificate helper. -/
noncomputable def moves3Part2827 : MoveTable := (.node moves3Part2819 moves3Part2826)
/-- Generated certificate helper. -/
noncomputable def moves3Part2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2830 : MoveTable := (.node moves3Part2828 moves3Part2829)
/-- Generated certificate helper. -/
noncomputable def moves3Part2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2833 : MoveTable := (.node moves3Part2831 moves3Part2832)
/-- Generated certificate helper. -/
noncomputable def moves3Part2834 : MoveTable := (.node moves3Part2830 moves3Part2833)
/-- Generated certificate helper. -/
noncomputable def moves3Part2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2837 : MoveTable := (.node moves3Part2835 moves3Part2836)
/-- Generated certificate helper. -/
noncomputable def moves3Part2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2840 : MoveTable := (.node moves3Part2838 moves3Part2839)
/-- Generated certificate helper. -/
noncomputable def moves3Part2841 : MoveTable := (.node moves3Part2837 moves3Part2840)
/-- Generated certificate helper. -/
noncomputable def moves3Part2842 : MoveTable := (.node moves3Part2834 moves3Part2841)
/-- Generated certificate helper. -/
noncomputable def moves3Part2843 : MoveTable := (.node moves3Part2827 moves3Part2842)
/-- Generated certificate helper. -/
noncomputable def moves3Part2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2846 : MoveTable := (.node moves3Part2844 moves3Part2845)
/-- Generated certificate helper. -/
noncomputable def moves3Part2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2849 : MoveTable := (.node moves3Part2847 moves3Part2848)
/-- Generated certificate helper. -/
noncomputable def moves3Part2850 : MoveTable := (.node moves3Part2846 moves3Part2849)
/-- Generated certificate helper. -/
noncomputable def moves3Part2851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2853 : MoveTable := (.node moves3Part2851 moves3Part2852)
/-- Generated certificate helper. -/
noncomputable def moves3Part2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2856 : MoveTable := (.node moves3Part2854 moves3Part2855)
/-- Generated certificate helper. -/
noncomputable def moves3Part2857 : MoveTable := (.node moves3Part2853 moves3Part2856)
/-- Generated certificate helper. -/
noncomputable def moves3Part2858 : MoveTable := (.node moves3Part2850 moves3Part2857)
/-- Generated certificate helper. -/
noncomputable def moves3Part2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2861 : MoveTable := (.node moves3Part2859 moves3Part2860)
/-- Generated certificate helper. -/
noncomputable def moves3Part2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2864 : MoveTable := (.node moves3Part2862 moves3Part2863)
/-- Generated certificate helper. -/
noncomputable def moves3Part2865 : MoveTable := (.node moves3Part2861 moves3Part2864)
/-- Generated certificate helper. -/
noncomputable def moves3Part2866 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2868 : MoveTable := (.node moves3Part2866 moves3Part2867)
/-- Generated certificate helper. -/
noncomputable def moves3Part2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2871 : MoveTable := (.node moves3Part2869 moves3Part2870)
/-- Generated certificate helper. -/
noncomputable def moves3Part2872 : MoveTable := (.node moves3Part2868 moves3Part2871)
/-- Generated certificate helper. -/
noncomputable def moves3Part2873 : MoveTable := (.node moves3Part2865 moves3Part2872)
/-- Generated certificate helper. -/
noncomputable def moves3Part2874 : MoveTable := (.node moves3Part2858 moves3Part2873)
/-- Generated certificate helper. -/
noncomputable def moves3Part2875 : MoveTable := (.node moves3Part2843 moves3Part2874)
/-- Generated certificate helper. -/
noncomputable def moves3Part2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0xa408928399ac5aa30039e3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x8549c2d131065c5507006f, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2878 : MoveTable := (.node moves3Part2876 moves3Part2877)
/-- Generated certificate helper. -/
noncomputable def moves3Part2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0,
    0xe62bd615088e8362c40069, 0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2880 : MoveTable := (.leaf (⟨11, 2, (2, 0,
    0), ((3, -4, 0), (0, 0, 5), (-4, -3, 0)), 0x78, 0, 0xa7720c46ac038c1e90a982,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2881 : MoveTable := (.node moves3Part2879 moves3Part2880)
/-- Generated certificate helper. -/
noncomputable def moves3Part2882 : MoveTable := (.node moves3Part2878 moves3Part2881)
/-- Generated certificate helper. -/
noncomputable def moves3Part2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x21109cc30148273549621eb,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)), 0x1b, 0, 0x2303002438865729a94316f, 0x3bc014c20a543442645b1e7a3a57c363badb3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2885 : MoveTable := (.node moves3Part2883 moves3Part2884)
/-- Generated certificate helper. -/
noncomputable def moves3Part2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2887 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2888 : MoveTable := (.node moves3Part2886 moves3Part2887)
/-- Generated certificate helper. -/
noncomputable def moves3Part2889 : MoveTable := (.node moves3Part2885 moves3Part2888)
/-- Generated certificate helper. -/
noncomputable def moves3Part2890 : MoveTable := (.node moves3Part2882 moves3Part2889)
/-- Generated certificate helper. -/
noncomputable def moves3Part2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2893 : MoveTable := (.node moves3Part2891 moves3Part2892)
/-- Generated certificate helper. -/
noncomputable def moves3Part2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2895 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2896 : MoveTable := (.node moves3Part2894 moves3Part2895)
/-- Generated certificate helper. -/
noncomputable def moves3Part2897 : MoveTable := (.node moves3Part2893 moves3Part2896)
/-- Generated certificate helper. -/
noncomputable def moves3Part2898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2900 : MoveTable := (.node moves3Part2898 moves3Part2899)
/-- Generated certificate helper. -/
noncomputable def moves3Part2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2902 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2903 : MoveTable := (.node moves3Part2901 moves3Part2902)
/-- Generated certificate helper. -/
noncomputable def moves3Part2904 : MoveTable := (.node moves3Part2900 moves3Part2903)
/-- Generated certificate helper. -/
noncomputable def moves3Part2905 : MoveTable := (.node moves3Part2897 moves3Part2904)
/-- Generated certificate helper. -/
noncomputable def moves3Part2906 : MoveTable := (.node moves3Part2890 moves3Part2905)
/-- Generated certificate helper. -/
noncomputable def moves3Part2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2908 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2909 : MoveTable := (.node moves3Part2907 moves3Part2908)
/-- Generated certificate helper. -/
noncomputable def moves3Part2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2912 : MoveTable := (.node moves3Part2910 moves3Part2911)
/-- Generated certificate helper. -/
noncomputable def moves3Part2913 : MoveTable := (.node moves3Part2909 moves3Part2912)
/-- Generated certificate helper. -/
noncomputable def moves3Part2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2916 : MoveTable := (.node moves3Part2914 moves3Part2915)
/-- Generated certificate helper. -/
noncomputable def moves3Part2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2919 : MoveTable := (.node moves3Part2917 moves3Part2918)
/-- Generated certificate helper. -/
noncomputable def moves3Part2920 : MoveTable := (.node moves3Part2916 moves3Part2919)
/-- Generated certificate helper. -/
noncomputable def moves3Part2921 : MoveTable := (.node moves3Part2913 moves3Part2920)
/-- Generated certificate helper. -/
noncomputable def moves3Part2922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2923 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2924 : MoveTable := (.node moves3Part2922 moves3Part2923)
/-- Generated certificate helper. -/
noncomputable def moves3Part2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2927 : MoveTable := (.node moves3Part2925 moves3Part2926)
/-- Generated certificate helper. -/
noncomputable def moves3Part2928 : MoveTable := (.node moves3Part2924 moves3Part2927)
/-- Generated certificate helper. -/
noncomputable def moves3Part2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2931 : MoveTable := (.node moves3Part2929 moves3Part2930)
/-- Generated certificate helper. -/
noncomputable def moves3Part2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2934 : MoveTable := (.node moves3Part2932 moves3Part2933)
/-- Generated certificate helper. -/
noncomputable def moves3Part2935 : MoveTable := (.node moves3Part2931 moves3Part2934)
/-- Generated certificate helper. -/
noncomputable def moves3Part2936 : MoveTable := (.node moves3Part2928 moves3Part2935)
/-- Generated certificate helper. -/
noncomputable def moves3Part2937 : MoveTable := (.node moves3Part2921 moves3Part2936)
/-- Generated certificate helper. -/
noncomputable def moves3Part2938 : MoveTable := (.node moves3Part2906 moves3Part2937)
/-- Generated certificate helper. -/
noncomputable def moves3Part2939 : MoveTable := (.node moves3Part2875 moves3Part2938)
/-- Generated certificate helper. -/
noncomputable def moves3Part2940 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 8, 0), (8, -15,
    0), (0, 0, 17)), 0xb4,
    0xa12b, 0, 0x23073cc710672ad3bcd6d4b634a4c652805ec3⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2941 : MoveTable := (.leaf (⟨0, 0, (8, 0, 0), ((15, 0, 8),
    (8, 0, -15), (0, 17, 0)), 0x9c, 0x1181d, 0, 0x211309d37c8e1eeaaaa2f9b2e1896a099b8076⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2942 : MoveTable := (.node moves3Part2940 moves3Part2941)
/-- Generated certificate helper. -/
noncomputable def moves3Part2943 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15, 0, -8), (0, 17,
    0), (8, 0, 15)), 0x93, 0x3a8c, 0,
    0x26d1922c7c80abf0f84db3daa16e2c366d0834⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2944 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((15, -8, 0), (0, 0,
    17), (8, 15, 0)), 0x87, 0x18561, 0, 0x1b38bc60229923a6f9e7716596bb419d016a81⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2945 : MoveTable := (.node moves3Part2943 moves3Part2944)
/-- Generated certificate helper. -/
noncomputable def moves3Part2946 : MoveTable := (.node moves3Part2942 moves3Part2945)
/-- Generated certificate helper. -/
noncomputable def moves3Part2947 : MoveTable := (.leaf (⟨1, 4, (1, 0, 0), ((1, 12, 12), (12, 8,
    -9), (12, -9, 8)), 0x1b, 0x13948, 0,
    0x20dcf2888ca2d3ae4648cf52cf84b6b0b53bc⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2948 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, -12, 12), (12, 8,
    9), (-12, 9, 8)), 0xe4, 0x2a63, 0, 0x616d4d703c4b8515964a28292c999ddbc735d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2949 : MoveTable := (.node moves3Part2947 moves3Part2948)
/-- Generated certificate helper. -/
noncomputable def moves3Part2950 : MoveTable := (.leaf (⟨3, 6, (16, 0, 0), ((-1, 12, -12), (12, 9,
    8), (-12, 8, 9)), 0xd8, 0x1035c, 0,
    0x23301a2aaeef53211a2332b4cae26d27e63ba⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2951 : MoveTable := (.leaf (⟨5, 7, (16, 0, 0), ((-1, 12, 12), (12, -8,
    9), (12, 9, -8)), 0x1b, 0x86ac, 0, 0x430a80e3d994825b35e2357ea46ba085e7779⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2952 : MoveTable := (.node moves3Part2950 moves3Part2951)
/-- Generated certificate helper. -/
noncomputable def moves3Part2953 : MoveTable := (.node moves3Part2949 moves3Part2952)
/-- Generated certificate helper. -/
noncomputable def moves3Part2954 : MoveTable := (.node moves3Part2946 moves3Part2953)
/-- Generated certificate helper. -/
noncomputable def moves3Part2955 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0), ((9, -12, -8), (12, 1,
    12), (-8, -12, 9)), 0x6c, 0x8ae2, 0,
    0x2014b747c6597a6e66271eb546cea8e45103a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2956 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, 12, -8), (-12,
    -1, 12), (-8, -12, -9)), 0xc6, 0x2959, 0, 0x51620dbc66cdd54f2e954e82df71d0930f009⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2957 : MoveTable := (.node moves3Part2955 moves3Part2956)
/-- Generated certificate helper. -/
noncomputable def moves3Part2958 : MoveTable := (.leaf (⟨6, 14, (2, 0, 0), ((9, -8, -12), (12, 12,
    1), (-8, 9, -12)), 0x78, 0x1754, 0,
    0x30d612c6dcf99928fdacdcb5552895c30091d⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2959 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, -8, 12), (-12, -12,
    1), (-8, 9, 12)), 0x78, 0xb0a5, 0, 0x1c1b5247ccee95363a2d7a8de1845bc101985c⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2960 : MoveTable := (.node moves3Part2958 moves3Part2959)
/-- Generated certificate helper. -/
noncomputable def moves3Part2961 : MoveTable := (.node moves3Part2957 moves3Part2960)
/-- Generated certificate helper. -/
noncomputable def moves3Part2962 : MoveTable := (.leaf (⟨0, 15, (15, 0, 0), ((-9, -8, 12), (-12,
    12, -1), (-8, -9, -12)), 0xd2, 0x10b0b, 0,
    0x22236196437793f74aaba4578e045cef4e0520⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2963 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9, 8, 12), (-12, 12,
    1), (-8, -9, 12)), 0x87, 0x19aa0, 0, 0x2eba73391ed4ea0b58e94d0416f61378e1843⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2964 : MoveTable := (.node moves3Part2962 moves3Part2963)
/-- Generated certificate helper. -/
noncomputable def moves3Part2965 : MoveTable := (.leaf (⟨9, 8, (2, 0, 0), ((9, 12, -8), (-12, 1,
    -12), (-8, 12, 9)), 0x6c, 0x1942c, 0,
    0x2e966d7a24f38955d6a35562f60c408f30f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2966 : MoveTable := (.leaf (⟨3, 8, (2, 0, 0), ((9, 12, 8), (-12, 1,
    12), (-8, 12, -9)), 0x93, 0xb544, 0, 0x1c1ccaf64d2672c7aa436ba5b01b861e437062⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2967 : MoveTable := (.node moves3Part2965 moves3Part2966)
/-- Generated certificate helper. -/
noncomputable def moves3Part2968 : MoveTable := (.node moves3Part2964 moves3Part2967)
/-- Generated certificate helper. -/
noncomputable def moves3Part2969 : MoveTable := (.node moves3Part2961 moves3Part2968)
/-- Generated certificate helper. -/
noncomputable def moves3Part2970 : MoveTable := (.node moves3Part2954 moves3Part2969)
/-- Generated certificate helper. -/
noncomputable def moves3Part2971 : MoveTable := (.leaf (⟨10, 16, (0, 15, 0), ((17, 0, 0), (0, 8,
    -15), (0, -15, -8)),
    0xb1, 0x2508b, 0, 0x39d757326db515e28746ee49804f8046c2a4ca⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2972 : MoveTable := (.leaf (⟨10, 16, (0, 9, 0),
    ((17, 0, 0), (0, -15, 8), (0, -8, -15)), 0x8d, 0x2c419, 0,
    0x3bccb5daac656a2177c10fb14263031e149546⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2973 : MoveTable := (.node moves3Part2971 moves3Part2972)
/-- Generated certificate helper. -/
noncomputable def moves3Part2974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2975 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2976 : MoveTable := (.node moves3Part2974 moves3Part2975)
/-- Generated certificate helper. -/
noncomputable def moves3Part2977 : MoveTable := (.node moves3Part2973 moves3Part2976)
/-- Generated certificate helper. -/
noncomputable def moves3Part2978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2980 : MoveTable := (.node moves3Part2978 moves3Part2979)
/-- Generated certificate helper. -/
noncomputable def moves3Part2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2982 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2983 : MoveTable := (.node moves3Part2981 moves3Part2982)
/-- Generated certificate helper. -/
noncomputable def moves3Part2984 : MoveTable := (.node moves3Part2980 moves3Part2983)
/-- Generated certificate helper. -/
noncomputable def moves3Part2985 : MoveTable := (.node moves3Part2977 moves3Part2984)
/-- Generated certificate helper. -/
noncomputable def moves3Part2986 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2988 : MoveTable := (.node moves3Part2986 moves3Part2987)
/-- Generated certificate helper. -/
noncomputable def moves3Part2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2991 : MoveTable := (.node moves3Part2989 moves3Part2990)
/-- Generated certificate helper. -/
noncomputable def moves3Part2992 : MoveTable := (.node moves3Part2988 moves3Part2991)
/-- Generated certificate helper. -/
noncomputable def moves3Part2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2995 : MoveTable := (.node moves3Part2993 moves3Part2994)
/-- Generated certificate helper. -/
noncomputable def moves3Part2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2997 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part2998 : MoveTable := (.node moves3Part2996 moves3Part2997)
/-- Generated certificate helper. -/
noncomputable def moves3Part2999 : MoveTable := (.node moves3Part2995 moves3Part2998)
/-- Generated certificate helper. -/
noncomputable def moves3Part3000 : MoveTable := (.node moves3Part2992 moves3Part2999)
/-- Generated certificate helper. -/
noncomputable def moves3Part3001 : MoveTable := (.node moves3Part2985 moves3Part3000)
/-- Generated certificate helper. -/
noncomputable def moves3Part3002 : MoveTable := (.node moves3Part2970 moves3Part3001)
/-- Generated certificate helper. -/
noncomputable def moves3Part3003 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0x1ee5a92831e110898d190a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3004 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 0, 20), (-20, 0,
    21), (0, 29,
    0)), 0x36, 0x2c2c2, 0x1cf49970545070b04d20c05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3005 : MoveTable := (.node moves3Part3003 moves3Part3004)
/-- Generated certificate helper. -/
noncomputable def moves3Part3006 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21,
    0, 20), (0, 29, 0), (-20, 0, -21)), 0x39, 0x2c688, 0x14c32e2983c8d70d0038825, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3007 : MoveTable := (.leaf (⟨7,
    1, (11, 0, 0), ((-21, 20, 0), (0, 0, 29), (-20, -21, 0)), 0x2d, 0x254c1,
    0x18a8c0c45b52f7206011ca1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3008 : MoveTable := (.node moves3Part3006 moves3Part3007)
/-- Generated certificate helper. -/
noncomputable def moves3Part3009 : MoveTable := (.node moves3Part3005 moves3Part3008)
/-- Generated certificate helper. -/
noncomputable def moves3Part3010 : MoveTable := (.leaf (⟨5, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d, 0x1cd64064144cb395ea40520, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3011 : MoveTable := (.leaf (⟨9, 4, (10, 0,
    0), ((3, 24, -16), (24, -11, -12), (16, 12, 21)), 0x93, 0x10665, 0x1ca820a188de43992c5b402,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3012 : MoveTable := (.node moves3Part3010 moves3Part3011)
/-- Generated certificate helper. -/
noncomputable def moves3Part3013 : MoveTable := (.leaf (⟨5, 5, (10, 0, 0), ((3, 16, 24), (24, 12,
    -11), (-16, 21, -12)), 0x2d,
    0x8ae2, 0x1eb10d258b8903b4c80282c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3014 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (24, 12, 11)), 0xe1, 0xbb10, 0x10b1008a6c6064958708dcf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3015 : MoveTable := (.node moves3Part3013 moves3Part3014)
/-- Generated certificate helper. -/
noncomputable def moves3Part3016 : MoveTable := (.node moves3Part3012 moves3Part3015)
/-- Generated certificate helper. -/
noncomputable def moves3Part3017 : MoveTable := (.node moves3Part3009 moves3Part3016)
/-- Generated certificate helper. -/
noncomputable def moves3Part3018 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0x14e2c60f410233a4cc6ac40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3019 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11),
    (-16, -21, 12)), 0x87, 0x13305, 0x10c81d313380179544589a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3020 : MoveTable := (.node moves3Part3018 moves3Part3019)
/-- Generated certificate helper. -/
noncomputable def moves3Part3021 : MoveTable := (.leaf (⟨10, 6, (10,
    0, 0), ((3, -24, 16), (16, -12, -21), (24, 11, 12)), 0xc9, 0x19942, 0x16823450019514b0a7185ee,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3022 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 24, 16), (24,
    11, -12), (-16, 12, -21)), 0x93, 0x1a868,
    0x18849a003862e7a8a412c6d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3023 : MoveTable := (.node moves3Part3021 moves3Part3022)
/-- Generated certificate helper. -/
noncomputable def moves3Part3024 : MoveTable := (.node moves3Part3020 moves3Part3023)
/-- Generated certificate helper. -/
noncomputable def moves3Part3025 : MoveTable := (.leaf (⟨11, 14, (8, 0, 0), ((11, -24, -12),
    (-12, -16, 21), (-24, -3, -16)), 0xe4, 0x56a1, 0x495b59108de601145820ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3026 : MoveTable := (.leaf (⟨4, 18,
    (21, 0, 0), ((-11, 24, -12), (-24, -3, 16), (12, 16, 21)), 0xd8, 0x29503,
    0x1404a22f10ceb3048e8158d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3027 : MoveTable := (.node moves3Part3025 moves3Part3026)
/-- Generated certificate helper. -/
noncomputable def moves3Part3028 : MoveTable := (.leaf (⟨11, 12, (8, 0, 0), ((11, -12, -24), (-24,
    -16, -3), (-12, 21, -16)), 0xe4, 0x21685, 0x183481cd796020a08654567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3029 : MoveTable := (.leaf (⟨4, 14, (8,
    0, 0), ((11, -12, 24), (-12, 21, 16), (-24, -16, 3)), 0x72, 0x545c, 0x490b1eb33471500a443a07,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3030 : MoveTable := (.node moves3Part3028 moves3Part3029)
/-- Generated certificate helper. -/
noncomputable def moves3Part3031 : MoveTable := (.node moves3Part3027 moves3Part3030)
/-- Generated certificate helper. -/
noncomputable def moves3Part3032 : MoveTable := (.node moves3Part3024 moves3Part3031)
/-- Generated certificate helper. -/
noncomputable def moves3Part3033 : MoveTable := (.node moves3Part3017 moves3Part3032)
/-- Generated certificate helper. -/
noncomputable def moves3Part3034 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16,
    -3), (12, 21, 16)), 0xe4, 0xd898, 0xa8892742de33102e2c1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3035 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0),
    ((-11, -12, -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x1600c0c85246e29de22322d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3036 : MoveTable := (.node moves3Part3034 moves3Part3035)
/-- Generated certificate helper. -/
noncomputable def moves3Part3037 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, 24, -12), (-12,
    16, 21), (-24, 3, -16)), 0x4e,
    0x282a3, 0x122798236456d51404720f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3038 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -24, -12),
    (-24,
    3, 16), (-12, 16, -21)), 0xd8, 0x14741, 0xb32823839092bce2611b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3039 : MoveTable := (.node moves3Part3037 moves3Part3038)
/-- Generated certificate helper. -/
noncomputable def moves3Part3040 : MoveTable := (.node moves3Part3036 moves3Part3039)
/-- Generated certificate helper. -/
noncomputable def moves3Part3041 : MoveTable := (.leaf (⟨6, 25, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (16, 3, 24)), 0x87, 0x232a8,
    0x822adaf0398880543324f1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3042 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, 16, -12), (-12,
    -24, -11),
    (16, 3, -24)), 0x78, 0x1d508, 0x25511cc7812d1446b39910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3043 : MoveTable := (.node moves3Part3041 moves3Part3042)
/-- Generated certificate helper. -/
noncomputable def moves3Part3044 : MoveTable := (.leaf (⟨6, 25, (18, 0,
    0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445, 0x44680ac5a1ee8282349a27,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3045 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3), (12, -11, -24)), 0x36,
    0x2205d, 0xc00a5e4621ab74043544e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3046 : MoveTable := (.node moves3Part3044 moves3Part3045)
/-- Generated certificate helper. -/
noncomputable def moves3Part3047 : MoveTable := (.node moves3Part3043 moves3Part3046)
/-- Generated certificate helper. -/
noncomputable def moves3Part3048 : MoveTable := (.node moves3Part3040 moves3Part3047)
/-- Generated certificate helper. -/
noncomputable def moves3Part3049 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0),
    ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881, 0xa173d492358010e2b31e08, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3050 : MoveTable := (.leaf (⟨11, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12, 11, -24)), 0xc9, 0x15843,
    0x645b54e4982f101113c0ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3051 : MoveTable := (.node moves3Part3049 moves3Part3050)
/-- Generated certificate helper. -/
noncomputable def moves3Part3052 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, 16, -12), (-16,
    3,
    -24), (12, -24, -11)), 0x1e, 0x1422b, 0x67b02d4ac8870a038a8a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3053 : MoveTable := (.leaf (⟨11, 25, (18, 0,
    0), ((21, 16, 12), (12, -24, 11), (16, -3, -24)), 0xd2, 0x23151, 0x82431c07b5651a83089d26,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3054 : MoveTable := (.node moves3Part3052 moves3Part3053)
/-- Generated certificate helper. -/
noncomputable def moves3Part3055 : MoveTable := (.node moves3Part3051 moves3Part3054)
/-- Generated certificate helper. -/
noncomputable def moves3Part3056 : MoveTable := (.leaf (⟨10, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)),
    0x4e, 0x2521a, 0x211308672002563d0b6b92a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3057 : MoveTable := (.leaf (⟨10, 28, (0, 18, 0), ((29, 0, 0), (0,
    21, -20), (0, 20, 21)), 0x72, 0x2c053, 0x230190c1114e0621eb73549, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3058 : MoveTable := (.node moves3Part3056 moves3Part3057)
/-- Generated certificate helper. -/
noncomputable def moves3Part3059 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3061 : MoveTable := (.node moves3Part3059 moves3Part3060)
/-- Generated certificate helper. -/
noncomputable def moves3Part3062 : MoveTable := (.node moves3Part3058 moves3Part3061)
/-- Generated certificate helper. -/
noncomputable def moves3Part3063 : MoveTable := (.node moves3Part3055 moves3Part3062)
/-- Generated certificate helper. -/
noncomputable def moves3Part3064 : MoveTable := (.node moves3Part3048 moves3Part3063)
/-- Generated certificate helper. -/
noncomputable def moves3Part3065 : MoveTable := (.node moves3Part3033 moves3Part3064)
/-- Generated certificate helper. -/
noncomputable def moves3Part3066 : MoveTable := (.node moves3Part3002 moves3Part3065)
/-- Generated certificate helper. -/
noncomputable def moves3Part3067 : MoveTable := (.node moves3Part2939 moves3Part3066)
/-- Generated certificate helper. -/
noncomputable def moves3Part3068 : MoveTable := (.node moves3Part2812 moves3Part3067)
/-- Generated certificate helper. -/
noncomputable def moves3Part3069 : MoveTable := (.node moves3Part2557 moves3Part3068)
/-- Generated certificate helper. -/
noncomputable def moves3Part3070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3072 : MoveTable := (.node moves3Part3070 moves3Part3071)
/-- Generated certificate helper. -/
noncomputable def moves3Part3073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3075 : MoveTable := (.node moves3Part3073 moves3Part3074)
/-- Generated certificate helper. -/
noncomputable def moves3Part3076 : MoveTable := (.node moves3Part3072 moves3Part3075)
/-- Generated certificate helper. -/
noncomputable def moves3Part3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3079 : MoveTable := (.node moves3Part3077 moves3Part3078)
/-- Generated certificate helper. -/
noncomputable def moves3Part3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3082 : MoveTable := (.node moves3Part3080 moves3Part3081)
/-- Generated certificate helper. -/
noncomputable def moves3Part3083 : MoveTable := (.node moves3Part3079 moves3Part3082)
/-- Generated certificate helper. -/
noncomputable def moves3Part3084 : MoveTable := (.node moves3Part3076 moves3Part3083)
/-- Generated certificate helper. -/
noncomputable def moves3Part3085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3087 : MoveTable := (.node moves3Part3085 moves3Part3086)
/-- Generated certificate helper. -/
noncomputable def moves3Part3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3089 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3090 : MoveTable := (.node moves3Part3088 moves3Part3089)
/-- Generated certificate helper. -/
noncomputable def moves3Part3091 : MoveTable := (.node moves3Part3087 moves3Part3090)
/-- Generated certificate helper. -/
noncomputable def moves3Part3092 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3094 : MoveTable := (.node moves3Part3092 moves3Part3093)
/-- Generated certificate helper. -/
noncomputable def moves3Part3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3097 : MoveTable := (.node moves3Part3095 moves3Part3096)
/-- Generated certificate helper. -/
noncomputable def moves3Part3098 : MoveTable := (.node moves3Part3094 moves3Part3097)
/-- Generated certificate helper. -/
noncomputable def moves3Part3099 : MoveTable := (.node moves3Part3091 moves3Part3098)
/-- Generated certificate helper. -/
noncomputable def moves3Part3100 : MoveTable := (.node moves3Part3084 moves3Part3099)
/-- Generated certificate helper. -/
noncomputable def moves3Part3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3103 : MoveTable := (.node moves3Part3101 moves3Part3102)
/-- Generated certificate helper. -/
noncomputable def moves3Part3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3106 : MoveTable := (.node moves3Part3104 moves3Part3105)
/-- Generated certificate helper. -/
noncomputable def moves3Part3107 : MoveTable := (.node moves3Part3103 moves3Part3106)
/-- Generated certificate helper. -/
noncomputable def moves3Part3108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3110 : MoveTable := (.node moves3Part3108 moves3Part3109)
/-- Generated certificate helper. -/
noncomputable def moves3Part3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3113 : MoveTable := (.node moves3Part3111 moves3Part3112)
/-- Generated certificate helper. -/
noncomputable def moves3Part3114 : MoveTable := (.node moves3Part3110 moves3Part3113)
/-- Generated certificate helper. -/
noncomputable def moves3Part3115 : MoveTable := (.node moves3Part3107 moves3Part3114)
/-- Generated certificate helper. -/
noncomputable def moves3Part3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3118 : MoveTable := (.node moves3Part3116 moves3Part3117)
/-- Generated certificate helper. -/
noncomputable def moves3Part3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3120 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3121 : MoveTable := (.node moves3Part3119 moves3Part3120)
/-- Generated certificate helper. -/
noncomputable def moves3Part3122 : MoveTable := (.node moves3Part3118 moves3Part3121)
/-- Generated certificate helper. -/
noncomputable def moves3Part3123 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3125 : MoveTable := (.node moves3Part3123 moves3Part3124)
/-- Generated certificate helper. -/
noncomputable def moves3Part3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3128 : MoveTable := (.node moves3Part3126 moves3Part3127)
/-- Generated certificate helper. -/
noncomputable def moves3Part3129 : MoveTable := (.node moves3Part3125 moves3Part3128)
/-- Generated certificate helper. -/
noncomputable def moves3Part3130 : MoveTable := (.node moves3Part3122 moves3Part3129)
/-- Generated certificate helper. -/
noncomputable def moves3Part3131 : MoveTable := (.node moves3Part3115 moves3Part3130)
/-- Generated certificate helper. -/
noncomputable def moves3Part3132 : MoveTable := (.node moves3Part3100 moves3Part3131)
/-- Generated certificate helper. -/
noncomputable def moves3Part3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3135 : MoveTable := (.node moves3Part3133 moves3Part3134)
/-- Generated certificate helper. -/
noncomputable def moves3Part3136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3138 : MoveTable := (.node moves3Part3136 moves3Part3137)
/-- Generated certificate helper. -/
noncomputable def moves3Part3139 : MoveTable := (.node moves3Part3135 moves3Part3138)
/-- Generated certificate helper. -/
noncomputable def moves3Part3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3141 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3142 : MoveTable := (.node moves3Part3140 moves3Part3141)
/-- Generated certificate helper. -/
noncomputable def moves3Part3143 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3145 : MoveTable := (.node moves3Part3143 moves3Part3144)
/-- Generated certificate helper. -/
noncomputable def moves3Part3146 : MoveTable := (.node moves3Part3142 moves3Part3145)
/-- Generated certificate helper. -/
noncomputable def moves3Part3147 : MoveTable := (.node moves3Part3139 moves3Part3146)
/-- Generated certificate helper. -/
noncomputable def moves3Part3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3150 : MoveTable := (.node moves3Part3148 moves3Part3149)
/-- Generated certificate helper. -/
noncomputable def moves3Part3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3153 : MoveTable := (.node moves3Part3151 moves3Part3152)
/-- Generated certificate helper. -/
noncomputable def moves3Part3154 : MoveTable := (.node moves3Part3150 moves3Part3153)
/-- Generated certificate helper. -/
noncomputable def moves3Part3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3156 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3157 : MoveTable := (.node moves3Part3155 moves3Part3156)
/-- Generated certificate helper. -/
noncomputable def moves3Part3158 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3160 : MoveTable := (.node moves3Part3158 moves3Part3159)
/-- Generated certificate helper. -/
noncomputable def moves3Part3161 : MoveTable := (.node moves3Part3157 moves3Part3160)
/-- Generated certificate helper. -/
noncomputable def moves3Part3162 : MoveTable := (.node moves3Part3154 moves3Part3161)
/-- Generated certificate helper. -/
noncomputable def moves3Part3163 : MoveTable := (.node moves3Part3147 moves3Part3162)
/-- Generated certificate helper. -/
noncomputable def moves3Part3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3166 : MoveTable := (.node moves3Part3164 moves3Part3165)
/-- Generated certificate helper. -/
noncomputable def moves3Part3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3169 : MoveTable := (.node moves3Part3167 moves3Part3168)
/-- Generated certificate helper. -/
noncomputable def moves3Part3170 : MoveTable := (.node moves3Part3166 moves3Part3169)
/-- Generated certificate helper. -/
noncomputable def moves3Part3171 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3173 : MoveTable := (.node moves3Part3171 moves3Part3172)
/-- Generated certificate helper. -/
noncomputable def moves3Part3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3176 : MoveTable := (.node moves3Part3174 moves3Part3175)
/-- Generated certificate helper. -/
noncomputable def moves3Part3177 : MoveTable := (.node moves3Part3173 moves3Part3176)
/-- Generated certificate helper. -/
noncomputable def moves3Part3178 : MoveTable := (.node moves3Part3170 moves3Part3177)
/-- Generated certificate helper. -/
noncomputable def moves3Part3179 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3181 : MoveTable := (.node moves3Part3179 moves3Part3180)
/-- Generated certificate helper. -/
noncomputable def moves3Part3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3184 : MoveTable := (.node moves3Part3182 moves3Part3183)
/-- Generated certificate helper. -/
noncomputable def moves3Part3185 : MoveTable := (.node moves3Part3181 moves3Part3184)
/-- Generated certificate helper. -/
noncomputable def moves3Part3186 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3188 : MoveTable := (.node moves3Part3186 moves3Part3187)
/-- Generated certificate helper. -/
noncomputable def moves3Part3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3191 : MoveTable := (.node moves3Part3189 moves3Part3190)
/-- Generated certificate helper. -/
noncomputable def moves3Part3192 : MoveTable := (.node moves3Part3188 moves3Part3191)
/-- Generated certificate helper. -/
noncomputable def moves3Part3193 : MoveTable := (.node moves3Part3185 moves3Part3192)
/-- Generated certificate helper. -/
noncomputable def moves3Part3194 : MoveTable := (.node moves3Part3178 moves3Part3193)
/-- Generated certificate helper. -/
noncomputable def moves3Part3195 : MoveTable := (.node moves3Part3163 moves3Part3194)
/-- Generated certificate helper. -/
noncomputable def moves3Part3196 : MoveTable := (.node moves3Part3132 moves3Part3195)
/-- Generated certificate helper. -/
noncomputable def moves3Part3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3198 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3199 : MoveTable := (.node moves3Part3197 moves3Part3198)
/-- Generated certificate helper. -/
noncomputable def moves3Part3200 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3202 : MoveTable := (.node moves3Part3200 moves3Part3201)
/-- Generated certificate helper. -/
noncomputable def moves3Part3203 : MoveTable := (.node moves3Part3199 moves3Part3202)
/-- Generated certificate helper. -/
noncomputable def moves3Part3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3205 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3206 : MoveTable := (.node moves3Part3204 moves3Part3205)
/-- Generated certificate helper. -/
noncomputable def moves3Part3207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3209 : MoveTable := (.node moves3Part3207 moves3Part3208)
/-- Generated certificate helper. -/
noncomputable def moves3Part3210 : MoveTable := (.node moves3Part3206 moves3Part3209)
/-- Generated certificate helper. -/
noncomputable def moves3Part3211 : MoveTable := (.node moves3Part3203 moves3Part3210)
/-- Generated certificate helper. -/
noncomputable def moves3Part3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3213 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3214 : MoveTable := (.node moves3Part3212 moves3Part3213)
/-- Generated certificate helper. -/
noncomputable def moves3Part3215 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3217 : MoveTable := (.node moves3Part3215 moves3Part3216)
/-- Generated certificate helper. -/
noncomputable def moves3Part3218 : MoveTable := (.node moves3Part3214 moves3Part3217)
/-- Generated certificate helper. -/
noncomputable def moves3Part3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3221 : MoveTable := (.node moves3Part3219 moves3Part3220)
/-- Generated certificate helper. -/
noncomputable def moves3Part3222 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3224 : MoveTable := (.node moves3Part3222 moves3Part3223)
/-- Generated certificate helper. -/
noncomputable def moves3Part3225 : MoveTable := (.node moves3Part3221 moves3Part3224)
/-- Generated certificate helper. -/
noncomputable def moves3Part3226 : MoveTable := (.node moves3Part3218 moves3Part3225)
/-- Generated certificate helper. -/
noncomputable def moves3Part3227 : MoveTable := (.node moves3Part3211 moves3Part3226)
/-- Generated certificate helper. -/
noncomputable def moves3Part3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3230 : MoveTable := (.node moves3Part3228 moves3Part3229)
/-- Generated certificate helper. -/
noncomputable def moves3Part3231 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3233 : MoveTable := (.node moves3Part3231 moves3Part3232)
/-- Generated certificate helper. -/
noncomputable def moves3Part3234 : MoveTable := (.node moves3Part3230 moves3Part3233)
/-- Generated certificate helper. -/
noncomputable def moves3Part3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3237 : MoveTable := (.node moves3Part3235 moves3Part3236)
/-- Generated certificate helper. -/
noncomputable def moves3Part3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3240 : MoveTable := (.node moves3Part3238 moves3Part3239)
/-- Generated certificate helper. -/
noncomputable def moves3Part3241 : MoveTable := (.node moves3Part3237 moves3Part3240)
/-- Generated certificate helper. -/
noncomputable def moves3Part3242 : MoveTable := (.node moves3Part3234 moves3Part3241)
/-- Generated certificate helper. -/
noncomputable def moves3Part3243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3245 : MoveTable := (.node moves3Part3243 moves3Part3244)
/-- Generated certificate helper. -/
noncomputable def moves3Part3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3248 : MoveTable := (.node moves3Part3246 moves3Part3247)
/-- Generated certificate helper. -/
noncomputable def moves3Part3249 : MoveTable := (.node moves3Part3245 moves3Part3248)
/-- Generated certificate helper. -/
noncomputable def moves3Part3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3252 : MoveTable := (.node moves3Part3250 moves3Part3251)
/-- Generated certificate helper. -/
noncomputable def moves3Part3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3255 : MoveTable := (.node moves3Part3253 moves3Part3254)
/-- Generated certificate helper. -/
noncomputable def moves3Part3256 : MoveTable := (.node moves3Part3252 moves3Part3255)
/-- Generated certificate helper. -/
noncomputable def moves3Part3257 : MoveTable := (.node moves3Part3249 moves3Part3256)
/-- Generated certificate helper. -/
noncomputable def moves3Part3258 : MoveTable := (.node moves3Part3242 moves3Part3257)
/-- Generated certificate helper. -/
noncomputable def moves3Part3259 : MoveTable := (.node moves3Part3227 moves3Part3258)
/-- Generated certificate helper. -/
noncomputable def moves3Part3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3261 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3262 : MoveTable := (.node moves3Part3260 moves3Part3261)
/-- Generated certificate helper. -/
noncomputable def moves3Part3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3265 : MoveTable := (.node moves3Part3263 moves3Part3264)
/-- Generated certificate helper. -/
noncomputable def moves3Part3266 : MoveTable := (.node moves3Part3262 moves3Part3265)
/-- Generated certificate helper. -/
noncomputable def moves3Part3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3268 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3269 : MoveTable := (.node moves3Part3267 moves3Part3268)
/-- Generated certificate helper. -/
noncomputable def moves3Part3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3272 : MoveTable := (.node moves3Part3270 moves3Part3271)
/-- Generated certificate helper. -/
noncomputable def moves3Part3273 : MoveTable := (.node moves3Part3269 moves3Part3272)
/-- Generated certificate helper. -/
noncomputable def moves3Part3274 : MoveTable := (.node moves3Part3266 moves3Part3273)
/-- Generated certificate helper. -/
noncomputable def moves3Part3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3277 : MoveTable := (.node moves3Part3275 moves3Part3276)
/-- Generated certificate helper. -/
noncomputable def moves3Part3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3280 : MoveTable := (.node moves3Part3278 moves3Part3279)
/-- Generated certificate helper. -/
noncomputable def moves3Part3281 : MoveTable := (.node moves3Part3277 moves3Part3280)
/-- Generated certificate helper. -/
noncomputable def moves3Part3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3283 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3284 : MoveTable := (.node moves3Part3282 moves3Part3283)
/-- Generated certificate helper. -/
noncomputable def moves3Part3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3287 : MoveTable := (.node moves3Part3285 moves3Part3286)
/-- Generated certificate helper. -/
noncomputable def moves3Part3288 : MoveTable := (.node moves3Part3284 moves3Part3287)
/-- Generated certificate helper. -/
noncomputable def moves3Part3289 : MoveTable := (.node moves3Part3281 moves3Part3288)
/-- Generated certificate helper. -/
noncomputable def moves3Part3290 : MoveTable := (.node moves3Part3274 moves3Part3289)
/-- Generated certificate helper. -/
noncomputable def moves3Part3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3292 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3293 : MoveTable := (.node moves3Part3291 moves3Part3292)
/-- Generated certificate helper. -/
noncomputable def moves3Part3294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3296 : MoveTable := (.node moves3Part3294 moves3Part3295)
/-- Generated certificate helper. -/
noncomputable def moves3Part3297 : MoveTable := (.node moves3Part3293 moves3Part3296)
/-- Generated certificate helper. -/
noncomputable def moves3Part3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3299 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3300 : MoveTable := (.node moves3Part3298 moves3Part3299)
/-- Generated certificate helper. -/
noncomputable def moves3Part3301 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3303 : MoveTable := (.node moves3Part3301 moves3Part3302)
/-- Generated certificate helper. -/
noncomputable def moves3Part3304 : MoveTable := (.node moves3Part3300 moves3Part3303)
/-- Generated certificate helper. -/
noncomputable def moves3Part3305 : MoveTable := (.node moves3Part3297 moves3Part3304)
/-- Generated certificate helper. -/
noncomputable def moves3Part3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3307 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3308 : MoveTable := (.node moves3Part3306 moves3Part3307)
/-- Generated certificate helper. -/
noncomputable def moves3Part3309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3311 : MoveTable := (.node moves3Part3309 moves3Part3310)
/-- Generated certificate helper. -/
noncomputable def moves3Part3312 : MoveTable := (.node moves3Part3308 moves3Part3311)
/-- Generated certificate helper. -/
noncomputable def moves3Part3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3314 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3315 : MoveTable := (.node moves3Part3313 moves3Part3314)
/-- Generated certificate helper. -/
noncomputable def moves3Part3316 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3318 : MoveTable := (.node moves3Part3316 moves3Part3317)
/-- Generated certificate helper. -/
noncomputable def moves3Part3319 : MoveTable := (.node moves3Part3315 moves3Part3318)
/-- Generated certificate helper. -/
noncomputable def moves3Part3320 : MoveTable := (.node moves3Part3312 moves3Part3319)
/-- Generated certificate helper. -/
noncomputable def moves3Part3321 : MoveTable := (.node moves3Part3305 moves3Part3320)
/-- Generated certificate helper. -/
noncomputable def moves3Part3322 : MoveTable := (.node moves3Part3290 moves3Part3321)
/-- Generated certificate helper. -/
noncomputable def moves3Part3323 : MoveTable := (.node moves3Part3259 moves3Part3322)
/-- Generated certificate helper. -/
noncomputable def moves3Part3324 : MoveTable := (.node moves3Part3196 moves3Part3323)
/-- Generated certificate helper. -/
noncomputable def moves3Part3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3326 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3327 : MoveTable := (.node moves3Part3325 moves3Part3326)
/-- Generated certificate helper. -/
noncomputable def moves3Part3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3330 : MoveTable := (.node moves3Part3328 moves3Part3329)
/-- Generated certificate helper. -/
noncomputable def moves3Part3331 : MoveTable := (.node moves3Part3327 moves3Part3330)
/-- Generated certificate helper. -/
noncomputable def moves3Part3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3334 : MoveTable := (.node moves3Part3332 moves3Part3333)
/-- Generated certificate helper. -/
noncomputable def moves3Part3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3337 : MoveTable := (.node moves3Part3335 moves3Part3336)
/-- Generated certificate helper. -/
noncomputable def moves3Part3338 : MoveTable := (.node moves3Part3334 moves3Part3337)
/-- Generated certificate helper. -/
noncomputable def moves3Part3339 : MoveTable := (.node moves3Part3331 moves3Part3338)
/-- Generated certificate helper. -/
noncomputable def moves3Part3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3341 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3342 : MoveTable := (.node moves3Part3340 moves3Part3341)
/-- Generated certificate helper. -/
noncomputable def moves3Part3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3345 : MoveTable := (.node moves3Part3343 moves3Part3344)
/-- Generated certificate helper. -/
noncomputable def moves3Part3346 : MoveTable := (.node moves3Part3342 moves3Part3345)
/-- Generated certificate helper. -/
noncomputable def moves3Part3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3349 : MoveTable := (.node moves3Part3347 moves3Part3348)
/-- Generated certificate helper. -/
noncomputable def moves3Part3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3352 : MoveTable := (.node moves3Part3350 moves3Part3351)
/-- Generated certificate helper. -/
noncomputable def moves3Part3353 : MoveTable := (.node moves3Part3349 moves3Part3352)
/-- Generated certificate helper. -/
noncomputable def moves3Part3354 : MoveTable := (.node moves3Part3346 moves3Part3353)
/-- Generated certificate helper. -/
noncomputable def moves3Part3355 : MoveTable := (.node moves3Part3339 moves3Part3354)
/-- Generated certificate helper. -/
noncomputable def moves3Part3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3357 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3358 : MoveTable := (.node moves3Part3356 moves3Part3357)
/-- Generated certificate helper. -/
noncomputable def moves3Part3359 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3361 : MoveTable := (.node moves3Part3359 moves3Part3360)
/-- Generated certificate helper. -/
noncomputable def moves3Part3362 : MoveTable := (.node moves3Part3358 moves3Part3361)
/-- Generated certificate helper. -/
noncomputable def moves3Part3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3365 : MoveTable := (.node moves3Part3363 moves3Part3364)
/-- Generated certificate helper. -/
noncomputable def moves3Part3366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3368 : MoveTable := (.node moves3Part3366 moves3Part3367)
/-- Generated certificate helper. -/
noncomputable def moves3Part3369 : MoveTable := (.node moves3Part3365 moves3Part3368)
/-- Generated certificate helper. -/
noncomputable def moves3Part3370 : MoveTable := (.node moves3Part3362 moves3Part3369)
/-- Generated certificate helper. -/
noncomputable def moves3Part3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3372 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3373 : MoveTable := (.node moves3Part3371 moves3Part3372)
/-- Generated certificate helper. -/
noncomputable def moves3Part3374 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3376 : MoveTable := (.node moves3Part3374 moves3Part3375)
/-- Generated certificate helper. -/
noncomputable def moves3Part3377 : MoveTable := (.node moves3Part3373 moves3Part3376)
/-- Generated certificate helper. -/
noncomputable def moves3Part3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3380 : MoveTable := (.node moves3Part3378 moves3Part3379)
/-- Generated certificate helper. -/
noncomputable def moves3Part3381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3383 : MoveTable := (.node moves3Part3381 moves3Part3382)
/-- Generated certificate helper. -/
noncomputable def moves3Part3384 : MoveTable := (.node moves3Part3380 moves3Part3383)
/-- Generated certificate helper. -/
noncomputable def moves3Part3385 : MoveTable := (.node moves3Part3377 moves3Part3384)
/-- Generated certificate helper. -/
noncomputable def moves3Part3386 : MoveTable := (.node moves3Part3370 moves3Part3385)
/-- Generated certificate helper. -/
noncomputable def moves3Part3387 : MoveTable := (.node moves3Part3355 moves3Part3386)
/-- Generated certificate helper. -/
noncomputable def moves3Part3388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3390 : MoveTable := (.node moves3Part3388 moves3Part3389)
/-- Generated certificate helper. -/
noncomputable def moves3Part3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3393 : MoveTable := (.node moves3Part3391 moves3Part3392)
/-- Generated certificate helper. -/
noncomputable def moves3Part3394 : MoveTable := (.node moves3Part3390 moves3Part3393)
/-- Generated certificate helper. -/
noncomputable def moves3Part3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3397 : MoveTable := (.node moves3Part3395 moves3Part3396)
/-- Generated certificate helper. -/
noncomputable def moves3Part3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3400 : MoveTable := (.node moves3Part3398 moves3Part3399)
/-- Generated certificate helper. -/
noncomputable def moves3Part3401 : MoveTable := (.node moves3Part3397 moves3Part3400)
/-- Generated certificate helper. -/
noncomputable def moves3Part3402 : MoveTable := (.node moves3Part3394 moves3Part3401)
/-- Generated certificate helper. -/
noncomputable def moves3Part3403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3405 : MoveTable := (.node moves3Part3403 moves3Part3404)
/-- Generated certificate helper. -/
noncomputable def moves3Part3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3407 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3408 : MoveTable := (.node moves3Part3406 moves3Part3407)
/-- Generated certificate helper. -/
noncomputable def moves3Part3409 : MoveTable := (.node moves3Part3405 moves3Part3408)
/-- Generated certificate helper. -/
noncomputable def moves3Part3410 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3412 : MoveTable := (.node moves3Part3410 moves3Part3411)
/-- Generated certificate helper. -/
noncomputable def moves3Part3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3415 : MoveTable := (.node moves3Part3413 moves3Part3414)
/-- Generated certificate helper. -/
noncomputable def moves3Part3416 : MoveTable := (.node moves3Part3412 moves3Part3415)
/-- Generated certificate helper. -/
noncomputable def moves3Part3417 : MoveTable := (.node moves3Part3409 moves3Part3416)
/-- Generated certificate helper. -/
noncomputable def moves3Part3418 : MoveTable := (.node moves3Part3402 moves3Part3417)
/-- Generated certificate helper. -/
noncomputable def moves3Part3419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3421 : MoveTable := (.node moves3Part3419 moves3Part3420)
/-- Generated certificate helper. -/
noncomputable def moves3Part3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3423 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3424 : MoveTable := (.node moves3Part3422 moves3Part3423)
/-- Generated certificate helper. -/
noncomputable def moves3Part3425 : MoveTable := (.node moves3Part3421 moves3Part3424)
/-- Generated certificate helper. -/
noncomputable def moves3Part3426 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3428 : MoveTable := (.node moves3Part3426 moves3Part3427)
/-- Generated certificate helper. -/
noncomputable def moves3Part3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3430 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3431 : MoveTable := (.node moves3Part3429 moves3Part3430)
/-- Generated certificate helper. -/
noncomputable def moves3Part3432 : MoveTable := (.node moves3Part3428 moves3Part3431)
/-- Generated certificate helper. -/
noncomputable def moves3Part3433 : MoveTable := (.node moves3Part3425 moves3Part3432)
/-- Generated certificate helper. -/
noncomputable def moves3Part3434 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3436 : MoveTable := (.node moves3Part3434 moves3Part3435)
/-- Generated certificate helper. -/
noncomputable def moves3Part3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3438 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3439 : MoveTable := (.node moves3Part3437 moves3Part3438)
/-- Generated certificate helper. -/
noncomputable def moves3Part3440 : MoveTable := (.node moves3Part3436 moves3Part3439)
/-- Generated certificate helper. -/
noncomputable def moves3Part3441 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3443 : MoveTable := (.node moves3Part3441 moves3Part3442)
/-- Generated certificate helper. -/
noncomputable def moves3Part3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3445 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3446 : MoveTable := (.node moves3Part3444 moves3Part3445)
/-- Generated certificate helper. -/
noncomputable def moves3Part3447 : MoveTable := (.node moves3Part3443 moves3Part3446)
/-- Generated certificate helper. -/
noncomputable def moves3Part3448 : MoveTable := (.node moves3Part3440 moves3Part3447)
/-- Generated certificate helper. -/
noncomputable def moves3Part3449 : MoveTable := (.node moves3Part3433 moves3Part3448)
/-- Generated certificate helper. -/
noncomputable def moves3Part3450 : MoveTable := (.node moves3Part3418 moves3Part3449)
/-- Generated certificate helper. -/
noncomputable def moves3Part3451 : MoveTable := (.node moves3Part3387 moves3Part3450)
/-- Generated certificate helper. -/
noncomputable def moves3Part3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3454 : MoveTable := (.node moves3Part3452 moves3Part3453)
/-- Generated certificate helper. -/
noncomputable def moves3Part3455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3457 : MoveTable := (.node moves3Part3455 moves3Part3456)
/-- Generated certificate helper. -/
noncomputable def moves3Part3458 : MoveTable := (.node moves3Part3454 moves3Part3457)
/-- Generated certificate helper. -/
noncomputable def moves3Part3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3460 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3461 : MoveTable := (.node moves3Part3459 moves3Part3460)
/-- Generated certificate helper. -/
noncomputable def moves3Part3462 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3464 : MoveTable := (.node moves3Part3462 moves3Part3463)
/-- Generated certificate helper. -/
noncomputable def moves3Part3465 : MoveTable := (.node moves3Part3461 moves3Part3464)
/-- Generated certificate helper. -/
noncomputable def moves3Part3466 : MoveTable := (.node moves3Part3458 moves3Part3465)
/-- Generated certificate helper. -/
noncomputable def moves3Part3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3469 : MoveTable := (.node moves3Part3467 moves3Part3468)
/-- Generated certificate helper. -/
noncomputable def moves3Part3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3472 : MoveTable := (.node moves3Part3470 moves3Part3471)
/-- Generated certificate helper. -/
noncomputable def moves3Part3473 : MoveTable := (.node moves3Part3469 moves3Part3472)
/-- Generated certificate helper. -/
noncomputable def moves3Part3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3475 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3476 : MoveTable := (.node moves3Part3474 moves3Part3475)
/-- Generated certificate helper. -/
noncomputable def moves3Part3477 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3479 : MoveTable := (.node moves3Part3477 moves3Part3478)
/-- Generated certificate helper. -/
noncomputable def moves3Part3480 : MoveTable := (.node moves3Part3476 moves3Part3479)
/-- Generated certificate helper. -/
noncomputable def moves3Part3481 : MoveTable := (.node moves3Part3473 moves3Part3480)
/-- Generated certificate helper. -/
noncomputable def moves3Part3482 : MoveTable := (.node moves3Part3466 moves3Part3481)
/-- Generated certificate helper. -/
noncomputable def moves3Part3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3485 : MoveTable := (.node moves3Part3483 moves3Part3484)
/-- Generated certificate helper. -/
noncomputable def moves3Part3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3488 : MoveTable := (.node moves3Part3486 moves3Part3487)
/-- Generated certificate helper. -/
noncomputable def moves3Part3489 : MoveTable := (.node moves3Part3485 moves3Part3488)
/-- Generated certificate helper. -/
noncomputable def moves3Part3490 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3492 : MoveTable := (.node moves3Part3490 moves3Part3491)
/-- Generated certificate helper. -/
noncomputable def moves3Part3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3495 : MoveTable := (.node moves3Part3493 moves3Part3494)
/-- Generated certificate helper. -/
noncomputable def moves3Part3496 : MoveTable := (.node moves3Part3492 moves3Part3495)
/-- Generated certificate helper. -/
noncomputable def moves3Part3497 : MoveTable := (.node moves3Part3489 moves3Part3496)
/-- Generated certificate helper. -/
noncomputable def moves3Part3498 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3500 : MoveTable := (.node moves3Part3498 moves3Part3499)
/-- Generated certificate helper. -/
noncomputable def moves3Part3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3503 : MoveTable := (.node moves3Part3501 moves3Part3502)
/-- Generated certificate helper. -/
noncomputable def moves3Part3504 : MoveTable := (.node moves3Part3500 moves3Part3503)
/-- Generated certificate helper. -/
noncomputable def moves3Part3505 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3507 : MoveTable := (.node moves3Part3505 moves3Part3506)
/-- Generated certificate helper. -/
noncomputable def moves3Part3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3510 : MoveTable := (.node moves3Part3508 moves3Part3509)
/-- Generated certificate helper. -/
noncomputable def moves3Part3511 : MoveTable := (.node moves3Part3507 moves3Part3510)
/-- Generated certificate helper. -/
noncomputable def moves3Part3512 : MoveTable := (.node moves3Part3504 moves3Part3511)
/-- Generated certificate helper. -/
noncomputable def moves3Part3513 : MoveTable := (.node moves3Part3497 moves3Part3512)
/-- Generated certificate helper. -/
noncomputable def moves3Part3514 : MoveTable := (.node moves3Part3482 moves3Part3513)
/-- Generated certificate helper. -/
noncomputable def moves3Part3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3516 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3517 : MoveTable := (.node moves3Part3515 moves3Part3516)
/-- Generated certificate helper. -/
noncomputable def moves3Part3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3520 : MoveTable := (.node moves3Part3518 moves3Part3519)
/-- Generated certificate helper. -/
noncomputable def moves3Part3521 : MoveTable := (.node moves3Part3517 moves3Part3520)
/-- Generated certificate helper. -/
noncomputable def moves3Part3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3523 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3524 : MoveTable := (.node moves3Part3522 moves3Part3523)
/-- Generated certificate helper. -/
noncomputable def moves3Part3525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3527 : MoveTable := (.node moves3Part3525 moves3Part3526)
/-- Generated certificate helper. -/
noncomputable def moves3Part3528 : MoveTable := (.node moves3Part3524 moves3Part3527)
/-- Generated certificate helper. -/
noncomputable def moves3Part3529 : MoveTable := (.node moves3Part3521 moves3Part3528)
/-- Generated certificate helper. -/
noncomputable def moves3Part3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3531 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3532 : MoveTable := (.node moves3Part3530 moves3Part3531)
/-- Generated certificate helper. -/
noncomputable def moves3Part3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3535 : MoveTable := (.node moves3Part3533 moves3Part3534)
/-- Generated certificate helper. -/
noncomputable def moves3Part3536 : MoveTable := (.node moves3Part3532 moves3Part3535)
/-- Generated certificate helper. -/
noncomputable def moves3Part3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3539 : MoveTable := (.node moves3Part3537 moves3Part3538)
/-- Generated certificate helper. -/
noncomputable def moves3Part3540 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3542 : MoveTable := (.node moves3Part3540 moves3Part3541)
/-- Generated certificate helper. -/
noncomputable def moves3Part3543 : MoveTable := (.node moves3Part3539 moves3Part3542)
/-- Generated certificate helper. -/
noncomputable def moves3Part3544 : MoveTable := (.node moves3Part3536 moves3Part3543)
/-- Generated certificate helper. -/
noncomputable def moves3Part3545 : MoveTable := (.node moves3Part3529 moves3Part3544)
/-- Generated certificate helper. -/
noncomputable def moves3Part3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3547 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3548 : MoveTable := (.node moves3Part3546 moves3Part3547)
/-- Generated certificate helper. -/
noncomputable def moves3Part3549 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3551 : MoveTable := (.node moves3Part3549 moves3Part3550)
/-- Generated certificate helper. -/
noncomputable def moves3Part3552 : MoveTable := (.node moves3Part3548 moves3Part3551)
/-- Generated certificate helper. -/
noncomputable def moves3Part3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3555 : MoveTable := (.node moves3Part3553 moves3Part3554)
/-- Generated certificate helper. -/
noncomputable def moves3Part3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3558 : MoveTable := (.node moves3Part3556 moves3Part3557)
/-- Generated certificate helper. -/
noncomputable def moves3Part3559 : MoveTable := (.node moves3Part3555 moves3Part3558)
/-- Generated certificate helper. -/
noncomputable def moves3Part3560 : MoveTable := (.node moves3Part3552 moves3Part3559)
/-- Generated certificate helper. -/
noncomputable def moves3Part3561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3562 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3563 : MoveTable := (.node moves3Part3561 moves3Part3562)
/-- Generated certificate helper. -/
noncomputable def moves3Part3564 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3566 : MoveTable := (.node moves3Part3564 moves3Part3565)
/-- Generated certificate helper. -/
noncomputable def moves3Part3567 : MoveTable := (.node moves3Part3563 moves3Part3566)
/-- Generated certificate helper. -/
noncomputable def moves3Part3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3570 : MoveTable := (.node moves3Part3568 moves3Part3569)
/-- Generated certificate helper. -/
noncomputable def moves3Part3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3573 : MoveTable := (.node moves3Part3571 moves3Part3572)
/-- Generated certificate helper. -/
noncomputable def moves3Part3574 : MoveTable := (.node moves3Part3570 moves3Part3573)
/-- Generated certificate helper. -/
noncomputable def moves3Part3575 : MoveTable := (.node moves3Part3567 moves3Part3574)
/-- Generated certificate helper. -/
noncomputable def moves3Part3576 : MoveTable := (.node moves3Part3560 moves3Part3575)
/-- Generated certificate helper. -/
noncomputable def moves3Part3577 : MoveTable := (.node moves3Part3545 moves3Part3576)
/-- Generated certificate helper. -/
noncomputable def moves3Part3578 : MoveTable := (.node moves3Part3514 moves3Part3577)
/-- Generated certificate helper. -/
noncomputable def moves3Part3579 : MoveTable := (.node moves3Part3451 moves3Part3578)
/-- Generated certificate helper. -/
noncomputable def moves3Part3580 : MoveTable := (.node moves3Part3324 moves3Part3579)
/-- Generated certificate helper. -/
noncomputable def moves3Part3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3583 : MoveTable := (.node moves3Part3581 moves3Part3582)
/-- Generated certificate helper. -/
noncomputable def moves3Part3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3586 : MoveTable := (.node moves3Part3584 moves3Part3585)
/-- Generated certificate helper. -/
noncomputable def moves3Part3587 : MoveTable := (.node moves3Part3583 moves3Part3586)
/-- Generated certificate helper. -/
noncomputable def moves3Part3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3589 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3590 : MoveTable := (.node moves3Part3588 moves3Part3589)
/-- Generated certificate helper. -/
noncomputable def moves3Part3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3593 : MoveTable := (.node moves3Part3591 moves3Part3592)
/-- Generated certificate helper. -/
noncomputable def moves3Part3594 : MoveTable := (.node moves3Part3590 moves3Part3593)
/-- Generated certificate helper. -/
noncomputable def moves3Part3595 : MoveTable := (.node moves3Part3587 moves3Part3594)
/-- Generated certificate helper. -/
noncomputable def moves3Part3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3598 : MoveTable := (.node moves3Part3596 moves3Part3597)
/-- Generated certificate helper. -/
noncomputable def moves3Part3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3601 : MoveTable := (.node moves3Part3599 moves3Part3600)
/-- Generated certificate helper. -/
noncomputable def moves3Part3602 : MoveTable := (.node moves3Part3598 moves3Part3601)
/-- Generated certificate helper. -/
noncomputable def moves3Part3603 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3604 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3605 : MoveTable := (.node moves3Part3603 moves3Part3604)
/-- Generated certificate helper. -/
noncomputable def moves3Part3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3608 : MoveTable := (.node moves3Part3606 moves3Part3607)
/-- Generated certificate helper. -/
noncomputable def moves3Part3609 : MoveTable := (.node moves3Part3605 moves3Part3608)
/-- Generated certificate helper. -/
noncomputable def moves3Part3610 : MoveTable := (.node moves3Part3602 moves3Part3609)
/-- Generated certificate helper. -/
noncomputable def moves3Part3611 : MoveTable := (.node moves3Part3595 moves3Part3610)
/-- Generated certificate helper. -/
noncomputable def moves3Part3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3614 : MoveTable := (.node moves3Part3612 moves3Part3613)
/-- Generated certificate helper. -/
noncomputable def moves3Part3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3617 : MoveTable := (.node moves3Part3615 moves3Part3616)
/-- Generated certificate helper. -/
noncomputable def moves3Part3618 : MoveTable := (.node moves3Part3614 moves3Part3617)
/-- Generated certificate helper. -/
noncomputable def moves3Part3619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3621 : MoveTable := (.node moves3Part3619 moves3Part3620)
/-- Generated certificate helper. -/
noncomputable def moves3Part3622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3624 : MoveTable := (.node moves3Part3622 moves3Part3623)
/-- Generated certificate helper. -/
noncomputable def moves3Part3625 : MoveTable := (.node moves3Part3621 moves3Part3624)
/-- Generated certificate helper. -/
noncomputable def moves3Part3626 : MoveTable := (.node moves3Part3618 moves3Part3625)
/-- Generated certificate helper. -/
noncomputable def moves3Part3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3629 : MoveTable := (.node moves3Part3627 moves3Part3628)
/-- Generated certificate helper. -/
noncomputable def moves3Part3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3632 : MoveTable := (.node moves3Part3630 moves3Part3631)
/-- Generated certificate helper. -/
noncomputable def moves3Part3633 : MoveTable := (.node moves3Part3629 moves3Part3632)
/-- Generated certificate helper. -/
noncomputable def moves3Part3634 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3635 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3636 : MoveTable := (.node moves3Part3634 moves3Part3635)
/-- Generated certificate helper. -/
noncomputable def moves3Part3637 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3639 : MoveTable := (.node moves3Part3637 moves3Part3638)
/-- Generated certificate helper. -/
noncomputable def moves3Part3640 : MoveTable := (.node moves3Part3636 moves3Part3639)
/-- Generated certificate helper. -/
noncomputable def moves3Part3641 : MoveTable := (.node moves3Part3633 moves3Part3640)
/-- Generated certificate helper. -/
noncomputable def moves3Part3642 : MoveTable := (.node moves3Part3626 moves3Part3641)
/-- Generated certificate helper. -/
noncomputable def moves3Part3643 : MoveTable := (.node moves3Part3611 moves3Part3642)
/-- Generated certificate helper. -/
noncomputable def moves3Part3644 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3646 : MoveTable := (.node moves3Part3644 moves3Part3645)
/-- Generated certificate helper. -/
noncomputable def moves3Part3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3649 : MoveTable := (.node moves3Part3647 moves3Part3648)
/-- Generated certificate helper. -/
noncomputable def moves3Part3650 : MoveTable := (.node moves3Part3646 moves3Part3649)
/-- Generated certificate helper. -/
noncomputable def moves3Part3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3653 : MoveTable := (.node moves3Part3651 moves3Part3652)
/-- Generated certificate helper. -/
noncomputable def moves3Part3654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3656 : MoveTable := (.node moves3Part3654 moves3Part3655)
/-- Generated certificate helper. -/
noncomputable def moves3Part3657 : MoveTable := (.node moves3Part3653 moves3Part3656)
/-- Generated certificate helper. -/
noncomputable def moves3Part3658 : MoveTable := (.node moves3Part3650 moves3Part3657)
/-- Generated certificate helper. -/
noncomputable def moves3Part3659 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3661 : MoveTable := (.node moves3Part3659 moves3Part3660)
/-- Generated certificate helper. -/
noncomputable def moves3Part3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3664 : MoveTable := (.node moves3Part3662 moves3Part3663)
/-- Generated certificate helper. -/
noncomputable def moves3Part3665 : MoveTable := (.node moves3Part3661 moves3Part3664)
/-- Generated certificate helper. -/
noncomputable def moves3Part3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3668 : MoveTable := (.node moves3Part3666 moves3Part3667)
/-- Generated certificate helper. -/
noncomputable def moves3Part3669 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3671 : MoveTable := (.node moves3Part3669 moves3Part3670)
/-- Generated certificate helper. -/
noncomputable def moves3Part3672 : MoveTable := (.node moves3Part3668 moves3Part3671)
/-- Generated certificate helper. -/
noncomputable def moves3Part3673 : MoveTable := (.node moves3Part3665 moves3Part3672)
/-- Generated certificate helper. -/
noncomputable def moves3Part3674 : MoveTable := (.node moves3Part3658 moves3Part3673)
/-- Generated certificate helper. -/
noncomputable def moves3Part3675 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3677 : MoveTable := (.node moves3Part3675 moves3Part3676)
/-- Generated certificate helper. -/
noncomputable def moves3Part3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3680 : MoveTable := (.node moves3Part3678 moves3Part3679)
/-- Generated certificate helper. -/
noncomputable def moves3Part3681 : MoveTable := (.node moves3Part3677 moves3Part3680)
/-- Generated certificate helper. -/
noncomputable def moves3Part3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3684 : MoveTable := (.node moves3Part3682 moves3Part3683)
/-- Generated certificate helper. -/
noncomputable def moves3Part3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3686 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3687 : MoveTable := (.node moves3Part3685 moves3Part3686)
/-- Generated certificate helper. -/
noncomputable def moves3Part3688 : MoveTable := (.node moves3Part3684 moves3Part3687)
/-- Generated certificate helper. -/
noncomputable def moves3Part3689 : MoveTable := (.node moves3Part3681 moves3Part3688)
/-- Generated certificate helper. -/
noncomputable def moves3Part3690 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3692 : MoveTable := (.node moves3Part3690 moves3Part3691)
/-- Generated certificate helper. -/
noncomputable def moves3Part3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3695 : MoveTable := (.node moves3Part3693 moves3Part3694)
/-- Generated certificate helper. -/
noncomputable def moves3Part3696 : MoveTable := (.node moves3Part3692 moves3Part3695)
/-- Generated certificate helper. -/
noncomputable def moves3Part3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3699 : MoveTable := (.node moves3Part3697 moves3Part3698)
/-- Generated certificate helper. -/
noncomputable def moves3Part3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3701 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3702 : MoveTable := (.node moves3Part3700 moves3Part3701)
/-- Generated certificate helper. -/
noncomputable def moves3Part3703 : MoveTable := (.node moves3Part3699 moves3Part3702)
/-- Generated certificate helper. -/
noncomputable def moves3Part3704 : MoveTable := (.node moves3Part3696 moves3Part3703)
/-- Generated certificate helper. -/
noncomputable def moves3Part3705 : MoveTable := (.node moves3Part3689 moves3Part3704)
/-- Generated certificate helper. -/
noncomputable def moves3Part3706 : MoveTable := (.node moves3Part3674 moves3Part3705)
/-- Generated certificate helper. -/
noncomputable def moves3Part3707 : MoveTable := (.node moves3Part3643 moves3Part3706)
/-- Generated certificate helper. -/
noncomputable def moves3Part3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3709 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3710 : MoveTable := (.node moves3Part3708 moves3Part3709)
/-- Generated certificate helper. -/
noncomputable def moves3Part3711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3713 : MoveTable := (.node moves3Part3711 moves3Part3712)
/-- Generated certificate helper. -/
noncomputable def moves3Part3714 : MoveTable := (.node moves3Part3710 moves3Part3713)
/-- Generated certificate helper. -/
noncomputable def moves3Part3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3717 : MoveTable := (.node moves3Part3715 moves3Part3716)
/-- Generated certificate helper. -/
noncomputable def moves3Part3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3720 : MoveTable := (.node moves3Part3718 moves3Part3719)
/-- Generated certificate helper. -/
noncomputable def moves3Part3721 : MoveTable := (.node moves3Part3717 moves3Part3720)
/-- Generated certificate helper. -/
noncomputable def moves3Part3722 : MoveTable := (.node moves3Part3714 moves3Part3721)
/-- Generated certificate helper. -/
noncomputable def moves3Part3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3725 : MoveTable := (.node moves3Part3723 moves3Part3724)
/-- Generated certificate helper. -/
noncomputable def moves3Part3726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3728 : MoveTable := (.node moves3Part3726 moves3Part3727)
/-- Generated certificate helper. -/
noncomputable def moves3Part3729 : MoveTable := (.node moves3Part3725 moves3Part3728)
/-- Generated certificate helper. -/
noncomputable def moves3Part3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3732 : MoveTable := (.node moves3Part3730 moves3Part3731)
/-- Generated certificate helper. -/
noncomputable def moves3Part3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3735 : MoveTable := (.node moves3Part3733 moves3Part3734)
/-- Generated certificate helper. -/
noncomputable def moves3Part3736 : MoveTable := (.node moves3Part3732 moves3Part3735)
/-- Generated certificate helper. -/
noncomputable def moves3Part3737 : MoveTable := (.node moves3Part3729 moves3Part3736)
/-- Generated certificate helper. -/
noncomputable def moves3Part3738 : MoveTable := (.node moves3Part3722 moves3Part3737)
/-- Generated certificate helper. -/
noncomputable def moves3Part3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3741 : MoveTable := (.node moves3Part3739 moves3Part3740)
/-- Generated certificate helper. -/
noncomputable def moves3Part3742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3743 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3744 : MoveTable := (.node moves3Part3742 moves3Part3743)
/-- Generated certificate helper. -/
noncomputable def moves3Part3745 : MoveTable := (.node moves3Part3741 moves3Part3744)
/-- Generated certificate helper. -/
noncomputable def moves3Part3746 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3748 : MoveTable := (.node moves3Part3746 moves3Part3747)
/-- Generated certificate helper. -/
noncomputable def moves3Part3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3751 : MoveTable := (.node moves3Part3749 moves3Part3750)
/-- Generated certificate helper. -/
noncomputable def moves3Part3752 : MoveTable := (.node moves3Part3748 moves3Part3751)
/-- Generated certificate helper. -/
noncomputable def moves3Part3753 : MoveTable := (.node moves3Part3745 moves3Part3752)
/-- Generated certificate helper. -/
noncomputable def moves3Part3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3756 : MoveTable := (.node moves3Part3754 moves3Part3755)
/-- Generated certificate helper. -/
noncomputable def moves3Part3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3758 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3759 : MoveTable := (.node moves3Part3757 moves3Part3758)
/-- Generated certificate helper. -/
noncomputable def moves3Part3760 : MoveTable := (.node moves3Part3756 moves3Part3759)
/-- Generated certificate helper. -/
noncomputable def moves3Part3761 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3763 : MoveTable := (.node moves3Part3761 moves3Part3762)
/-- Generated certificate helper. -/
noncomputable def moves3Part3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3766 : MoveTable := (.node moves3Part3764 moves3Part3765)
/-- Generated certificate helper. -/
noncomputable def moves3Part3767 : MoveTable := (.node moves3Part3763 moves3Part3766)
/-- Generated certificate helper. -/
noncomputable def moves3Part3768 : MoveTable := (.node moves3Part3760 moves3Part3767)
/-- Generated certificate helper. -/
noncomputable def moves3Part3769 : MoveTable := (.node moves3Part3753 moves3Part3768)
/-- Generated certificate helper. -/
noncomputable def moves3Part3770 : MoveTable := (.node moves3Part3738 moves3Part3769)
/-- Generated certificate helper. -/
noncomputable def moves3Part3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3773 : MoveTable := (.node moves3Part3771 moves3Part3772)
/-- Generated certificate helper. -/
noncomputable def moves3Part3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3776 : MoveTable := (.node moves3Part3774 moves3Part3775)
/-- Generated certificate helper. -/
noncomputable def moves3Part3777 : MoveTable := (.node moves3Part3773 moves3Part3776)
/-- Generated certificate helper. -/
noncomputable def moves3Part3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3779 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3780 : MoveTable := (.node moves3Part3778 moves3Part3779)
/-- Generated certificate helper. -/
noncomputable def moves3Part3781 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3783 : MoveTable := (.node moves3Part3781 moves3Part3782)
/-- Generated certificate helper. -/
noncomputable def moves3Part3784 : MoveTable := (.node moves3Part3780 moves3Part3783)
/-- Generated certificate helper. -/
noncomputable def moves3Part3785 : MoveTable := (.node moves3Part3777 moves3Part3784)
/-- Generated certificate helper. -/
noncomputable def moves3Part3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3788 : MoveTable := (.node moves3Part3786 moves3Part3787)
/-- Generated certificate helper. -/
noncomputable def moves3Part3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3791 : MoveTable := (.node moves3Part3789 moves3Part3790)
/-- Generated certificate helper. -/
noncomputable def moves3Part3792 : MoveTable := (.node moves3Part3788 moves3Part3791)
/-- Generated certificate helper. -/
noncomputable def moves3Part3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3794 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3795 : MoveTable := (.node moves3Part3793 moves3Part3794)
/-- Generated certificate helper. -/
noncomputable def moves3Part3796 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3798 : MoveTable := (.node moves3Part3796 moves3Part3797)
/-- Generated certificate helper. -/
noncomputable def moves3Part3799 : MoveTable := (.node moves3Part3795 moves3Part3798)
/-- Generated certificate helper. -/
noncomputable def moves3Part3800 : MoveTable := (.node moves3Part3792 moves3Part3799)
/-- Generated certificate helper. -/
noncomputable def moves3Part3801 : MoveTable := (.node moves3Part3785 moves3Part3800)
/-- Generated certificate helper. -/
noncomputable def moves3Part3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3804 : MoveTable := (.node moves3Part3802 moves3Part3803)
/-- Generated certificate helper. -/
noncomputable def moves3Part3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3807 : MoveTable := (.node moves3Part3805 moves3Part3806)
/-- Generated certificate helper. -/
noncomputable def moves3Part3808 : MoveTable := (.node moves3Part3804 moves3Part3807)
/-- Generated certificate helper. -/
noncomputable def moves3Part3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3810 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3811 : MoveTable := (.node moves3Part3809 moves3Part3810)
/-- Generated certificate helper. -/
noncomputable def moves3Part3812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3814 : MoveTable := (.node moves3Part3812 moves3Part3813)
/-- Generated certificate helper. -/
noncomputable def moves3Part3815 : MoveTable := (.node moves3Part3811 moves3Part3814)
/-- Generated certificate helper. -/
noncomputable def moves3Part3816 : MoveTable := (.node moves3Part3808 moves3Part3815)
/-- Generated certificate helper. -/
noncomputable def moves3Part3817 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3819 : MoveTable := (.node moves3Part3817 moves3Part3818)
/-- Generated certificate helper. -/
noncomputable def moves3Part3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3822 : MoveTable := (.node moves3Part3820 moves3Part3821)
/-- Generated certificate helper. -/
noncomputable def moves3Part3823 : MoveTable := (.node moves3Part3819 moves3Part3822)
/-- Generated certificate helper. -/
noncomputable def moves3Part3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3825 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3826 : MoveTable := (.node moves3Part3824 moves3Part3825)
/-- Generated certificate helper. -/
noncomputable def moves3Part3827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3829 : MoveTable := (.node moves3Part3827 moves3Part3828)
/-- Generated certificate helper. -/
noncomputable def moves3Part3830 : MoveTable := (.node moves3Part3826 moves3Part3829)
/-- Generated certificate helper. -/
noncomputable def moves3Part3831 : MoveTable := (.node moves3Part3823 moves3Part3830)
/-- Generated certificate helper. -/
noncomputable def moves3Part3832 : MoveTable := (.node moves3Part3816 moves3Part3831)
/-- Generated certificate helper. -/
noncomputable def moves3Part3833 : MoveTable := (.node moves3Part3801 moves3Part3832)
/-- Generated certificate helper. -/
noncomputable def moves3Part3834 : MoveTable := (.node moves3Part3770 moves3Part3833)
/-- Generated certificate helper. -/
noncomputable def moves3Part3835 : MoveTable := (.node moves3Part3707 moves3Part3834)
/-- Generated certificate helper. -/
noncomputable def moves3Part3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3837 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3838 : MoveTable := (.node moves3Part3836 moves3Part3837)
/-- Generated certificate helper. -/
noncomputable def moves3Part3839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3841 : MoveTable := (.node moves3Part3839 moves3Part3840)
/-- Generated certificate helper. -/
noncomputable def moves3Part3842 : MoveTable := (.node moves3Part3838 moves3Part3841)
/-- Generated certificate helper. -/
noncomputable def moves3Part3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3845 : MoveTable := (.node moves3Part3843 moves3Part3844)
/-- Generated certificate helper. -/
noncomputable def moves3Part3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3848 : MoveTable := (.node moves3Part3846 moves3Part3847)
/-- Generated certificate helper. -/
noncomputable def moves3Part3849 : MoveTable := (.node moves3Part3845 moves3Part3848)
/-- Generated certificate helper. -/
noncomputable def moves3Part3850 : MoveTable := (.node moves3Part3842 moves3Part3849)
/-- Generated certificate helper. -/
noncomputable def moves3Part3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3853 : MoveTable := (.node moves3Part3851 moves3Part3852)
/-- Generated certificate helper. -/
noncomputable def moves3Part3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3856 : MoveTable := (.node moves3Part3854 moves3Part3855)
/-- Generated certificate helper. -/
noncomputable def moves3Part3857 : MoveTable := (.node moves3Part3853 moves3Part3856)
/-- Generated certificate helper. -/
noncomputable def moves3Part3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3860 : MoveTable := (.node moves3Part3858 moves3Part3859)
/-- Generated certificate helper. -/
noncomputable def moves3Part3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3863 : MoveTable := (.node moves3Part3861 moves3Part3862)
/-- Generated certificate helper. -/
noncomputable def moves3Part3864 : MoveTable := (.node moves3Part3860 moves3Part3863)
/-- Generated certificate helper. -/
noncomputable def moves3Part3865 : MoveTable := (.node moves3Part3857 moves3Part3864)
/-- Generated certificate helper. -/
noncomputable def moves3Part3866 : MoveTable := (.node moves3Part3850 moves3Part3865)
/-- Generated certificate helper. -/
noncomputable def moves3Part3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3869 : MoveTable := (.node moves3Part3867 moves3Part3868)
/-- Generated certificate helper. -/
noncomputable def moves3Part3870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3872 : MoveTable := (.node moves3Part3870 moves3Part3871)
/-- Generated certificate helper. -/
noncomputable def moves3Part3873 : MoveTable := (.node moves3Part3869 moves3Part3872)
/-- Generated certificate helper. -/
noncomputable def moves3Part3874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3876 : MoveTable := (.node moves3Part3874 moves3Part3875)
/-- Generated certificate helper. -/
noncomputable def moves3Part3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3879 : MoveTable := (.node moves3Part3877 moves3Part3878)
/-- Generated certificate helper. -/
noncomputable def moves3Part3880 : MoveTable := (.node moves3Part3876 moves3Part3879)
/-- Generated certificate helper. -/
noncomputable def moves3Part3881 : MoveTable := (.node moves3Part3873 moves3Part3880)
/-- Generated certificate helper. -/
noncomputable def moves3Part3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3884 : MoveTable := (.node moves3Part3882 moves3Part3883)
/-- Generated certificate helper. -/
noncomputable def moves3Part3885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3886 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3887 : MoveTable := (.node moves3Part3885 moves3Part3886)
/-- Generated certificate helper. -/
noncomputable def moves3Part3888 : MoveTable := (.node moves3Part3884 moves3Part3887)
/-- Generated certificate helper. -/
noncomputable def moves3Part3889 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3891 : MoveTable := (.node moves3Part3889 moves3Part3890)
/-- Generated certificate helper. -/
noncomputable def moves3Part3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3894 : MoveTable := (.node moves3Part3892 moves3Part3893)
/-- Generated certificate helper. -/
noncomputable def moves3Part3895 : MoveTable := (.node moves3Part3891 moves3Part3894)
/-- Generated certificate helper. -/
noncomputable def moves3Part3896 : MoveTable := (.node moves3Part3888 moves3Part3895)
/-- Generated certificate helper. -/
noncomputable def moves3Part3897 : MoveTable := (.node moves3Part3881 moves3Part3896)
/-- Generated certificate helper. -/
noncomputable def moves3Part3898 : MoveTable := (.node moves3Part3866 moves3Part3897)
/-- Generated certificate helper. -/
noncomputable def moves3Part3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3901 : MoveTable := (.node moves3Part3899 moves3Part3900)
/-- Generated certificate helper. -/
noncomputable def moves3Part3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3904 : MoveTable := (.node moves3Part3902 moves3Part3903)
/-- Generated certificate helper. -/
noncomputable def moves3Part3905 : MoveTable := (.node moves3Part3901 moves3Part3904)
/-- Generated certificate helper. -/
noncomputable def moves3Part3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3908 : MoveTable := (.node moves3Part3906 moves3Part3907)
/-- Generated certificate helper. -/
noncomputable def moves3Part3909 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3911 : MoveTable := (.node moves3Part3909 moves3Part3910)
/-- Generated certificate helper. -/
noncomputable def moves3Part3912 : MoveTable := (.node moves3Part3908 moves3Part3911)
/-- Generated certificate helper. -/
noncomputable def moves3Part3913 : MoveTable := (.node moves3Part3905 moves3Part3912)
/-- Generated certificate helper. -/
noncomputable def moves3Part3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3916 : MoveTable := (.node moves3Part3914 moves3Part3915)
/-- Generated certificate helper. -/
noncomputable def moves3Part3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3919 : MoveTable := (.node moves3Part3917 moves3Part3918)
/-- Generated certificate helper. -/
noncomputable def moves3Part3920 : MoveTable := (.node moves3Part3916 moves3Part3919)
/-- Generated certificate helper. -/
noncomputable def moves3Part3921 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3922 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3923 : MoveTable := (.node moves3Part3921 moves3Part3922)
/-- Generated certificate helper. -/
noncomputable def moves3Part3924 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3926 : MoveTable := (.node moves3Part3924 moves3Part3925)
/-- Generated certificate helper. -/
noncomputable def moves3Part3927 : MoveTable := (.node moves3Part3923 moves3Part3926)
/-- Generated certificate helper. -/
noncomputable def moves3Part3928 : MoveTable := (.node moves3Part3920 moves3Part3927)
/-- Generated certificate helper. -/
noncomputable def moves3Part3929 : MoveTable := (.node moves3Part3913 moves3Part3928)
/-- Generated certificate helper. -/
noncomputable def moves3Part3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3932 : MoveTable := (.node moves3Part3930 moves3Part3931)
/-- Generated certificate helper. -/
noncomputable def moves3Part3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3935 : MoveTable := (.node moves3Part3933 moves3Part3934)
/-- Generated certificate helper. -/
noncomputable def moves3Part3936 : MoveTable := (.node moves3Part3932 moves3Part3935)
/-- Generated certificate helper. -/
noncomputable def moves3Part3937 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3939 : MoveTable := (.node moves3Part3937 moves3Part3938)
/-- Generated certificate helper. -/
noncomputable def moves3Part3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3942 : MoveTable := (.node moves3Part3940 moves3Part3941)
/-- Generated certificate helper. -/
noncomputable def moves3Part3943 : MoveTable := (.node moves3Part3939 moves3Part3942)
/-- Generated certificate helper. -/
noncomputable def moves3Part3944 : MoveTable := (.node moves3Part3936 moves3Part3943)
/-- Generated certificate helper. -/
noncomputable def moves3Part3945 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3947 : MoveTable := (.node moves3Part3945 moves3Part3946)
/-- Generated certificate helper. -/
noncomputable def moves3Part3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3950 : MoveTable := (.node moves3Part3948 moves3Part3949)
/-- Generated certificate helper. -/
noncomputable def moves3Part3951 : MoveTable := (.node moves3Part3947 moves3Part3950)
/-- Generated certificate helper. -/
noncomputable def moves3Part3952 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3954 : MoveTable := (.node moves3Part3952 moves3Part3953)
/-- Generated certificate helper. -/
noncomputable def moves3Part3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3957 : MoveTable := (.node moves3Part3955 moves3Part3956)
/-- Generated certificate helper. -/
noncomputable def moves3Part3958 : MoveTable := (.node moves3Part3954 moves3Part3957)
/-- Generated certificate helper. -/
noncomputable def moves3Part3959 : MoveTable := (.node moves3Part3951 moves3Part3958)
/-- Generated certificate helper. -/
noncomputable def moves3Part3960 : MoveTable := (.node moves3Part3944 moves3Part3959)
/-- Generated certificate helper. -/
noncomputable def moves3Part3961 : MoveTable := (.node moves3Part3929 moves3Part3960)
/-- Generated certificate helper. -/
noncomputable def moves3Part3962 : MoveTable := (.node moves3Part3898 moves3Part3961)
/-- Generated certificate helper. -/
noncomputable def moves3Part3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3964 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3965 : MoveTable := (.node moves3Part3963 moves3Part3964)
/-- Generated certificate helper. -/
noncomputable def moves3Part3966 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3968 : MoveTable := (.node moves3Part3966 moves3Part3967)
/-- Generated certificate helper. -/
noncomputable def moves3Part3969 : MoveTable := (.node moves3Part3965 moves3Part3968)
/-- Generated certificate helper. -/
noncomputable def moves3Part3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3971 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3972 : MoveTable := (.node moves3Part3970 moves3Part3971)
/-- Generated certificate helper. -/
noncomputable def moves3Part3973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3975 : MoveTable := (.node moves3Part3973 moves3Part3974)
/-- Generated certificate helper. -/
noncomputable def moves3Part3976 : MoveTable := (.node moves3Part3972 moves3Part3975)
/-- Generated certificate helper. -/
noncomputable def moves3Part3977 : MoveTable := (.node moves3Part3969 moves3Part3976)
/-- Generated certificate helper. -/
noncomputable def moves3Part3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3979 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3980 : MoveTable := (.node moves3Part3978 moves3Part3979)
/-- Generated certificate helper. -/
noncomputable def moves3Part3981 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3983 : MoveTable := (.node moves3Part3981 moves3Part3982)
/-- Generated certificate helper. -/
noncomputable def moves3Part3984 : MoveTable := (.node moves3Part3980 moves3Part3983)
/-- Generated certificate helper. -/
noncomputable def moves3Part3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3987 : MoveTable := (.node moves3Part3985 moves3Part3986)
/-- Generated certificate helper. -/
noncomputable def moves3Part3988 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3990 : MoveTable := (.node moves3Part3988 moves3Part3989)
/-- Generated certificate helper. -/
noncomputable def moves3Part3991 : MoveTable := (.node moves3Part3987 moves3Part3990)
/-- Generated certificate helper. -/
noncomputable def moves3Part3992 : MoveTable := (.node moves3Part3984 moves3Part3991)
/-- Generated certificate helper. -/
noncomputable def moves3Part3993 : MoveTable := (.node moves3Part3977 moves3Part3992)
/-- Generated certificate helper. -/
noncomputable def moves3Part3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3996 : MoveTable := (.node moves3Part3994 moves3Part3995)
/-- Generated certificate helper. -/
noncomputable def moves3Part3997 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part3999 : MoveTable := (.node moves3Part3997 moves3Part3998)
/-- Generated certificate helper. -/
noncomputable def moves3Part4000 : MoveTable := (.node moves3Part3996 moves3Part3999)
/-- Generated certificate helper. -/
noncomputable def moves3Part4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4003 : MoveTable := (.node moves3Part4001 moves3Part4002)
/-- Generated certificate helper. -/
noncomputable def moves3Part4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4006 : MoveTable := (.node moves3Part4004 moves3Part4005)
/-- Generated certificate helper. -/
noncomputable def moves3Part4007 : MoveTable := (.node moves3Part4003 moves3Part4006)
/-- Generated certificate helper. -/
noncomputable def moves3Part4008 : MoveTable := (.node moves3Part4000 moves3Part4007)
/-- Generated certificate helper. -/
noncomputable def moves3Part4009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4011 : MoveTable := (.node moves3Part4009 moves3Part4010)
/-- Generated certificate helper. -/
noncomputable def moves3Part4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4014 : MoveTable := (.node moves3Part4012 moves3Part4013)
/-- Generated certificate helper. -/
noncomputable def moves3Part4015 : MoveTable := (.node moves3Part4011 moves3Part4014)
/-- Generated certificate helper. -/
noncomputable def moves3Part4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4018 : MoveTable := (.node moves3Part4016 moves3Part4017)
/-- Generated certificate helper. -/
noncomputable def moves3Part4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4021 : MoveTable := (.node moves3Part4019 moves3Part4020)
/-- Generated certificate helper. -/
noncomputable def moves3Part4022 : MoveTable := (.node moves3Part4018 moves3Part4021)
/-- Generated certificate helper. -/
noncomputable def moves3Part4023 : MoveTable := (.node moves3Part4015 moves3Part4022)
/-- Generated certificate helper. -/
noncomputable def moves3Part4024 : MoveTable := (.node moves3Part4008 moves3Part4023)
/-- Generated certificate helper. -/
noncomputable def moves3Part4025 : MoveTable := (.node moves3Part3993 moves3Part4024)
/-- Generated certificate helper. -/
noncomputable def moves3Part4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4027 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4028 : MoveTable := (.node moves3Part4026 moves3Part4027)
/-- Generated certificate helper. -/
noncomputable def moves3Part4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4031 : MoveTable := (.node moves3Part4029 moves3Part4030)
/-- Generated certificate helper. -/
noncomputable def moves3Part4032 : MoveTable := (.node moves3Part4028 moves3Part4031)
/-- Generated certificate helper. -/
noncomputable def moves3Part4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4034 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4035 : MoveTable := (.node moves3Part4033 moves3Part4034)
/-- Generated certificate helper. -/
noncomputable def moves3Part4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4038 : MoveTable := (.node moves3Part4036 moves3Part4037)
/-- Generated certificate helper. -/
noncomputable def moves3Part4039 : MoveTable := (.node moves3Part4035 moves3Part4038)
/-- Generated certificate helper. -/
noncomputable def moves3Part4040 : MoveTable := (.node moves3Part4032 moves3Part4039)
/-- Generated certificate helper. -/
noncomputable def moves3Part4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4043 : MoveTable := (.node moves3Part4041 moves3Part4042)
/-- Generated certificate helper. -/
noncomputable def moves3Part4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4046 : MoveTable := (.node moves3Part4044 moves3Part4045)
/-- Generated certificate helper. -/
noncomputable def moves3Part4047 : MoveTable := (.node moves3Part4043 moves3Part4046)
/-- Generated certificate helper. -/
noncomputable def moves3Part4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4049 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4050 : MoveTable := (.node moves3Part4048 moves3Part4049)
/-- Generated certificate helper. -/
noncomputable def moves3Part4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4053 : MoveTable := (.node moves3Part4051 moves3Part4052)
/-- Generated certificate helper. -/
noncomputable def moves3Part4054 : MoveTable := (.node moves3Part4050 moves3Part4053)
/-- Generated certificate helper. -/
noncomputable def moves3Part4055 : MoveTable := (.node moves3Part4047 moves3Part4054)
/-- Generated certificate helper. -/
noncomputable def moves3Part4056 : MoveTable := (.node moves3Part4040 moves3Part4055)
/-- Generated certificate helper. -/
noncomputable def moves3Part4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4059 : MoveTable := (.node moves3Part4057 moves3Part4058)
/-- Generated certificate helper. -/
noncomputable def moves3Part4060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4062 : MoveTable := (.node moves3Part4060 moves3Part4061)
/-- Generated certificate helper. -/
noncomputable def moves3Part4063 : MoveTable := (.node moves3Part4059 moves3Part4062)
/-- Generated certificate helper. -/
noncomputable def moves3Part4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4065 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4066 : MoveTable := (.node moves3Part4064 moves3Part4065)
/-- Generated certificate helper. -/
noncomputable def moves3Part4067 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4069 : MoveTable := (.node moves3Part4067 moves3Part4068)
/-- Generated certificate helper. -/
noncomputable def moves3Part4070 : MoveTable := (.node moves3Part4066 moves3Part4069)
/-- Generated certificate helper. -/
noncomputable def moves3Part4071 : MoveTable := (.node moves3Part4063 moves3Part4070)
/-- Generated certificate helper. -/
noncomputable def moves3Part4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4074 : MoveTable := (.node moves3Part4072 moves3Part4073)
/-- Generated certificate helper. -/
noncomputable def moves3Part4075 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4077 : MoveTable := (.node moves3Part4075 moves3Part4076)
/-- Generated certificate helper. -/
noncomputable def moves3Part4078 : MoveTable := (.node moves3Part4074 moves3Part4077)
/-- Generated certificate helper. -/
noncomputable def moves3Part4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4080 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4081 : MoveTable := (.node moves3Part4079 moves3Part4080)
/-- Generated certificate helper. -/
noncomputable def moves3Part4082 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves3Part4084 : MoveTable := (.node moves3Part4082 moves3Part4083)
/-- Generated certificate helper. -/
noncomputable def moves3Part4085 : MoveTable := (.node moves3Part4081 moves3Part4084)
/-- Generated certificate helper. -/
noncomputable def moves3Part4086 : MoveTable := (.node moves3Part4078 moves3Part4085)
/-- Generated certificate helper. -/
noncomputable def moves3Part4087 : MoveTable := (.node moves3Part4071 moves3Part4086)
/-- Generated certificate helper. -/
noncomputable def moves3Part4088 : MoveTable := (.node moves3Part4056 moves3Part4087)
/-- Generated certificate helper. -/
noncomputable def moves3Part4089 : MoveTable := (.node moves3Part4025 moves3Part4088)
/-- Generated certificate helper. -/
noncomputable def moves3Part4090 : MoveTable := (.node moves3Part3962 moves3Part4089)
/-- Generated certificate helper. -/
noncomputable def moves3Part4091 : MoveTable := (.node moves3Part3835 moves3Part4090)
/-- Generated certificate helper. -/
noncomputable def moves3Part4092 : MoveTable := (.node moves3Part3580 moves3Part4091)
/-- Generated certificate helper. -/
noncomputable def moves3Part4093 : MoveTable := (.node moves3Part3069 moves3Part4092)
/-- Generated certificate helper. -/
noncomputable def moves3Part4094 : MoveTable := (.node moves3Part2046 moves3Part4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves3Part4094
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
