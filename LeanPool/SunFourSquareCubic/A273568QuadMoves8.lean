/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568Field23
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Quad Moves8 -/

@[expose] public section

namespace Sun273568.Quad.Prune8
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Field



/-- The moves data for the quad moves8 construction. -/
noncomputable def moves8Part0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x8b4ab386e073ec6a208a9b2a910e50,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x270d, 0x8cc27b2eed022099098ea0c8532aaf,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0002 : MoveTable := (.node moves8Part0000 moves8Part0001)
/-- Generated certificate helper. -/
noncomputable def moves8Part0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x6dd76386714c100730527d54629074,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2, -2), (2, 1,
    -2), (2, -2, 1)), 0, 0x1b1a, 0x5c27595b1359ee51114848624d593,
    0x31537090ebdb276999b8b63b26815940851e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0005 : MoveTable := (.node moves8Part0003 moves8Part0004)
/-- Generated certificate helper. -/
noncomputable def moves8Part0006 : MoveTable := (.node moves8Part0002 moves8Part0005)
/-- Generated certificate helper. -/
noncomputable def moves8Part0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0009 : MoveTable := (.node moves8Part0007 moves8Part0008)
/-- Generated certificate helper. -/
noncomputable def moves8Part0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0012 : MoveTable := (.node moves8Part0010 moves8Part0011)
/-- Generated certificate helper. -/
noncomputable def moves8Part0013 : MoveTable := (.node moves8Part0009 moves8Part0012)
/-- Generated certificate helper. -/
noncomputable def moves8Part0014 : MoveTable := (.node moves8Part0006 moves8Part0013)
/-- Generated certificate helper. -/
noncomputable def moves8Part0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0017 : MoveTable := (.node moves8Part0015 moves8Part0016)
/-- Generated certificate helper. -/
noncomputable def moves8Part0018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0020 : MoveTable := (.node moves8Part0018 moves8Part0019)
/-- Generated certificate helper. -/
noncomputable def moves8Part0021 : MoveTable := (.node moves8Part0017 moves8Part0020)
/-- Generated certificate helper. -/
noncomputable def moves8Part0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0024 : MoveTable := (.node moves8Part0022 moves8Part0023)
/-- Generated certificate helper. -/
noncomputable def moves8Part0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0027 : MoveTable := (.node moves8Part0025 moves8Part0026)
/-- Generated certificate helper. -/
noncomputable def moves8Part0028 : MoveTable := (.node moves8Part0024 moves8Part0027)
/-- Generated certificate helper. -/
noncomputable def moves8Part0029 : MoveTable := (.node moves8Part0021 moves8Part0028)
/-- Generated certificate helper. -/
noncomputable def moves8Part0030 : MoveTable := (.node moves8Part0014 moves8Part0029)
/-- Generated certificate helper. -/
noncomputable def moves8Part0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0033 : MoveTable := (.node moves8Part0031 moves8Part0032)
/-- Generated certificate helper. -/
noncomputable def moves8Part0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0035 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0036 : MoveTable := (.node moves8Part0034 moves8Part0035)
/-- Generated certificate helper. -/
noncomputable def moves8Part0037 : MoveTable := (.node moves8Part0033 moves8Part0036)
/-- Generated certificate helper. -/
noncomputable def moves8Part0038 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0040 : MoveTable := (.node moves8Part0038 moves8Part0039)
/-- Generated certificate helper. -/
noncomputable def moves8Part0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0043 : MoveTable := (.node moves8Part0041 moves8Part0042)
/-- Generated certificate helper. -/
noncomputable def moves8Part0044 : MoveTable := (.node moves8Part0040 moves8Part0043)
/-- Generated certificate helper. -/
noncomputable def moves8Part0045 : MoveTable := (.node moves8Part0037 moves8Part0044)
/-- Generated certificate helper. -/
noncomputable def moves8Part0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0048 : MoveTable := (.node moves8Part0046 moves8Part0047)
/-- Generated certificate helper. -/
noncomputable def moves8Part0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0050 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0051 : MoveTable := (.node moves8Part0049 moves8Part0050)
/-- Generated certificate helper. -/
noncomputable def moves8Part0052 : MoveTable := (.node moves8Part0048 moves8Part0051)
/-- Generated certificate helper. -/
noncomputable def moves8Part0053 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0055 : MoveTable := (.node moves8Part0053 moves8Part0054)
/-- Generated certificate helper. -/
noncomputable def moves8Part0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0058 : MoveTable := (.node moves8Part0056 moves8Part0057)
/-- Generated certificate helper. -/
noncomputable def moves8Part0059 : MoveTable := (.node moves8Part0055 moves8Part0058)
/-- Generated certificate helper. -/
noncomputable def moves8Part0060 : MoveTable := (.node moves8Part0052 moves8Part0059)
/-- Generated certificate helper. -/
noncomputable def moves8Part0061 : MoveTable := (.node moves8Part0045 moves8Part0060)
/-- Generated certificate helper. -/
noncomputable def moves8Part0062 : MoveTable := (.node moves8Part0030 moves8Part0061)
/-- Generated certificate helper. -/
noncomputable def moves8Part0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xa98ec1a28b141e0546612ba4db2497,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x53a0d18a3535a893dd855bd019c880,
    0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0065 : MoveTable := (.node moves8Part0063 moves8Part0064)
/-- Generated certificate helper. -/
noncomputable def moves8Part0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0,
    5, 0), (4, 0, 3)), 0x39, 0, 0xac4436c1ca4d2c62b2e7012530a1eb,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0067 : MoveTable := (.leaf (⟨7, 2, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (4, 3, 0)), 0xd2, 0, 0x5d10361cd503e020ce2ab91366c9c5,
    0x106a6927be71600c8a74192dd4ab6cf9d0be22⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0068 : MoveTable := (.node moves8Part0066 moves8Part0067)
/-- Generated certificate helper. -/
noncomputable def moves8Part0069 : MoveTable := (.node moves8Part0065 moves8Part0068)
/-- Generated certificate helper. -/
noncomputable def moves8Part0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0,
    0), (0, -4, 3), (0, 3, 4)), 0x4e, 0, 0x9a570ba154639afac6d231c8510c01,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0xb5e9594e11010675a5486082e698af,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0072 : MoveTable := (.node moves8Part0070 moves8Part0071)
/-- Generated certificate helper. -/
noncomputable def moves8Part0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0075 : MoveTable := (.node moves8Part0073 moves8Part0074)
/-- Generated certificate helper. -/
noncomputable def moves8Part0076 : MoveTable := (.node moves8Part0072 moves8Part0075)
/-- Generated certificate helper. -/
noncomputable def moves8Part0077 : MoveTable := (.node moves8Part0069 moves8Part0076)
/-- Generated certificate helper. -/
noncomputable def moves8Part0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0080 : MoveTable := (.node moves8Part0078 moves8Part0079)
/-- Generated certificate helper. -/
noncomputable def moves8Part0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0083 : MoveTable := (.node moves8Part0081 moves8Part0082)
/-- Generated certificate helper. -/
noncomputable def moves8Part0084 : MoveTable := (.node moves8Part0080 moves8Part0083)
/-- Generated certificate helper. -/
noncomputable def moves8Part0085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0087 : MoveTable := (.node moves8Part0085 moves8Part0086)
/-- Generated certificate helper. -/
noncomputable def moves8Part0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0090 : MoveTable := (.node moves8Part0088 moves8Part0089)
/-- Generated certificate helper. -/
noncomputable def moves8Part0091 : MoveTable := (.node moves8Part0087 moves8Part0090)
/-- Generated certificate helper. -/
noncomputable def moves8Part0092 : MoveTable := (.node moves8Part0084 moves8Part0091)
/-- Generated certificate helper. -/
noncomputable def moves8Part0093 : MoveTable := (.node moves8Part0077 moves8Part0092)
/-- Generated certificate helper. -/
noncomputable def moves8Part0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0096 : MoveTable := (.node moves8Part0094 moves8Part0095)
/-- Generated certificate helper. -/
noncomputable def moves8Part0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0099 : MoveTable := (.node moves8Part0097 moves8Part0098)
/-- Generated certificate helper. -/
noncomputable def moves8Part0100 : MoveTable := (.node moves8Part0096 moves8Part0099)
/-- Generated certificate helper. -/
noncomputable def moves8Part0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0102 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0103 : MoveTable := (.node moves8Part0101 moves8Part0102)
/-- Generated certificate helper. -/
noncomputable def moves8Part0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0106 : MoveTable := (.node moves8Part0104 moves8Part0105)
/-- Generated certificate helper. -/
noncomputable def moves8Part0107 : MoveTable := (.node moves8Part0103 moves8Part0106)
/-- Generated certificate helper. -/
noncomputable def moves8Part0108 : MoveTable := (.node moves8Part0100 moves8Part0107)
/-- Generated certificate helper. -/
noncomputable def moves8Part0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0111 : MoveTable := (.node moves8Part0109 moves8Part0110)
/-- Generated certificate helper. -/
noncomputable def moves8Part0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0114 : MoveTable := (.node moves8Part0112 moves8Part0113)
/-- Generated certificate helper. -/
noncomputable def moves8Part0115 : MoveTable := (.node moves8Part0111 moves8Part0114)
/-- Generated certificate helper. -/
noncomputable def moves8Part0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0117 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0118 : MoveTable := (.node moves8Part0116 moves8Part0117)
/-- Generated certificate helper. -/
noncomputable def moves8Part0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0121 : MoveTable := (.node moves8Part0119 moves8Part0120)
/-- Generated certificate helper. -/
noncomputable def moves8Part0122 : MoveTable := (.node moves8Part0118 moves8Part0121)
/-- Generated certificate helper. -/
noncomputable def moves8Part0123 : MoveTable := (.node moves8Part0115 moves8Part0122)
/-- Generated certificate helper. -/
noncomputable def moves8Part0124 : MoveTable := (.node moves8Part0108 moves8Part0123)
/-- Generated certificate helper. -/
noncomputable def moves8Part0125 : MoveTable := (.node moves8Part0093 moves8Part0124)
/-- Generated certificate helper. -/
noncomputable def moves8Part0126 : MoveTable := (.node moves8Part0062 moves8Part0125)
/-- Generated certificate helper. -/
noncomputable def moves8Part0127 : MoveTable := (.leaf (⟨8, 19, (8,
    0, 0), ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0,
    0x2f1865869bf695689cc1db61c8a04502b70abd⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0128 : MoveTable := (.leaf (⟨9, 0, (15, 0, 0), ((-3, 14, -18), (22,
    -3, -6), (6, 18, 13)), 0x4b, 0xca83, 0, 0x200d76a1919ece5aed56763a38899c4f812d05⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0129 : MoveTable := (.node moves8Part0127 moves8Part0128)
/-- Generated certificate helper. -/
noncomputable def moves8Part0130 : MoveTable := (.leaf (⟨11, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0131 : MoveTable := (.leaf (⟨10, 5, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (14, 18, 3)), 0x93, 0xc615, 0, 0x2d093751461c7c958bbecdd4904354ea00f1f4⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0132 : MoveTable := (.node moves8Part0130 moves8Part0131)
/-- Generated certificate helper. -/
noncomputable def moves8Part0133 : MoveTable := (.node moves8Part0129 moves8Part0132)
/-- Generated certificate helper. -/
noncomputable def moves8Part0134 : MoveTable := (.leaf (⟨10, 5, (15, 0, 0), ((-3, -6, 22), (-18,
    -13, -6), (-14, 18, 3)), 0xc6, 0xca83,
    0, 0x2d03bb088e9b2e9b775b0b90566a18889a3f81⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0135 : MoveTable := (.leaf (⟨11, 7, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (6, 13, -18)), 0x63, 0x1422b, 0, 0x1e36ea159f5222e29c066d262d1bbc5c622827⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0136 : MoveTable := (.node moves8Part0134 moves8Part0135)
/-- Generated certificate helper. -/
noncomputable def moves8Part0137 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((3, 14, -18), (-22, -3,
    -6), (-6, 18, 13)), 0xe1, 0xc615, 0,
    0x20063cd20d7ba1ef2a6dedcc1e33491d42a162⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0138 : MoveTable := (.leaf (⟨8, 19, (15, 0, 0), ((-3, -22, -6), (-18,
    6, -13), (14, 3, -18)), 0x78, 0x15119, 0, 0x2f14edf333330b34f8e134a5868801643ed44e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0139 : MoveTable := (.node moves8Part0137 moves8Part0138)
/-- Generated certificate helper. -/
noncomputable def moves8Part0140 : MoveTable := (.node moves8Part0136 moves8Part0139)
/-- Generated certificate helper. -/
noncomputable def moves8Part0141 : MoveTable := (.node moves8Part0133 moves8Part0140)
/-- Generated certificate helper. -/
noncomputable def moves8Part0142 : MoveTable := (.leaf (⟨7, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0143 : MoveTable := (.leaf (⟨9, 8, (16, 0, 0), ((13,
    -6, 18), (-18, 3, 14), (-6, -22, -3)), 0x27, 0x2909c, 0,
    0x36021cdd80a6e928365bf14ca06cbc6a9d70ad⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0144 : MoveTable := (.node moves8Part0142 moves8Part0143)
/-- Generated certificate helper. -/
noncomputable def moves8Part0145 : MoveTable := (.leaf (⟨9, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0146 : MoveTable := (.leaf (⟨7, 10, (16, 0, 0), ((13, 18, 6), (6, 3,
    -22), (-18, 14, -3)), 0x27, 0x2b10a, 0,
    0x2e19a9e89101d38f71c259aa0ad52adb0e3b26⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0147 : MoveTable := (.node moves8Part0145 moves8Part0146)
/-- Generated certificate helper. -/
noncomputable def moves8Part0148 : MoveTable := (.node moves8Part0144 moves8Part0147)
/-- Generated certificate helper. -/
noncomputable def moves8Part0149 : MoveTable := (.leaf (⟨10, 9, (16, 0, 0), ((13,
    6, 18), (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0,
    0x58835832f4eba5d13055c6cab720bf448f136⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0150 : MoveTable := (.leaf (⟨0, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0151 : MoveTable := (.node moves8Part0149 moves8Part0150)
/-- Generated certificate helper. -/
noncomputable def moves8Part0152 : MoveTable := (.leaf (⟨0, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14, 3), (-6, 3, 22)), 0xb1, 0x14741, 0,
    0x1a0f1e69162775eabccd4283509a62c32337d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0153 : MoveTable := (.leaf (⟨10, 9, (7, 0, 0), ((-13, 6, 18), (6, 22,
    -3), (-18, 3, -14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0154 : MoveTable := (.node moves8Part0152 moves8Part0153)
/-- Generated certificate helper. -/
noncomputable def moves8Part0155 : MoveTable := (.node moves8Part0151 moves8Part0154)
/-- Generated certificate helper. -/
noncomputable def moves8Part0156 : MoveTable := (.node moves8Part0148 moves8Part0155)
/-- Generated certificate helper. -/
noncomputable def moves8Part0157 : MoveTable := (.node moves8Part0141 moves8Part0156)
/-- Generated certificate helper. -/
noncomputable def moves8Part0158 : MoveTable := (.leaf (⟨4, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (-22, -3, 6)),
    0x78, 0x284cc, 0, 0x2d939e4c02fcc88fbd43b45563332ecc424a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0159 : MoveTable := (.leaf (⟨9, 20, (8, 0, 0), ((3,
    22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0160 : MoveTable := (.node moves8Part0158 moves8Part0159)
/-- Generated certificate helper. -/
noncomputable def moves8Part0161 : MoveTable := (.leaf (⟨10, 1, (15, 0, 0), ((-3, -6,
    -22), (14, -18, 3), (-18, -13, 6)), 0x9c, 0x23a42, 0,
    0x27a9117bcb62e5769781ea6b052f008a8c7183⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0162 : MoveTable := (.leaf (⟨4, 3, (15, 0, 0), ((-3, -18, 14), (6, 13,
    18), (-22, 6, 3)), 0xc6, 0x2074a, 0, 0x4ccbad3ebc05d9b98a863a3c2eb6d15240d24⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0163 : MoveTable := (.node moves8Part0161 moves8Part0162)
/-- Generated certificate helper. -/
noncomputable def moves8Part0164 : MoveTable := (.node moves8Part0160 moves8Part0163)
/-- Generated certificate helper. -/
noncomputable def moves8Part0165 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((3, -18, 14), (-6, 13,
    18), (22, 6, 3)), 0x93, 0x2046b, 0,
    0x4c281fd9d9d9d4435c70db92a8d5de0722468⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0166 : MoveTable := (.leaf (⟨10, 1, (8, 0, 0), ((3, -6, -22), (-14,
    -18, 3), (18, -13, 6)), 0x36, 0x2340d, 0, 0x27a745b9dac92354f0bd3aa414407a4361b398⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0167 : MoveTable := (.node moves8Part0165 moves8Part0166)
/-- Generated certificate helper. -/
noncomputable def moves8Part0168 : MoveTable := (.leaf (⟨9, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503, 0,
    0x1d8b3d33830d4a978b45f326806ad9c828e83d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0169 : MoveTable := (.leaf (⟨4, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0, 0x2de5c1823dd2a761ad9c59659669c6aa19528⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0170 : MoveTable := (.node moves8Part0168 moves8Part0169)
/-- Generated certificate helper. -/
noncomputable def moves8Part0171 : MoveTable := (.node moves8Part0167 moves8Part0170)
/-- Generated certificate helper. -/
noncomputable def moves8Part0172 : MoveTable := (.node moves8Part0164 moves8Part0171)
/-- Generated certificate helper. -/
noncomputable def moves8Part0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0175 : MoveTable := (.node moves8Part0173 moves8Part0174)
/-- Generated certificate helper. -/
noncomputable def moves8Part0176 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0178 : MoveTable := (.node moves8Part0176 moves8Part0177)
/-- Generated certificate helper. -/
noncomputable def moves8Part0179 : MoveTable := (.node moves8Part0175 moves8Part0178)
/-- Generated certificate helper. -/
noncomputable def moves8Part0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0182 : MoveTable := (.node moves8Part0180 moves8Part0181)
/-- Generated certificate helper. -/
noncomputable def moves8Part0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0185 : MoveTable := (.node moves8Part0183 moves8Part0184)
/-- Generated certificate helper. -/
noncomputable def moves8Part0186 : MoveTable := (.node moves8Part0182 moves8Part0185)
/-- Generated certificate helper. -/
noncomputable def moves8Part0187 : MoveTable := (.node moves8Part0179 moves8Part0186)
/-- Generated certificate helper. -/
noncomputable def moves8Part0188 : MoveTable := (.node moves8Part0172 moves8Part0187)
/-- Generated certificate helper. -/
noncomputable def moves8Part0189 : MoveTable := (.node moves8Part0157 moves8Part0188)
/-- Generated certificate helper. -/
noncomputable def moves8Part0190 : MoveTable := (.leaf (⟨11, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29),
    (-20, 21, 0)), 0xd2, 0x2c2c2, 0xa9cc15116192f13025569e655a60f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0191 : MoveTable := (.leaf (⟨9, 2, (11, 0, 0),
    ((-21, 0, -20), (0, 29, 0), (20, 0, -21)), 0x93, 0x2c688, 0x7cd3132da51d8903c8351280c75e88,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0192 : MoveTable := (.node moves8Part0190 moves8Part0191)
/-- Generated certificate helper. -/
noncomputable def moves8Part0193 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0194 : MoveTable := (.leaf (⟨11, 1, (18, 0, 0), ((21, -20, 0), (0,
    0, 29), (20, 21, 0)), 0x87, 0x2c419, 0xb2282639418dc83ac8067c12b2cced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0195 : MoveTable := (.node moves8Part0193 moves8Part0194)
/-- Generated certificate helper. -/
noncomputable def moves8Part0196 : MoveTable := (.node moves8Part0192 moves8Part0195)
/-- Generated certificate helper. -/
noncomputable def moves8Part0197 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0xb80b36069250e08309cd7c6c4aa567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0198 : MoveTable := (.leaf (⟨10, 4, (19, 0, 0), ((-3, -24, 16), (-24,
    11,
    12), (-16, -12, -21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0199 : MoveTable := (.node moves8Part0197 moves8Part0198)
/-- Generated certificate helper. -/
noncomputable def moves8Part0200 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63,
    0x7ca276a4605d110754ccb949610553, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0201 : MoveTable := (.leaf (⟨7, 11, (10, 0, 0), ((3, 16, -24), (-24,
    -12,
    -11), (-16, 21, 12)), 0x2d, 0x19942, 0x706f3b1050a2d40795868d52d1c907, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0202 : MoveTable := (.node moves8Part0200 moves8Part0201)
/-- Generated certificate helper. -/
noncomputable def moves8Part0203 : MoveTable := (.node moves8Part0199 moves8Part0202)
/-- Generated certificate helper. -/
noncomputable def moves8Part0204 : MoveTable := (.node moves8Part0196 moves8Part0203)
/-- Generated certificate helper. -/
noncomputable def moves8Part0205 : MoveTable := (.leaf (⟨7, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0206 : MoveTable := (.leaf (⟨0, 6, (10, 0, 0), ((3, -16, -24),
    (16, 21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x3914e05aacbae687864da24c588c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0207 : MoveTable := (.node moves8Part0205 moves8Part0206)
/-- Generated certificate helper. -/
noncomputable def moves8Part0208 : MoveTable := (.leaf (⟨10, 4, (10, 0, 0), ((3, -24, 16), (24,
    11, 12), (16, -12, -21)), 0xc6, 0x10b0b,
    0xab8125d88a089ec3a1331d2e62b630, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0209 : MoveTable := (.leaf (⟨9, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0210 : MoveTable := (.node moves8Part0208 moves8Part0209)
/-- Generated certificate helper. -/
noncomputable def moves8Part0211 : MoveTable := (.node moves8Part0207 moves8Part0210)
/-- Generated certificate helper. -/
noncomputable def moves8Part0212 : MoveTable := (.leaf (⟨9, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)), 0x72, 0xd423,
    0x752622a420ac1e3322366c8eab916c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0213 : MoveTable := (.leaf (⟨7, 12, (21, 0, 0), ((-11, 24, -12), (24,
    3,
    -16), (12, 16, 21)), 0x72, 0x21558, 0x724d5b3d0301eed548818468c14d65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0214 : MoveTable := (.node moves8Part0212 moves8Part0213)
/-- Generated certificate helper. -/
noncomputable def moves8Part0215 : MoveTable := (.leaf (⟨3,
    13, (21, 0, 0), ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0216 : MoveTable := (.leaf (⟨9, 13, (21, 0, 0), ((-11, 12, -24), (24,
    16,
    -3), (-12, 21, 16)), 0xe4, 0x1560c, 0x150cd3cd4564897b062b8010e7d469, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0217 : MoveTable := (.node moves8Part0215 moves8Part0216)
/-- Generated certificate helper. -/
noncomputable def moves8Part0218 : MoveTable := (.node moves8Part0214 moves8Part0217)
/-- Generated certificate helper. -/
noncomputable def moves8Part0219 : MoveTable := (.node moves8Part0211 moves8Part0218)
/-- Generated certificate helper. -/
noncomputable def moves8Part0220 : MoveTable := (.node moves8Part0204 moves8Part0219)
/-- Generated certificate helper. -/
noncomputable def moves8Part0221 : MoveTable := (.leaf (⟨9, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b,
    0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0222 : MoveTable := (.leaf (⟨3, 13, (8, 0, 0), ((11, 12, 24),
    (-24, 16, 3), (12, 21, -16)), 0x4e, 0x2a80b, 0x41c8abd230d971932e4a09a699caa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0223 : MoveTable := (.node moves8Part0221 moves8Part0222)
/-- Generated certificate helper. -/
noncomputable def moves8Part0224 : MoveTable := (.leaf (⟨7, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d, 0x210ea,
    0x1a1f6a992e6dce00924a2ae6265230, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0225 : MoveTable := (.leaf (⟨9, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3,
    16), (12, -16, 21)), 0x8d, 0xd702, 0x52514e8e1be15b450662c9751e4d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0226 : MoveTable := (.node moves8Part0224 moves8Part0225)
/-- Generated certificate helper. -/
noncomputable def moves8Part0227 : MoveTable := (.node moves8Part0223 moves8Part0226)
/-- Generated certificate helper. -/
noncomputable def moves8Part0228 : MoveTable := (.leaf (⟨5, 24, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (-16, -3, -24)), 0xd2, 0x2b460,
    0x45cd521ca91ac20a3e626c99674550, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0229 : MoveTable := (.leaf (⟨10, 26, (11, 0, 0), ((-21, 16, -12),
    (-16, -3,
    24), (12, 24, 11)), 0x4b, 0xc15a, 0x6892440d403402ba4acfbba3599d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0230 : MoveTable := (.node moves8Part0228 moves8Part0229)
/-- Generated certificate helper. -/
noncomputable def moves8Part0231 : MoveTable := (.leaf (⟨8,
    27, (18, 0, 0), ((21, -12, -16), (16, 24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x956965b1ee33617224401c5130a8e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0232 : MoveTable := (.leaf (⟨4, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (-12, 11, 24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0233 : MoveTable := (.node moves8Part0231 moves8Part0232)
/-- Generated certificate helper. -/
noncomputable def moves8Part0234 : MoveTable := (.node moves8Part0230 moves8Part0233)
/-- Generated certificate helper. -/
noncomputable def moves8Part0235 : MoveTable := (.node moves8Part0227 moves8Part0234)
/-- Generated certificate helper. -/
noncomputable def moves8Part0236 : MoveTable := (.leaf (⟨4, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9,
    0x298d0, 0xb128b4984050ce570617956337a1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0237 : MoveTable := (.leaf (⟨8, 27, (11, 0, 0), ((-21, -12, -16),
    (-16, 24, 3), (-12, -11, 24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0238 : MoveTable := (.node moves8Part0236 moves8Part0237)
/-- Generated certificate helper. -/
noncomputable def moves8Part0239 : MoveTable := (.leaf (⟨10, 26, (18, 0, 0), ((21, 16, -12), (16,
    -3, 24), (-12, 24, 11)), 0xe1, 0xc4e8,
    0x28682244d586067da542b0f3ac5d7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0240 : MoveTable := (.leaf (⟨5, 24, (11, 0, 0), ((-21, -16, -12),
    (-12, 24,
    -11), (16, -3, -24)), 0x87, 0x2b10a, 0x494e4a9ae80056314df482a2eb324d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0241 : MoveTable := (.node moves8Part0239 moves8Part0240)
/-- Generated certificate helper. -/
noncomputable def moves8Part0242 : MoveTable := (.node moves8Part0238 moves8Part0241)
/-- Generated certificate helper. -/
noncomputable def moves8Part0243 : MoveTable := (.leaf (⟨0, 28, (0, 11, 0), ((-29, 0, 0), (0, -21,
    -20), (0, -20, 21)), 0xd8, 0x2508b,
    0x231a7039e38cab611825a291782d33, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0244 : MoveTable := (.leaf (⟨1, 28, (0, 16, 0), ((-29, 0, 0), (0, 20,
    21),
    (0, -21, 20)), 0x1b, 0x2c2c2, 0x4428954eeb104c58d6566808f60cee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0245 : MoveTable := (.node moves8Part0243 moves8Part0244)
/-- Generated certificate helper. -/
noncomputable def moves8Part0246 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0248 : MoveTable := (.node moves8Part0246 moves8Part0247)
/-- Generated certificate helper. -/
noncomputable def moves8Part0249 : MoveTable := (.node moves8Part0245 moves8Part0248)
/-- Generated certificate helper. -/
noncomputable def moves8Part0250 : MoveTable := (.node moves8Part0242 moves8Part0249)
/-- Generated certificate helper. -/
noncomputable def moves8Part0251 : MoveTable := (.node moves8Part0235 moves8Part0250)
/-- Generated certificate helper. -/
noncomputable def moves8Part0252 : MoveTable := (.node moves8Part0220 moves8Part0251)
/-- Generated certificate helper. -/
noncomputable def moves8Part0253 : MoveTable := (.node moves8Part0189 moves8Part0252)
/-- Generated certificate helper. -/
noncomputable def moves8Part0254 : MoveTable := (.node moves8Part0126 moves8Part0253)
/-- Generated certificate helper. -/
noncomputable def moves8Part0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x22aefad0b24ac730b22d320ee85802, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0256 : MoveTable := (.leaf (⟨1, 1,
    (2, 0, 0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x8cc27b2eed022099098ea0c8532aaf,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0257 : MoveTable := (.node moves8Part0255 moves8Part0256)
/-- Generated certificate helper. -/
noncomputable def moves8Part0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x7411101a9655d676bcb56492110c93,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x916957dd4498d696c581102d071d06,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0260 : MoveTable := (.node moves8Part0258 moves8Part0259)
/-- Generated certificate helper. -/
noncomputable def moves8Part0261 : MoveTable := (.node moves8Part0257 moves8Part0260)
/-- Generated certificate helper. -/
noncomputable def moves8Part0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0264 : MoveTable := (.node moves8Part0262 moves8Part0263)
/-- Generated certificate helper. -/
noncomputable def moves8Part0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0267 : MoveTable := (.node moves8Part0265 moves8Part0266)
/-- Generated certificate helper. -/
noncomputable def moves8Part0268 : MoveTable := (.node moves8Part0264 moves8Part0267)
/-- Generated certificate helper. -/
noncomputable def moves8Part0269 : MoveTable := (.node moves8Part0261 moves8Part0268)
/-- Generated certificate helper. -/
noncomputable def moves8Part0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0272 : MoveTable := (.node moves8Part0270 moves8Part0271)
/-- Generated certificate helper. -/
noncomputable def moves8Part0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0275 : MoveTable := (.node moves8Part0273 moves8Part0274)
/-- Generated certificate helper. -/
noncomputable def moves8Part0276 : MoveTable := (.node moves8Part0272 moves8Part0275)
/-- Generated certificate helper. -/
noncomputable def moves8Part0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0279 : MoveTable := (.node moves8Part0277 moves8Part0278)
/-- Generated certificate helper. -/
noncomputable def moves8Part0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0282 : MoveTable := (.node moves8Part0280 moves8Part0281)
/-- Generated certificate helper. -/
noncomputable def moves8Part0283 : MoveTable := (.node moves8Part0279 moves8Part0282)
/-- Generated certificate helper. -/
noncomputable def moves8Part0284 : MoveTable := (.node moves8Part0276 moves8Part0283)
/-- Generated certificate helper. -/
noncomputable def moves8Part0285 : MoveTable := (.node moves8Part0269 moves8Part0284)
/-- Generated certificate helper. -/
noncomputable def moves8Part0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0288 : MoveTable := (.node moves8Part0286 moves8Part0287)
/-- Generated certificate helper. -/
noncomputable def moves8Part0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0290 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0291 : MoveTable := (.node moves8Part0289 moves8Part0290)
/-- Generated certificate helper. -/
noncomputable def moves8Part0292 : MoveTable := (.node moves8Part0288 moves8Part0291)
/-- Generated certificate helper. -/
noncomputable def moves8Part0293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0295 : MoveTable := (.node moves8Part0293 moves8Part0294)
/-- Generated certificate helper. -/
noncomputable def moves8Part0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0298 : MoveTable := (.node moves8Part0296 moves8Part0297)
/-- Generated certificate helper. -/
noncomputable def moves8Part0299 : MoveTable := (.node moves8Part0295 moves8Part0298)
/-- Generated certificate helper. -/
noncomputable def moves8Part0300 : MoveTable := (.node moves8Part0292 moves8Part0299)
/-- Generated certificate helper. -/
noncomputable def moves8Part0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0303 : MoveTable := (.node moves8Part0301 moves8Part0302)
/-- Generated certificate helper. -/
noncomputable def moves8Part0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0305 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0306 : MoveTable := (.node moves8Part0304 moves8Part0305)
/-- Generated certificate helper. -/
noncomputable def moves8Part0307 : MoveTable := (.node moves8Part0303 moves8Part0306)
/-- Generated certificate helper. -/
noncomputable def moves8Part0308 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0310 : MoveTable := (.node moves8Part0308 moves8Part0309)
/-- Generated certificate helper. -/
noncomputable def moves8Part0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0313 : MoveTable := (.node moves8Part0311 moves8Part0312)
/-- Generated certificate helper. -/
noncomputable def moves8Part0314 : MoveTable := (.node moves8Part0310 moves8Part0313)
/-- Generated certificate helper. -/
noncomputable def moves8Part0315 : MoveTable := (.node moves8Part0307 moves8Part0314)
/-- Generated certificate helper. -/
noncomputable def moves8Part0316 : MoveTable := (.node moves8Part0300 moves8Part0315)
/-- Generated certificate helper. -/
noncomputable def moves8Part0317 : MoveTable := (.node moves8Part0285 moves8Part0316)
/-- Generated certificate helper. -/
noncomputable def moves8Part0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x4326f386b614a0b251a653925bc403,
    0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0320 : MoveTable := (.node moves8Part0318 moves8Part0319)
/-- Generated certificate helper. -/
noncomputable def moves8Part0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4),
    (-4, 0, -3), (0, 5, 0)), 0x63, 0, 0xb54277cd885c24233684182372a5ca,
    0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0322 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0x4dd4070cb1236861424b99d15659e1,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0323 : MoveTable := (.node moves8Part0321 moves8Part0322)
/-- Generated certificate helper. -/
noncomputable def moves8Part0324 : MoveTable := (.node moves8Part0320 moves8Part0323)
/-- Generated certificate helper. -/
noncomputable def moves8Part0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0,
    0), (0, -3, -4), (0, 4, -3)), 0x72, 0, 0x339e22b1a14254b390609d63785a54,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0xb5e9594e11010675a5486082e698af,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0327 : MoveTable := (.node moves8Part0325 moves8Part0326)
/-- Generated certificate helper. -/
noncomputable def moves8Part0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0330 : MoveTable := (.node moves8Part0328 moves8Part0329)
/-- Generated certificate helper. -/
noncomputable def moves8Part0331 : MoveTable := (.node moves8Part0327 moves8Part0330)
/-- Generated certificate helper. -/
noncomputable def moves8Part0332 : MoveTable := (.node moves8Part0324 moves8Part0331)
/-- Generated certificate helper. -/
noncomputable def moves8Part0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0335 : MoveTable := (.node moves8Part0333 moves8Part0334)
/-- Generated certificate helper. -/
noncomputable def moves8Part0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0338 : MoveTable := (.node moves8Part0336 moves8Part0337)
/-- Generated certificate helper. -/
noncomputable def moves8Part0339 : MoveTable := (.node moves8Part0335 moves8Part0338)
/-- Generated certificate helper. -/
noncomputable def moves8Part0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0342 : MoveTable := (.node moves8Part0340 moves8Part0341)
/-- Generated certificate helper. -/
noncomputable def moves8Part0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0345 : MoveTable := (.node moves8Part0343 moves8Part0344)
/-- Generated certificate helper. -/
noncomputable def moves8Part0346 : MoveTable := (.node moves8Part0342 moves8Part0345)
/-- Generated certificate helper. -/
noncomputable def moves8Part0347 : MoveTable := (.node moves8Part0339 moves8Part0346)
/-- Generated certificate helper. -/
noncomputable def moves8Part0348 : MoveTable := (.node moves8Part0332 moves8Part0347)
/-- Generated certificate helper. -/
noncomputable def moves8Part0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0351 : MoveTable := (.node moves8Part0349 moves8Part0350)
/-- Generated certificate helper. -/
noncomputable def moves8Part0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0354 : MoveTable := (.node moves8Part0352 moves8Part0353)
/-- Generated certificate helper. -/
noncomputable def moves8Part0355 : MoveTable := (.node moves8Part0351 moves8Part0354)
/-- Generated certificate helper. -/
noncomputable def moves8Part0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0358 : MoveTable := (.node moves8Part0356 moves8Part0357)
/-- Generated certificate helper. -/
noncomputable def moves8Part0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0361 : MoveTable := (.node moves8Part0359 moves8Part0360)
/-- Generated certificate helper. -/
noncomputable def moves8Part0362 : MoveTable := (.node moves8Part0358 moves8Part0361)
/-- Generated certificate helper. -/
noncomputable def moves8Part0363 : MoveTable := (.node moves8Part0355 moves8Part0362)
/-- Generated certificate helper. -/
noncomputable def moves8Part0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0366 : MoveTable := (.node moves8Part0364 moves8Part0365)
/-- Generated certificate helper. -/
noncomputable def moves8Part0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0369 : MoveTable := (.node moves8Part0367 moves8Part0368)
/-- Generated certificate helper. -/
noncomputable def moves8Part0370 : MoveTable := (.node moves8Part0366 moves8Part0369)
/-- Generated certificate helper. -/
noncomputable def moves8Part0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0373 : MoveTable := (.node moves8Part0371 moves8Part0372)
/-- Generated certificate helper. -/
noncomputable def moves8Part0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0376 : MoveTable := (.node moves8Part0374 moves8Part0375)
/-- Generated certificate helper. -/
noncomputable def moves8Part0377 : MoveTable := (.node moves8Part0373 moves8Part0376)
/-- Generated certificate helper. -/
noncomputable def moves8Part0378 : MoveTable := (.node moves8Part0370 moves8Part0377)
/-- Generated certificate helper. -/
noncomputable def moves8Part0379 : MoveTable := (.node moves8Part0363 moves8Part0378)
/-- Generated certificate helper. -/
noncomputable def moves8Part0380 : MoveTable := (.node moves8Part0348 moves8Part0379)
/-- Generated certificate helper. -/
noncomputable def moves8Part0381 : MoveTable := (.node moves8Part0317 moves8Part0380)
/-- Generated certificate helper. -/
noncomputable def moves8Part0382 : MoveTable := (.leaf (⟨5, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0383 : MoveTable := (.leaf (⟨11, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0, 0x261cf6c38a990e6a8e4d6e2c49057b49b01d66⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0384 : MoveTable := (.node moves8Part0382 moves8Part0383)
/-- Generated certificate helper. -/
noncomputable def moves8Part0385 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (-6, 13, -18)), 0x9c, 0xd702, 0,
    0x1c30a392a476c9df00ed7243be16d254d30965⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0386 : MoveTable := (.leaf (⟨4, 20, (15, 0, 0), ((-3, 6, -22), (18,
    -13, -6), (-14, -18, -3)), 0x39, 0xd0d4, 0, 0x30e64e8f35a09bae45cd51c3a840237630f63a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0387 : MoveTable := (.node moves8Part0385 moves8Part0386)
/-- Generated certificate helper. -/
noncomputable def moves8Part0388 : MoveTable := (.node moves8Part0384 moves8Part0387)
/-- Generated certificate helper. -/
noncomputable def moves8Part0389 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0), ((3, 6, -22), (-18,
    -13, -6), (14, -18, -3)), 0x6c,
    0xd898, 0, 0x30e4c2c67d26ce22b92c9771eda400947d47a1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0390 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -18,
    -14), (-22, 6, -3), (6, 13, -18)), 0x36, 0xd423, 0,
    0x1c366e3497101266bd062f36a93ab41e72ac46⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0391 : MoveTable := (.node moves8Part0389 moves8Part0390)
/-- Generated certificate helper. -/
noncomputable def moves8Part0392 : MoveTable := (.leaf (⟨11, 4, (15, 0, 0), ((-3, -14,
    18), (-6, 18, 13), (22, 3, 6)), 0x78, 0x1c445, 0, 0x261831511dbb915ea97535cd91af2a25832ce0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0393 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14, -3, 18)), 0xd2, 0x14741, 0,
    0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0394 : MoveTable := (.node moves8Part0392 moves8Part0393)
/-- Generated certificate helper. -/
noncomputable def moves8Part0395 : MoveTable := (.node moves8Part0391 moves8Part0394)
/-- Generated certificate helper. -/
noncomputable def moves8Part0396 : MoveTable := (.node moves8Part0388 moves8Part0395)
/-- Generated certificate helper. -/
noncomputable def moves8Part0397 : MoveTable := (.leaf (⟨6, 13, (16, 0,
    0), ((13, -18, -6), (18, 14, -3), (-6, 3, -22)), 0x1b, 0x210ea, 0,
    0x2a3e09305350ec449a6582593cc7bec195d27d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0398 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, -6, 18), (6, 22,
    3), (-18, 3, 14)), 0xb1, 0x2b214, 0, 0x2e14115d981f28a47a3b378aac50a36c5cf0ce⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0399 : MoveTable := (.node moves8Part0397 moves8Part0398)
/-- Generated certificate helper. -/
noncomputable def moves8Part0400 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, -6, 18), (-6,
    22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0,
    0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0401 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558, 0, 0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0402 : MoveTable := (.node moves8Part0400 moves8Part0401)
/-- Generated certificate helper. -/
noncomputable def moves8Part0403 : MoveTable := (.node moves8Part0399 moves8Part0402)
/-- Generated certificate helper. -/
noncomputable def moves8Part0404 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -6, -18), (-18,
    -3, 14), (6, -22, 3)), 0xd8, 0xca83,
    0, 0x756c1c247149b68b10e184d9f2f04ae69f574⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0405 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, 18, -6), (6,
    3, 22), (-18, 14, 3)), 0x8d, 0x1d062, 0, 0x3754d0f24ba019e3b4e34c152b65960de65c6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0406 : MoveTable := (.node moves8Part0404 moves8Part0405)
/-- Generated certificate helper. -/
noncomputable def moves8Part0407 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (18, 14, 3)), 0x72, 0x1d508, 0,
    0x37076447a26a66b09dc4e36c0abb568233b3c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0408 : MoveTable := (.leaf (⟨6, 13, (16, 0, 0), ((13, -6, -18), (18,
    -3, 14), (-6, -22, 3)), 0x27, 0xc615, 0, 0x754ab8813a0d233018975635e407e4fba2fb3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0409 : MoveTable := (.node moves8Part0407 moves8Part0408)
/-- Generated certificate helper. -/
noncomputable def moves8Part0410 : MoveTable := (.node moves8Part0406 moves8Part0409)
/-- Generated certificate helper. -/
noncomputable def moves8Part0411 : MoveTable := (.node moves8Part0403 moves8Part0410)
/-- Generated certificate helper. -/
noncomputable def moves8Part0412 : MoveTable := (.node moves8Part0396 moves8Part0411)
/-- Generated certificate helper. -/
noncomputable def moves8Part0413 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -14, -18), (-22,
    -3, 6), (6, -18, 13)),
    0x1e, 0x2909c, 0, 0x6e8c988d869ca8097ccfb84d9af51f50594c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0414 : MoveTable := (.leaf (⟨4, 20, (15, 0, 0), ((-3,
    -22, 6), (18, -6, -13), (-14, -3, -18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0415 : MoveTable := (.node moves8Part0413 moves8Part0414)
/-- Generated certificate helper. -/
noncomputable def moves8Part0416 : MoveTable := (.leaf (⟨5, 23, (8, 0, 0), ((3, 6, 22),
    (-14, 18, -3), (-18, -13, 6)), 0xc9, 0x2b881, 0, 0x25b9955ac320f5f2b689a87b890e00489cf5a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0417 : MoveTable := (.leaf (⟨11, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13, 18)), 0x36, 0x2a318, 0,
    0x11a4f6ee3447b2fbab8d982caa67e51050489⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0418 : MoveTable := (.node moves8Part0416 moves8Part0417)
/-- Generated certificate helper. -/
noncomputable def moves8Part0419 : MoveTable := (.node moves8Part0415 moves8Part0418)
/-- Generated certificate helper. -/
noncomputable def moves8Part0420 : MoveTable := (.leaf (⟨11, 22, (15, 0, 0), ((-3,
    18, -14), (22, 6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1, 0,
    0x11389bc76e74c3077d75768232f356454902a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0421 : MoveTable := (.leaf (⟨5, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18, -13, 6)), 0x63, 0x2b214, 0, 0x25b7c198d28b33d0d1b578b49020720571b7b9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0422 : MoveTable := (.node moves8Part0420 moves8Part0421)
/-- Generated certificate helper. -/
noncomputable def moves8Part0423 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0), ((3, -22, 6), (-18, -6,
    -13), (14, -3, -18)), 0x78, 0x29503, 0,
    0x1d8b3d33830d4a978b45f326806ad9c828e83d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0424 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -14, -18), (22,
    -3, 6), (-6, -18, 13)), 0xb4, 0x298d0, 0, 0x6ee503b43251c7679b9015868ea7b6c9118ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0425 : MoveTable := (.node moves8Part0423 moves8Part0424)
/-- Generated certificate helper. -/
noncomputable def moves8Part0426 : MoveTable := (.node moves8Part0422 moves8Part0425)
/-- Generated certificate helper. -/
noncomputable def moves8Part0427 : MoveTable := (.node moves8Part0419 moves8Part0426)
/-- Generated certificate helper. -/
noncomputable def moves8Part0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0430 : MoveTable := (.node moves8Part0428 moves8Part0429)
/-- Generated certificate helper. -/
noncomputable def moves8Part0431 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0433 : MoveTable := (.node moves8Part0431 moves8Part0432)
/-- Generated certificate helper. -/
noncomputable def moves8Part0434 : MoveTable := (.node moves8Part0430 moves8Part0433)
/-- Generated certificate helper. -/
noncomputable def moves8Part0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0437 : MoveTable := (.node moves8Part0435 moves8Part0436)
/-- Generated certificate helper. -/
noncomputable def moves8Part0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0440 : MoveTable := (.node moves8Part0438 moves8Part0439)
/-- Generated certificate helper. -/
noncomputable def moves8Part0441 : MoveTable := (.node moves8Part0437 moves8Part0440)
/-- Generated certificate helper. -/
noncomputable def moves8Part0442 : MoveTable := (.node moves8Part0434 moves8Part0441)
/-- Generated certificate helper. -/
noncomputable def moves8Part0443 : MoveTable := (.node moves8Part0427 moves8Part0442)
/-- Generated certificate helper. -/
noncomputable def moves8Part0444 : MoveTable := (.node moves8Part0412 moves8Part0443)
/-- Generated certificate helper. -/
noncomputable def moves8Part0445 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0446 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0),
    ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x75d75129e63c813244b60a06d65209,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0447 : MoveTable := (.node moves8Part0445 moves8Part0446)
/-- Generated certificate helper. -/
noncomputable def moves8Part0448 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x33d42aaeee98247b16244c28c68d01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0449 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21, 20, 0), (20,
    21, 0), (0, 0, 29)), 0xb4, 0x2508b, 0x1b030425b42163638253589cfb9aaa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0450 : MoveTable := (.node moves8Part0448 moves8Part0449)
/-- Generated certificate helper. -/
noncomputable def moves8Part0451 : MoveTable := (.node moves8Part0447 moves8Part0450)
/-- Generated certificate helper. -/
noncomputable def moves8Part0452 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (-16, -12, 21)), 0x93, 0x19115,
    0x9903070af65828a299ec6caa78a123, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0453 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, 24, -16), (-16,
    -12,
    -21), (24, -11, -12)), 0xc9, 0x14e5, 0x59ea9b11f1734c282143a49812cee0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0454 : MoveTable := (.node moves8Part0452 moves8Part0453)
/-- Generated certificate helper. -/
noncomputable def moves8Part0455 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 16, 24), (-24,
    -12, 11), (-16, 21, -12)), 0x87, 0xb82a,
    0x41c724b635619e55028b142c4bcdc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0456 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, -16, 24), (16,
    -21,
    -12), (-24, -12, -11)), 0x4b, 0x8953, 0x616979003382903719a2ad96f3c524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0457 : MoveTable := (.node moves8Part0455 moves8Part0456)
/-- Generated certificate helper. -/
noncomputable def moves8Part0458 : MoveTable := (.node moves8Part0454 moves8Part0457)
/-- Generated certificate helper. -/
noncomputable def moves8Part0459 : MoveTable := (.node moves8Part0451 moves8Part0458)
/-- Generated certificate helper. -/
noncomputable def moves8Part0460 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, -16, 24), (-16,
    -21, -12), (24, -12, -11)), 0xe1,
    0x86ac, 0x98412bd0ac1a150134ce226277aed5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0461 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11), (16, 21, -12)), 0xd2, 0xb544, 0xac5a990ce82bccc5d00a0ba7725a02, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0462 : MoveTable := (.node moves8Part0460 moves8Part0461)
/-- Generated certificate helper. -/
noncomputable def moves8Part0463 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (-24, -11, -12)), 0x63, 0x1b1a,
    0x8bc964d4eb119ae1a91005e650b254, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0464 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 24, 16), (24,
    11,
    -12), (16, -12, 21)), 0xc6, 0x19aa0, 0xb5c4e804935500b63cc51a5113d64d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0465 : MoveTable := (.node moves8Part0463 moves8Part0464)
/-- Generated certificate helper. -/
noncomputable def moves8Part0466 : MoveTable := (.node moves8Part0462 moves8Part0465)
/-- Generated certificate helper. -/
noncomputable def moves8Part0467 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (12, 16, -21)), 0x27, 0x1422b,
    0x408b49bef619935838e05922c0c9aa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0468 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, -24, 12), (24, 3,
    -16), (-12, -16, -21)), 0xd8, 0x29503, 0x5b2e43a9b28d8c878eb0080a9989d4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0469 : MoveTable := (.node moves8Part0467 moves8Part0468)
/-- Generated certificate helper. -/
noncomputable def moves8Part0470 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x931446ac31038f0a99237d2c2ba265, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0471 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, 12, -24), (-24,
    -16,
    3), (12, -21, -16)), 0x1b, 0xd0d4, 0x2cc2e051227d47089ac8b9d6d6488a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0472 : MoveTable := (.node moves8Part0470 moves8Part0471)
/-- Generated certificate helper. -/
noncomputable def moves8Part0473 : MoveTable := (.node moves8Part0469 moves8Part0472)
/-- Generated certificate helper. -/
noncomputable def moves8Part0474 : MoveTable := (.node moves8Part0466 moves8Part0473)
/-- Generated certificate helper. -/
noncomputable def moves8Part0475 : MoveTable := (.node moves8Part0459 moves8Part0474)
/-- Generated certificate helper. -/
noncomputable def moves8Part0476 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, 12, -24), (24,
    -16, 3), (-12, -21, -16)), 0xe4,
    0xd898, 0x126807066580eaf458d15124c6acf7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0477 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -12, -24),
    (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x8856d2299281dc01a4d52cd1715a8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0478 : MoveTable := (.node moves8Part0476 moves8Part0477)
/-- Generated certificate helper. -/
noncomputable def moves8Part0479 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (12, -16, -21)), 0x27, 0x29622,
    0x9354725d8b41ad18546fa385349401, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0480 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3,
    16), (-12, 16, -21)), 0xd8, 0x14741, 0xb5df3a1448aa4c301dd0536416448b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0481 : MoveTable := (.node moves8Part0479 moves8Part0480)
/-- Generated certificate helper. -/
noncomputable def moves8Part0482 : MoveTable := (.node moves8Part0478 moves8Part0481)
/-- Generated certificate helper. -/
noncomputable def moves8Part0483 : MoveTable := (.leaf (⟨10, 25, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (-16, -3, -24)), 0x87, 0x232a8,
    0x706039466fab6f6124b45914041d86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0484 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, -16, 12), (-16,
    -3,
    24), (-12, -24, -11)), 0xe1, 0xd702, 0x44d956c9f1b860e28cea32c0415934, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0485 : MoveTable := (.node moves8Part0483 moves8Part0484)
/-- Generated certificate helper. -/
noncomputable def moves8Part0486 : MoveTable := (.leaf (⟨10, 25, (11, 0, 0), ((-21, 12, 16), (-12,
    11, -24), (-16, -24, -3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0487 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, 12, -16), (16,
    24,
    -3), (12, -11, -24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0488 : MoveTable := (.node moves8Part0486 moves8Part0487)
/-- Generated certificate helper. -/
noncomputable def moves8Part0489 : MoveTable := (.node moves8Part0485 moves8Part0488)
/-- Generated certificate helper. -/
noncomputable def moves8Part0490 : MoveTable := (.node moves8Part0482 moves8Part0489)
/-- Generated certificate helper. -/
noncomputable def moves8Part0491 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, 12, -16), (-16,
    24, -3), (-12, -11, -24)), 0xc9,
    0x298d0, 0xb128b4984050ce570617956337a1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0492 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 12, 16),
    (12, 11, -24), (16, -24, -3)), 0xc6, 0x1ca0a, 0x5216c2180711534addb6849d30bc71, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0493 : MoveTable := (.node moves8Part0491 moves8Part0492)
/-- Generated certificate helper. -/
noncomputable def moves8Part0494 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (12, -24, -11)), 0x4b, 0xd423,
    0x8be4dab2687403751c65a26c220166, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0495 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24,
    11), (16, -3, -24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0496 : MoveTable := (.node moves8Part0494 moves8Part0495)
/-- Generated certificate helper. -/
noncomputable def moves8Part0497 : MoveTable := (.node moves8Part0493 moves8Part0496)
/-- Generated certificate helper. -/
noncomputable def moves8Part0498 : MoveTable := (.leaf (⟨0, 29, (0, 16, 0), ((-29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0x1b, 0x2c419,
    0x8a15592576200e384e970b58513dc6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0499 : MoveTable := (.leaf (⟨0, 29, (0, 11, 0), ((-29, 0, 0), (0, -21,
    20),
    (0, 20, 21)), 0x27, 0x2508b, 0x794cd7044cbce90180e44d6c85c64a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0500 : MoveTable := (.node moves8Part0498 moves8Part0499)
/-- Generated certificate helper. -/
noncomputable def moves8Part0501 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0503 : MoveTable := (.node moves8Part0501 moves8Part0502)
/-- Generated certificate helper. -/
noncomputable def moves8Part0504 : MoveTable := (.node moves8Part0500 moves8Part0503)
/-- Generated certificate helper. -/
noncomputable def moves8Part0505 : MoveTable := (.node moves8Part0497 moves8Part0504)
/-- Generated certificate helper. -/
noncomputable def moves8Part0506 : MoveTable := (.node moves8Part0490 moves8Part0505)
/-- Generated certificate helper. -/
noncomputable def moves8Part0507 : MoveTable := (.node moves8Part0475 moves8Part0506)
/-- Generated certificate helper. -/
noncomputable def moves8Part0508 : MoveTable := (.node moves8Part0444 moves8Part0507)
/-- Generated certificate helper. -/
noncomputable def moves8Part0509 : MoveTable := (.node moves8Part0381 moves8Part0508)
/-- Generated certificate helper. -/
noncomputable def moves8Part0510 : MoveTable := (.node moves8Part0254 moves8Part0509)
/-- Generated certificate helper. -/
noncomputable def moves8Part0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x8b4ab386e073ec6a208a9b2a910e50, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0512 : MoveTable := (.leaf (⟨10, 3,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c,
    0xa163b8c88b42c1cd2b2cab4bbc8a, 0x2fa7c38d4c97db06a08d278128c7c8f6471588⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0513 : MoveTable := (.node moves8Part0511 moves8Part0512)
/-- Generated certificate helper. -/
noncomputable def moves8Part0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2,
    0x64d3518a12451447b8d66c56509c17, 0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0515 : MoveTable := (.leaf (⟨10, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0516 : MoveTable := (.node moves8Part0514 moves8Part0515)
/-- Generated certificate helper. -/
noncomputable def moves8Part0517 : MoveTable := (.node moves8Part0513 moves8Part0516)
/-- Generated certificate helper. -/
noncomputable def moves8Part0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0519 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0520 : MoveTable := (.node moves8Part0518 moves8Part0519)
/-- Generated certificate helper. -/
noncomputable def moves8Part0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0523 : MoveTable := (.node moves8Part0521 moves8Part0522)
/-- Generated certificate helper. -/
noncomputable def moves8Part0524 : MoveTable := (.node moves8Part0520 moves8Part0523)
/-- Generated certificate helper. -/
noncomputable def moves8Part0525 : MoveTable := (.node moves8Part0517 moves8Part0524)
/-- Generated certificate helper. -/
noncomputable def moves8Part0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0528 : MoveTable := (.node moves8Part0526 moves8Part0527)
/-- Generated certificate helper. -/
noncomputable def moves8Part0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0531 : MoveTable := (.node moves8Part0529 moves8Part0530)
/-- Generated certificate helper. -/
noncomputable def moves8Part0532 : MoveTable := (.node moves8Part0528 moves8Part0531)
/-- Generated certificate helper. -/
noncomputable def moves8Part0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0534 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0535 : MoveTable := (.node moves8Part0533 moves8Part0534)
/-- Generated certificate helper. -/
noncomputable def moves8Part0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0538 : MoveTable := (.node moves8Part0536 moves8Part0537)
/-- Generated certificate helper. -/
noncomputable def moves8Part0539 : MoveTable := (.node moves8Part0535 moves8Part0538)
/-- Generated certificate helper. -/
noncomputable def moves8Part0540 : MoveTable := (.node moves8Part0532 moves8Part0539)
/-- Generated certificate helper. -/
noncomputable def moves8Part0541 : MoveTable := (.node moves8Part0525 moves8Part0540)
/-- Generated certificate helper. -/
noncomputable def moves8Part0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0544 : MoveTable := (.node moves8Part0542 moves8Part0543)
/-- Generated certificate helper. -/
noncomputable def moves8Part0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0547 : MoveTable := (.node moves8Part0545 moves8Part0546)
/-- Generated certificate helper. -/
noncomputable def moves8Part0548 : MoveTable := (.node moves8Part0544 moves8Part0547)
/-- Generated certificate helper. -/
noncomputable def moves8Part0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0550 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0551 : MoveTable := (.node moves8Part0549 moves8Part0550)
/-- Generated certificate helper. -/
noncomputable def moves8Part0552 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0554 : MoveTable := (.node moves8Part0552 moves8Part0553)
/-- Generated certificate helper. -/
noncomputable def moves8Part0555 : MoveTable := (.node moves8Part0551 moves8Part0554)
/-- Generated certificate helper. -/
noncomputable def moves8Part0556 : MoveTable := (.node moves8Part0548 moves8Part0555)
/-- Generated certificate helper. -/
noncomputable def moves8Part0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0559 : MoveTable := (.node moves8Part0557 moves8Part0558)
/-- Generated certificate helper. -/
noncomputable def moves8Part0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0562 : MoveTable := (.node moves8Part0560 moves8Part0561)
/-- Generated certificate helper. -/
noncomputable def moves8Part0563 : MoveTable := (.node moves8Part0559 moves8Part0562)
/-- Generated certificate helper. -/
noncomputable def moves8Part0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0565 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0566 : MoveTable := (.node moves8Part0564 moves8Part0565)
/-- Generated certificate helper. -/
noncomputable def moves8Part0567 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0569 : MoveTable := (.node moves8Part0567 moves8Part0568)
/-- Generated certificate helper. -/
noncomputable def moves8Part0570 : MoveTable := (.node moves8Part0566 moves8Part0569)
/-- Generated certificate helper. -/
noncomputable def moves8Part0571 : MoveTable := (.node moves8Part0563 moves8Part0570)
/-- Generated certificate helper. -/
noncomputable def moves8Part0572 : MoveTable := (.node moves8Part0556 moves8Part0571)
/-- Generated certificate helper. -/
noncomputable def moves8Part0573 : MoveTable := (.node moves8Part0541 moves8Part0572)
/-- Generated certificate helper. -/
noncomputable def moves8Part0574 : MoveTable := (.leaf (⟨11, 1, (2,
    0, 0), ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x1c22aab84da193661cb79a08b03e41,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0, 3)), 0x39, 0, 0x620cbad0e38004f885536a5d729256,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0576 : MoveTable := (.node moves8Part0574 moves8Part0575)
/-- Generated certificate helper. -/
noncomputable def moves8Part0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0,
    -5, 0), (-4, 0, -3)), 0x39, 0, 0xac4436c1ca4d2c62b2e7012530a1eb,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0578 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (4, 3, 0)), 0x2d, 0, 0x44d64780323b2e5352c980d51755a2,
    0xe9dd4c8c5af9181658be6da69449339d141c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0579 : MoveTable := (.node moves8Part0577 moves8Part0578)
/-- Generated certificate helper. -/
noncomputable def moves8Part0580 : MoveTable := (.node moves8Part0576 moves8Part0579)
/-- Generated certificate helper. -/
noncomputable def moves8Part0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0xbad53a25106b1eeb56511100609c65,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x208c0384a3ada32635cf5de6a4d208,
    0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0583 : MoveTable := (.node moves8Part0581 moves8Part0582)
/-- Generated certificate helper. -/
noncomputable def moves8Part0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0586 : MoveTable := (.node moves8Part0584 moves8Part0585)
/-- Generated certificate helper. -/
noncomputable def moves8Part0587 : MoveTable := (.node moves8Part0583 moves8Part0586)
/-- Generated certificate helper. -/
noncomputable def moves8Part0588 : MoveTable := (.node moves8Part0580 moves8Part0587)
/-- Generated certificate helper. -/
noncomputable def moves8Part0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0591 : MoveTable := (.node moves8Part0589 moves8Part0590)
/-- Generated certificate helper. -/
noncomputable def moves8Part0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0594 : MoveTable := (.node moves8Part0592 moves8Part0593)
/-- Generated certificate helper. -/
noncomputable def moves8Part0595 : MoveTable := (.node moves8Part0591 moves8Part0594)
/-- Generated certificate helper. -/
noncomputable def moves8Part0596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0598 : MoveTable := (.node moves8Part0596 moves8Part0597)
/-- Generated certificate helper. -/
noncomputable def moves8Part0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0601 : MoveTable := (.node moves8Part0599 moves8Part0600)
/-- Generated certificate helper. -/
noncomputable def moves8Part0602 : MoveTable := (.node moves8Part0598 moves8Part0601)
/-- Generated certificate helper. -/
noncomputable def moves8Part0603 : MoveTable := (.node moves8Part0595 moves8Part0602)
/-- Generated certificate helper. -/
noncomputable def moves8Part0604 : MoveTable := (.node moves8Part0588 moves8Part0603)
/-- Generated certificate helper. -/
noncomputable def moves8Part0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0607 : MoveTable := (.node moves8Part0605 moves8Part0606)
/-- Generated certificate helper. -/
noncomputable def moves8Part0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0610 : MoveTable := (.node moves8Part0608 moves8Part0609)
/-- Generated certificate helper. -/
noncomputable def moves8Part0611 : MoveTable := (.node moves8Part0607 moves8Part0610)
/-- Generated certificate helper. -/
noncomputable def moves8Part0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0613 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0614 : MoveTable := (.node moves8Part0612 moves8Part0613)
/-- Generated certificate helper. -/
noncomputable def moves8Part0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0617 : MoveTable := (.node moves8Part0615 moves8Part0616)
/-- Generated certificate helper. -/
noncomputable def moves8Part0618 : MoveTable := (.node moves8Part0614 moves8Part0617)
/-- Generated certificate helper. -/
noncomputable def moves8Part0619 : MoveTable := (.node moves8Part0611 moves8Part0618)
/-- Generated certificate helper. -/
noncomputable def moves8Part0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0622 : MoveTable := (.node moves8Part0620 moves8Part0621)
/-- Generated certificate helper. -/
noncomputable def moves8Part0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0625 : MoveTable := (.node moves8Part0623 moves8Part0624)
/-- Generated certificate helper. -/
noncomputable def moves8Part0626 : MoveTable := (.node moves8Part0622 moves8Part0625)
/-- Generated certificate helper. -/
noncomputable def moves8Part0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0628 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0629 : MoveTable := (.node moves8Part0627 moves8Part0628)
/-- Generated certificate helper. -/
noncomputable def moves8Part0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0632 : MoveTable := (.node moves8Part0630 moves8Part0631)
/-- Generated certificate helper. -/
noncomputable def moves8Part0633 : MoveTable := (.node moves8Part0629 moves8Part0632)
/-- Generated certificate helper. -/
noncomputable def moves8Part0634 : MoveTable := (.node moves8Part0626 moves8Part0633)
/-- Generated certificate helper. -/
noncomputable def moves8Part0635 : MoveTable := (.node moves8Part0619 moves8Part0634)
/-- Generated certificate helper. -/
noncomputable def moves8Part0636 : MoveTable := (.node moves8Part0604 moves8Part0635)
/-- Generated certificate helper. -/
noncomputable def moves8Part0637 : MoveTable := (.node moves8Part0573 moves8Part0636)
/-- Generated certificate helper. -/
noncomputable def moves8Part0638 : MoveTable := (.leaf (⟨9, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0639 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0640 : MoveTable := (.node moves8Part0638 moves8Part0639)
/-- Generated certificate helper. -/
noncomputable def moves8Part0641 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (6, -13, 18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0642 : MoveTable := (.leaf (⟨6, 5, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (14, 18, 3)), 0x93, 0xc615, 0, 0x2d093751461c7c958bbecdd4904354ea00f1f4⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0643 : MoveTable := (.node moves8Part0641 moves8Part0642)
/-- Generated certificate helper. -/
noncomputable def moves8Part0644 : MoveTable := (.node moves8Part0640 moves8Part0643)
/-- Generated certificate helper. -/
noncomputable def moves8Part0645 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (14, -18, -3)), 0xc6, 0xca83, 0,
    0x2d03bb088e9b2e9b775b0b90566a18889a3f81⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0646 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, 18, 14), (-22, 6,
    -3), (-6, -13, 18)), 0x9c, 0xc4e8, 0, 0x200955fa674c155f7c1db2d990f4c3a2959448⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0647 : MoveTable := (.node moves8Part0645 moves8Part0646)
/-- Generated certificate helper. -/
noncomputable def moves8Part0648 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (-22, -3, -6)), 0x78, 0x1c445, 0,
    0x261831511dbb915ea97535cd91af2a25832ce0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0649 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0650 : MoveTable := (.node moves8Part0648 moves8Part0649)
/-- Generated certificate helper. -/
noncomputable def moves8Part0651 : MoveTable := (.node moves8Part0647 moves8Part0650)
/-- Generated certificate helper. -/
noncomputable def moves8Part0652 : MoveTable := (.node moves8Part0644 moves8Part0651)
/-- Generated certificate helper. -/
noncomputable def moves8Part0653 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)),
    0x4e, 0x2a0e1, 0, 0x283e85115b12fcc0bb6dc449b8e6b68185565c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0654 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0),
    ((13, -6, 18), (-18, 3, 14), (6, 22, 3)), 0x72, 0x2205d, 0,
    0x340298fc8864f9ac5753b35c246db4288df48c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0655 : MoveTable := (.node moves8Part0653 moves8Part0654)
/-- Generated certificate helper. -/
noncomputable def moves8Part0656 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0), ((13, 6, -18),
    (-6, 22, 3), (18, 3, 14)), 0xb1, 0x2885a, 0, 0x3026c06ce9567bd268a80ce5665b7849a8a796⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0657 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, -18, -6), (18,
    -14, 3), (-6, -3, 22)), 0x1b, 0x22343, 0,
    0x34089e457983c50b33aadd7b0e984260deb364⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0658 : MoveTable := (.node moves8Part0656 moves8Part0657)
/-- Generated certificate helper. -/
noncomputable def moves8Part0659 : MoveTable := (.node moves8Part0655 moves8Part0658)
/-- Generated certificate helper. -/
noncomputable def moves8Part0660 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13,
    6, 18), (-18, -3, 14), (6, -22, 3)), 0x27, 0x14a58, 0,
    0x1a93e213f0a6cd54e15e6ba22d01b7096749b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0661 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (-6, -3, -22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0662 : MoveTable := (.node moves8Part0660 moves8Part0661)
/-- Generated certificate helper. -/
noncomputable def moves8Part0663 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14, 3), (-6, 3, 22)), 0xb1, 0x14741, 0,
    0x1a0f1e69162775eabccd4283509a62c32337d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0664 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0665 : MoveTable := (.node moves8Part0663 moves8Part0664)
/-- Generated certificate helper. -/
noncomputable def moves8Part0666 : MoveTable := (.node moves8Part0662 moves8Part0665)
/-- Generated certificate helper. -/
noncomputable def moves8Part0667 : MoveTable := (.node moves8Part0659 moves8Part0666)
/-- Generated certificate helper. -/
noncomputable def moves8Part0668 : MoveTable := (.node moves8Part0652 moves8Part0667)
/-- Generated certificate helper. -/
noncomputable def moves8Part0669 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, 14, 18), (6, -18,
    13), (22, 3, -6)),
    0x87, 0x2b214, 0, 0x526c60bb8f1cb0514abfbb2e9cc4933339940⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0670 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0), ((-3,
    -22, 6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0,
    0x1f9a9db1921d79e2c957494094da58c0ce0b70⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0671 : MoveTable := (.node moves8Part0669 moves8Part0670)
/-- Generated certificate helper. -/
noncomputable def moves8Part0672 : MoveTable := (.leaf (⟨6, 20, (8, 0, 0), ((3, 6, 22),
    (-18, -13, 6), (14, -18, 3)), 0x93, 0x298d0, 0, 0x1d8824d6a3d9347335916ebd8c8d100ead7621⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0673 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6, 13, 18)), 0x9c, 0x22343, 0,
    0x6fd36b0ecc49c1794c82565b3688dcce20547⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0674 : MoveTable := (.node moves8Part0672 moves8Part0673)
/-- Generated certificate helper. -/
noncomputable def moves8Part0675 : MoveTable := (.node moves8Part0671 moves8Part0674)
/-- Generated certificate helper. -/
noncomputable def moves8Part0676 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, -18,
    14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea, 0,
    0x103059d7ea55cb476df1578a70e3d2644144b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0677 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14, 18, -3)), 0x6c, 0x21685, 0, 0x2166ca3ac20ee2e56cddfa6224629a8150bf94⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0678 : MoveTable := (.node moves8Part0676 moves8Part0677)
/-- Generated certificate helper. -/
noncomputable def moves8Part0679 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (14, -3, -18)), 0x2d, 0x22343, 0,
    0x1f9bb9128b4f5a13aa4db136006bd18a186c5c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0680 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42, 0, 0x33ee4765460cd71d4aa457960a86bf6402ce6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0681 : MoveTable := (.node moves8Part0679 moves8Part0680)
/-- Generated certificate helper. -/
noncomputable def moves8Part0682 : MoveTable := (.node moves8Part0678 moves8Part0681)
/-- Generated certificate helper. -/
noncomputable def moves8Part0683 : MoveTable := (.node moves8Part0675 moves8Part0682)
/-- Generated certificate helper. -/
noncomputable def moves8Part0684 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0686 : MoveTable := (.node moves8Part0684 moves8Part0685)
/-- Generated certificate helper. -/
noncomputable def moves8Part0687 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0689 : MoveTable := (.node moves8Part0687 moves8Part0688)
/-- Generated certificate helper. -/
noncomputable def moves8Part0690 : MoveTable := (.node moves8Part0686 moves8Part0689)
/-- Generated certificate helper. -/
noncomputable def moves8Part0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0693 : MoveTable := (.node moves8Part0691 moves8Part0692)
/-- Generated certificate helper. -/
noncomputable def moves8Part0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0696 : MoveTable := (.node moves8Part0694 moves8Part0695)
/-- Generated certificate helper. -/
noncomputable def moves8Part0697 : MoveTable := (.node moves8Part0693 moves8Part0696)
/-- Generated certificate helper. -/
noncomputable def moves8Part0698 : MoveTable := (.node moves8Part0690 moves8Part0697)
/-- Generated certificate helper. -/
noncomputable def moves8Part0699 : MoveTable := (.node moves8Part0683 moves8Part0698)
/-- Generated certificate helper. -/
noncomputable def moves8Part0700 : MoveTable := (.node moves8Part0668 moves8Part0699)
/-- Generated certificate helper. -/
noncomputable def moves8Part0701 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, 20, 0), (0, 0,
    29), (-20,
    21, 0)), 0x2d, 0x2c419, 0x325af2cd7120e1609eb27028242aec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0702 : MoveTable := (.leaf (⟨2, 1, (11, 0, 0),
    ((-21, 0, -20), (0, -29, 0), (-20, 0, 21)), 0x6c, 0x2c053, 0x651560a1c224477054d22a4ef6c26b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0703 : MoveTable := (.node moves8Part0701 moves8Part0702)
/-- Generated certificate helper. -/
noncomputable def moves8Part0704 : MoveTable := (.leaf (⟨8, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0705 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, -20, 0), (0,
    0, 29), (-20, -21, 0)), 0xd2, 0x2521a, 0x38545219738655192d0499ed9962b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0706 : MoveTable := (.node moves8Part0704 moves8Part0705)
/-- Generated certificate helper. -/
noncomputable def moves8Part0707 : MoveTable := (.node moves8Part0703 moves8Part0706)
/-- Generated certificate helper. -/
noncomputable def moves8Part0708 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0xda6555c44654ce8510b49c121bdb1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0709 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0710 : MoveTable := (.node moves8Part0708 moves8Part0709)
/-- Generated certificate helper. -/
noncomputable def moves8Part0711 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, -16, -24), (-16,
    21, -12), (24, 12, -11)), 0xe1, 0x1a868,
    0x50c1643251715a1592e9352a79c1e2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0712 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, -16, 24), (24,
    12,
    11), (16, -21, -12)), 0x2d, 0x19942, 0x706f3b1050a2d40795868d52d1c907, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0713 : MoveTable := (.node moves8Part0711 moves8Part0712)
/-- Generated certificate helper. -/
noncomputable def moves8Part0714 : MoveTable := (.node moves8Part0710 moves8Part0713)
/-- Generated certificate helper. -/
noncomputable def moves8Part0715 : MoveTable := (.node moves8Part0707 moves8Part0714)
/-- Generated certificate helper. -/
noncomputable def moves8Part0716 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, 16, -24), (-16,
    -21, -12), (24, -12, -11)), 0x1e,
    0x1306c, 0xa18f584c4f22d372b82d1aac062232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0717 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, 16, 24),
    (24, -12, 11), (16, 21, -12)), 0xd2, 0xb544, 0xac5a990ce82bccc5d00a0ba7725a02, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0718 : MoveTable := (.node moves8Part0716 moves8Part0717)
/-- Generated certificate helper. -/
noncomputable def moves8Part0719 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, -24, 16), (-16,
    12, 21), (-24, -11, -12)), 0x36, 0x2959,
    0x3a64078e2da4168ab1c6b04b3ba882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0720 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, -24, -16), (24,
    11,
    -12), (16, -12, 21)), 0x39, 0x2a63, 0x8c0adb98744cce87b0222297604aae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0721 : MoveTable := (.node moves8Part0719 moves8Part0720)
/-- Generated certificate helper. -/
noncomputable def moves8Part0722 : MoveTable := (.node moves8Part0718 moves8Part0721)
/-- Generated certificate helper. -/
noncomputable def moves8Part0723 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, 24, 12), (-12,
    -16, 21), (24, 3, 16)), 0x4e, 0x1c0a9,
    0x484d0bba92389769b083502ad2c5e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0724 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16,
    -21), (-24, -3, 16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0725 : MoveTable := (.node moves8Part0723 moves8Part0724)
/-- Generated certificate helper. -/
noncomputable def moves8Part0726 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, 12, 24), (24,
    16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0727 : MoveTable := (.leaf (⟨9, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16,
    3), (-12, 21, 16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0728 : MoveTable := (.node moves8Part0726 moves8Part0727)
/-- Generated certificate helper. -/
noncomputable def moves8Part0729 : MoveTable := (.node moves8Part0725 moves8Part0728)
/-- Generated certificate helper. -/
noncomputable def moves8Part0730 : MoveTable := (.node moves8Part0722 moves8Part0729)
/-- Generated certificate helper. -/
noncomputable def moves8Part0731 : MoveTable := (.node moves8Part0715 moves8Part0730)
/-- Generated certificate helper. -/
noncomputable def moves8Part0732 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (-12, -21, -16)),
    0x1b, 0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0733 : MoveTable := (.leaf (⟨9, 12, (8, 0, 0), ((11, 12,
    24), (-24, 16, 3), (-12, -21, 16)), 0x1b, 0x21a13, 0xb190e1a5f5b81a722832151702c66c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0734 : MoveTable := (.node moves8Part0732 moves8Part0733)
/-- Generated certificate helper. -/
noncomputable def moves8Part0735 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16, 21), (24, -3, 16)), 0xe4,
    0x232a8, 0x29b58950f64c6411ecb0a60675e54, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0736 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, 24, 12), (-12,
    16, -21), (-24, 3, 16)), 0x1b, 0x5313, 0x195660de0c3ba76955226a8144122f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0737 : MoveTable := (.node moves8Part0735 moves8Part0736)
/-- Generated certificate helper. -/
noncomputable def moves8Part0738 : MoveTable := (.node moves8Part0734 moves8Part0737)
/-- Generated certificate helper. -/
noncomputable def moves8Part0739 : MoveTable := (.leaf (⟨2, 26, (18, 0, 0), ((21, -16, -12), (16,
    3, 24), (-12, -24, 11)), 0x1e, 0x210ea,
    0x616678d6eeb3e920acd050103491a2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0740 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, -16, 12), (-12,
    -24,
    -11), (16, 3, -24)), 0x87, 0x5313, 0x4ddb67c5d5a166c31c88128600c970, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0741 : MoveTable := (.node moves8Part0739 moves8Part0740)
/-- Generated certificate helper. -/
noncomputable def moves8Part0742 : MoveTable := (.leaf (⟨9,
    25, (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0743 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, -12, 16), (16,
    24,
    -3), (12, -11, -24)), 0x9c, 0x2a644, 0x3942a44c711008985ccd7b96ca5a55, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0744 : MoveTable := (.node moves8Part0742 moves8Part0743)
/-- Generated certificate helper. -/
noncomputable def moves8Part0745 : MoveTable := (.node moves8Part0741 moves8Part0744)
/-- Generated certificate helper. -/
noncomputable def moves8Part0746 : MoveTable := (.node moves8Part0738 moves8Part0745)
/-- Generated certificate helper. -/
noncomputable def moves8Part0747 : MoveTable := (.leaf (⟨9, 25, (18, 0, 0), ((21, 12, -16), (12,
    11, 24), (16, -24, 3)), 0x39, 0x23a42,
    0x1c42f74e126dab74d04501c865b148, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0748 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24,
    -3), (12, 11, -24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0749 : MoveTable := (.node moves8Part0747 moves8Part0748)
/-- Generated certificate helper. -/
noncomputable def moves8Part0750 : MoveTable := (.leaf (⟨2,
    20, (18, 0, 0), ((21, 16, -12), (-16, 3, -24), (-12, 24, 11)), 0x4b, 0xd423,
    0x8be4dab2687403751c65a26c220166, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0751 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0x508039060b399042d193ba6cd8beae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0752 : MoveTable := (.node moves8Part0750 moves8Part0751)
/-- Generated certificate helper. -/
noncomputable def moves8Part0753 : MoveTable := (.node moves8Part0749 moves8Part0752)
/-- Generated certificate helper. -/
noncomputable def moves8Part0754 : MoveTable := (.leaf (⟨3, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x35e41b1c7ac6d2088a6821349a977, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0755 : MoveTable := (.leaf (⟨3, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    -21),
    (0, 21, -20)), 0x1b, 0x2c2c2, 0x4428954eeb104c58d6566808f60cee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0756 : MoveTable := (.node moves8Part0754 moves8Part0755)
/-- Generated certificate helper. -/
noncomputable def moves8Part0757 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0759 : MoveTable := (.node moves8Part0757 moves8Part0758)
/-- Generated certificate helper. -/
noncomputable def moves8Part0760 : MoveTable := (.node moves8Part0756 moves8Part0759)
/-- Generated certificate helper. -/
noncomputable def moves8Part0761 : MoveTable := (.node moves8Part0753 moves8Part0760)
/-- Generated certificate helper. -/
noncomputable def moves8Part0762 : MoveTable := (.node moves8Part0746 moves8Part0761)
/-- Generated certificate helper. -/
noncomputable def moves8Part0763 : MoveTable := (.node moves8Part0731 moves8Part0762)
/-- Generated certificate helper. -/
noncomputable def moves8Part0764 : MoveTable := (.node moves8Part0700 moves8Part0763)
/-- Generated certificate helper. -/
noncomputable def moves8Part0765 : MoveTable := (.node moves8Part0637 moves8Part0764)
/-- Generated certificate helper. -/
noncomputable def moves8Part0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0xb384801a076b2219ac69a3e4a292b7, 0x2fa6ca1d7af8905038b4eb138d4416cd963905⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0767 : MoveTable := (.leaf (⟨4, 1,
    (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c,
    0x21a951bcaa9304e041090da379b4eb, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0768 : MoveTable := (.node moves8Part0766 moves8Part0767)
/-- Generated certificate helper. -/
noncomputable def moves8Part0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0,
    0x7411101a9655d676bcb56492110c93, 0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0770 : MoveTable := (.leaf (⟨7, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0771 : MoveTable := (.node moves8Part0769 moves8Part0770)
/-- Generated certificate helper. -/
noncomputable def moves8Part0772 : MoveTable := (.node moves8Part0768 moves8Part0771)
/-- Generated certificate helper. -/
noncomputable def moves8Part0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0774 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0775 : MoveTable := (.node moves8Part0773 moves8Part0774)
/-- Generated certificate helper. -/
noncomputable def moves8Part0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0778 : MoveTable := (.node moves8Part0776 moves8Part0777)
/-- Generated certificate helper. -/
noncomputable def moves8Part0779 : MoveTable := (.node moves8Part0775 moves8Part0778)
/-- Generated certificate helper. -/
noncomputable def moves8Part0780 : MoveTable := (.node moves8Part0772 moves8Part0779)
/-- Generated certificate helper. -/
noncomputable def moves8Part0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0783 : MoveTable := (.node moves8Part0781 moves8Part0782)
/-- Generated certificate helper. -/
noncomputable def moves8Part0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0786 : MoveTable := (.node moves8Part0784 moves8Part0785)
/-- Generated certificate helper. -/
noncomputable def moves8Part0787 : MoveTable := (.node moves8Part0783 moves8Part0786)
/-- Generated certificate helper. -/
noncomputable def moves8Part0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0789 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0790 : MoveTable := (.node moves8Part0788 moves8Part0789)
/-- Generated certificate helper. -/
noncomputable def moves8Part0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0793 : MoveTable := (.node moves8Part0791 moves8Part0792)
/-- Generated certificate helper. -/
noncomputable def moves8Part0794 : MoveTable := (.node moves8Part0790 moves8Part0793)
/-- Generated certificate helper. -/
noncomputable def moves8Part0795 : MoveTable := (.node moves8Part0787 moves8Part0794)
/-- Generated certificate helper. -/
noncomputable def moves8Part0796 : MoveTable := (.node moves8Part0780 moves8Part0795)
/-- Generated certificate helper. -/
noncomputable def moves8Part0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0799 : MoveTable := (.node moves8Part0797 moves8Part0798)
/-- Generated certificate helper. -/
noncomputable def moves8Part0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0802 : MoveTable := (.node moves8Part0800 moves8Part0801)
/-- Generated certificate helper. -/
noncomputable def moves8Part0803 : MoveTable := (.node moves8Part0799 moves8Part0802)
/-- Generated certificate helper. -/
noncomputable def moves8Part0804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0805 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0806 : MoveTable := (.node moves8Part0804 moves8Part0805)
/-- Generated certificate helper. -/
noncomputable def moves8Part0807 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0809 : MoveTable := (.node moves8Part0807 moves8Part0808)
/-- Generated certificate helper. -/
noncomputable def moves8Part0810 : MoveTable := (.node moves8Part0806 moves8Part0809)
/-- Generated certificate helper. -/
noncomputable def moves8Part0811 : MoveTable := (.node moves8Part0803 moves8Part0810)
/-- Generated certificate helper. -/
noncomputable def moves8Part0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0814 : MoveTable := (.node moves8Part0812 moves8Part0813)
/-- Generated certificate helper. -/
noncomputable def moves8Part0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0816 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0817 : MoveTable := (.node moves8Part0815 moves8Part0816)
/-- Generated certificate helper. -/
noncomputable def moves8Part0818 : MoveTable := (.node moves8Part0814 moves8Part0817)
/-- Generated certificate helper. -/
noncomputable def moves8Part0819 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0820 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0821 : MoveTable := (.node moves8Part0819 moves8Part0820)
/-- Generated certificate helper. -/
noncomputable def moves8Part0822 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0824 : MoveTable := (.node moves8Part0822 moves8Part0823)
/-- Generated certificate helper. -/
noncomputable def moves8Part0825 : MoveTable := (.node moves8Part0821 moves8Part0824)
/-- Generated certificate helper. -/
noncomputable def moves8Part0826 : MoveTable := (.node moves8Part0818 moves8Part0825)
/-- Generated certificate helper. -/
noncomputable def moves8Part0827 : MoveTable := (.node moves8Part0811 moves8Part0826)
/-- Generated certificate helper. -/
noncomputable def moves8Part0828 : MoveTable := (.node moves8Part0796 moves8Part0827)
/-- Generated certificate helper. -/
noncomputable def moves8Part0829 : MoveTable := (.leaf (⟨1, 1, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x1c22aab84da193661cb79a08b03e41,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0, -3)), 0x39, 0, 0x620cbad0e38004f885536a5d729256,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0831 : MoveTable := (.node moves8Part0829 moves8Part0830)
/-- Generated certificate helper. -/
noncomputable def moves8Part0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0xef14954e6989482c52ad8e19bd0c,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0834 : MoveTable := (.node moves8Part0832 moves8Part0833)
/-- Generated certificate helper. -/
noncomputable def moves8Part0835 : MoveTable := (.node moves8Part0831 moves8Part0834)
/-- Generated certificate helper. -/
noncomputable def moves8Part0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x339e22b1a14254b390609d63785a54,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0837 : MoveTable := (.leaf (⟨3, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0xacef1b429221c034a16a7184f6142d,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0838 : MoveTable := (.node moves8Part0836 moves8Part0837)
/-- Generated certificate helper. -/
noncomputable def moves8Part0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0841 : MoveTable := (.node moves8Part0839 moves8Part0840)
/-- Generated certificate helper. -/
noncomputable def moves8Part0842 : MoveTable := (.node moves8Part0838 moves8Part0841)
/-- Generated certificate helper. -/
noncomputable def moves8Part0843 : MoveTable := (.node moves8Part0835 moves8Part0842)
/-- Generated certificate helper. -/
noncomputable def moves8Part0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0846 : MoveTable := (.node moves8Part0844 moves8Part0845)
/-- Generated certificate helper. -/
noncomputable def moves8Part0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0849 : MoveTable := (.node moves8Part0847 moves8Part0848)
/-- Generated certificate helper. -/
noncomputable def moves8Part0850 : MoveTable := (.node moves8Part0846 moves8Part0849)
/-- Generated certificate helper. -/
noncomputable def moves8Part0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0853 : MoveTable := (.node moves8Part0851 moves8Part0852)
/-- Generated certificate helper. -/
noncomputable def moves8Part0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0856 : MoveTable := (.node moves8Part0854 moves8Part0855)
/-- Generated certificate helper. -/
noncomputable def moves8Part0857 : MoveTable := (.node moves8Part0853 moves8Part0856)
/-- Generated certificate helper. -/
noncomputable def moves8Part0858 : MoveTable := (.node moves8Part0850 moves8Part0857)
/-- Generated certificate helper. -/
noncomputable def moves8Part0859 : MoveTable := (.node moves8Part0843 moves8Part0858)
/-- Generated certificate helper. -/
noncomputable def moves8Part0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0862 : MoveTable := (.node moves8Part0860 moves8Part0861)
/-- Generated certificate helper. -/
noncomputable def moves8Part0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0865 : MoveTable := (.node moves8Part0863 moves8Part0864)
/-- Generated certificate helper. -/
noncomputable def moves8Part0866 : MoveTable := (.node moves8Part0862 moves8Part0865)
/-- Generated certificate helper. -/
noncomputable def moves8Part0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0869 : MoveTable := (.node moves8Part0867 moves8Part0868)
/-- Generated certificate helper. -/
noncomputable def moves8Part0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0872 : MoveTable := (.node moves8Part0870 moves8Part0871)
/-- Generated certificate helper. -/
noncomputable def moves8Part0873 : MoveTable := (.node moves8Part0869 moves8Part0872)
/-- Generated certificate helper. -/
noncomputable def moves8Part0874 : MoveTable := (.node moves8Part0866 moves8Part0873)
/-- Generated certificate helper. -/
noncomputable def moves8Part0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0877 : MoveTable := (.node moves8Part0875 moves8Part0876)
/-- Generated certificate helper. -/
noncomputable def moves8Part0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0880 : MoveTable := (.node moves8Part0878 moves8Part0879)
/-- Generated certificate helper. -/
noncomputable def moves8Part0881 : MoveTable := (.node moves8Part0877 moves8Part0880)
/-- Generated certificate helper. -/
noncomputable def moves8Part0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0884 : MoveTable := (.node moves8Part0882 moves8Part0883)
/-- Generated certificate helper. -/
noncomputable def moves8Part0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0887 : MoveTable := (.node moves8Part0885 moves8Part0886)
/-- Generated certificate helper. -/
noncomputable def moves8Part0888 : MoveTable := (.node moves8Part0884 moves8Part0887)
/-- Generated certificate helper. -/
noncomputable def moves8Part0889 : MoveTable := (.node moves8Part0881 moves8Part0888)
/-- Generated certificate helper. -/
noncomputable def moves8Part0890 : MoveTable := (.node moves8Part0874 moves8Part0889)
/-- Generated certificate helper. -/
noncomputable def moves8Part0891 : MoveTable := (.node moves8Part0859 moves8Part0890)
/-- Generated certificate helper. -/
noncomputable def moves8Part0892 : MoveTable := (.node moves8Part0828 moves8Part0891)
/-- Generated certificate helper. -/
noncomputable def moves8Part0893 : MoveTable := (.leaf (⟨2, 5, (8,
    0, 0), ((3, -22, -6), (18, 6, -13), (14, -3, 18)), 0x78, 0xc4e8, 0,
    0x2d08e1a793b485ecbdc99971cc804d44a7869c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0894 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0), ((3, -14, 18), (22, -3,
    -6), (-6, -18, -13)), 0xe1, 0xd898, 0, 0x1c3a736162232ee33325ea0d41476bd36114cb⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0895 : MoveTable := (.node moves8Part0893 moves8Part0894)
/-- Generated certificate helper. -/
noncomputable def moves8Part0896 : MoveTable := (.leaf (⟨2, 22, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (-6, 13, -18)), 0x63, 0x15119, 0,
    0x22011f8ddba93662e3eeacb441f9a98b24848a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0897 : MoveTable := (.leaf (⟨4, 19, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (-14, -18, -3)), 0xc6, 0x1560c, 0, 0x2f19b3704e5e6c11aab68fc414235ca80175d5⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0898 : MoveTable := (.node moves8Part0896 moves8Part0897)
/-- Generated certificate helper. -/
noncomputable def moves8Part0899 : MoveTable := (.node moves8Part0895 moves8Part0898)
/-- Generated certificate helper. -/
noncomputable def moves8Part0900 : MoveTable := (.leaf (⟨9, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)), 0x63, 0x1ca0a, 0,
    0x35324b6b6e5d1eaaf43c0d50d9e910105c3383⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0901 : MoveTable := (.leaf (⟨8, 17, (15, 0, 0), ((-3, -18, -14), (-22,
    6, -3), (6, 13, -18)), 0x36, 0xd423, 0, 0x1c366e3497101266bd062f36a93ab41e72ac46⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0902 : MoveTable := (.node moves8Part0900 moves8Part0901)
/-- Generated certificate helper. -/
noncomputable def moves8Part0903 : MoveTable := (.leaf (⟨7, 0, (8, 0, 0), ((3, 14, -18), (-22, -3,
    -6), (-6, 18, 13)), 0xe1, 0xc615, 0,
    0x20063cd20d7ba1ef2a6dedcc1e33491d42a162⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0904 : MoveTable := (.leaf (⟨11, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3, -18)), 0x2d, 0xc15a, 0, 0x2d0469d23b711bb0d9e976b50aa901263e502f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0905 : MoveTable := (.node moves8Part0903 moves8Part0904)
/-- Generated certificate helper. -/
noncomputable def moves8Part0906 : MoveTable := (.node moves8Part0902 moves8Part0905)
/-- Generated certificate helper. -/
noncomputable def moves8Part0907 : MoveTable := (.node moves8Part0899 moves8Part0906)
/-- Generated certificate helper. -/
noncomputable def moves8Part0908 : MoveTable := (.leaf (⟨6, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72,
    0x2046b, 0, 0x321e0d4c3448da48f67d40974cabde05a45e1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0909 : MoveTable := (.leaf (⟨8, 14, (7, 0, 0), ((-13, 6,
    -18), (18, -3, -14), (-6, -22, -3)), 0x72, 0x2205d, 0,
    0x340298fc8864f9ac5753b35c246db4288df48c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0910 : MoveTable := (.node moves8Part0908 moves8Part0909)
/-- Generated certificate helper. -/
noncomputable def moves8Part0911 : MoveTable := (.leaf (⟨7, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0912 : MoveTable := (.leaf (⟨9, 15, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (18, -14, 3)), 0x8d, 0x2074a, 0,
    0x321692266287c482afb1e54d0b1b5966eec2e8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0913 : MoveTable := (.node moves8Part0911 moves8Part0912)
/-- Generated certificate helper. -/
noncomputable def moves8Part0914 : MoveTable := (.node moves8Part0910 moves8Part0913)
/-- Generated certificate helper. -/
noncomputable def moves8Part0915 : MoveTable := (.leaf (⟨4, 14, (7, 0, 0), ((-13,
    -6, -18), (18, 3, -14), (-6, 22, -3)), 0x27, 0x14a58, 0,
    0x1a93e213f0a6cd54e15e6ba22d01b7096749b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0916 : MoveTable := (.leaf (⟨6, 11, (16, 0, 0), ((13, 18, -6), (18,
    -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0917 : MoveTable := (.node moves8Part0915 moves8Part0916)
/-- Generated certificate helper. -/
noncomputable def moves8Part0918 : MoveTable := (.leaf (⟨2, 12, (16, 0, 0), ((13, -18, 6), (6, -3,
    -22), (18, 14, 3)), 0x27, 0x1c350, 0,
    0x56072657264b6ef28d40c36448abd2a13bf1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0919 : MoveTable := (.leaf (⟨10, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0, 0x1b393a6141d354ac17ae98465838dd35d178d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0920 : MoveTable := (.node moves8Part0918 moves8Part0919)
/-- Generated certificate helper. -/
noncomputable def moves8Part0921 : MoveTable := (.node moves8Part0917 moves8Part0920)
/-- Generated certificate helper. -/
noncomputable def moves8Part0922 : MoveTable := (.node moves8Part0914 moves8Part0921)
/-- Generated certificate helper. -/
noncomputable def moves8Part0923 : MoveTable := (.node moves8Part0907 moves8Part0922)
/-- Generated certificate helper. -/
noncomputable def moves8Part0924 : MoveTable := (.leaf (⟨8, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)),
    0x2d, 0x202d5, 0, 0x4c9bdc5c82ddc04dadc7955d2123aaed4a083⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0925 : MoveTable := (.leaf (⟨3, 20, (8, 0, 0), ((3,
    22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0926 : MoveTable := (.node moves8Part0924 moves8Part0925)
/-- Generated certificate helper. -/
noncomputable def moves8Part0927 : MoveTable := (.leaf (⟨9, 6, (8, 0, 0), ((3, 6, 22),
    (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0, 0x1956ac94b49d12f7787a349c88d018547bf260⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0928 : MoveTable := (.leaf (⟨10, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13, 18)), 0x36, 0x2a318, 0,
    0x11a4f6ee3447b2fbab8d982caa67e51050489⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0929 : MoveTable := (.node moves8Part0927 moves8Part0928)
/-- Generated certificate helper. -/
noncomputable def moves8Part0930 : MoveTable := (.node moves8Part0926 moves8Part0929)
/-- Generated certificate helper. -/
noncomputable def moves8Part0931 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((3,
    -18, 14), (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0,
    0x6e4065c8d19bbcc18af49979ed04e9aa32c45⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0932 : MoveTable := (.leaf (⟨5, 16, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (18, -13, 6)), 0x9c, 0x284cc, 0, 0x1b483e77a954c46d2eceb8432c4389c3804bb6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0933 : MoveTable := (.node moves8Part0931 moves8Part0932)
/-- Generated certificate helper. -/
noncomputable def moves8Part0934 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (18, 6, 13)), 0xe1, 0x28711, 0,
    0x1b4acd5063cb7ca78826f4e88826c2ce39581d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0935 : MoveTable := (.leaf (⟨4, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42, 0, 0x33ee4765460cd71d4aa457960a86bf6402ce6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0936 : MoveTable := (.node moves8Part0934 moves8Part0935)
/-- Generated certificate helper. -/
noncomputable def moves8Part0937 : MoveTable := (.node moves8Part0933 moves8Part0936)
/-- Generated certificate helper. -/
noncomputable def moves8Part0938 : MoveTable := (.node moves8Part0930 moves8Part0937)
/-- Generated certificate helper. -/
noncomputable def moves8Part0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0941 : MoveTable := (.node moves8Part0939 moves8Part0940)
/-- Generated certificate helper. -/
noncomputable def moves8Part0942 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0944 : MoveTable := (.node moves8Part0942 moves8Part0943)
/-- Generated certificate helper. -/
noncomputable def moves8Part0945 : MoveTable := (.node moves8Part0941 moves8Part0944)
/-- Generated certificate helper. -/
noncomputable def moves8Part0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0948 : MoveTable := (.node moves8Part0946 moves8Part0947)
/-- Generated certificate helper. -/
noncomputable def moves8Part0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0951 : MoveTable := (.node moves8Part0949 moves8Part0950)
/-- Generated certificate helper. -/
noncomputable def moves8Part0952 : MoveTable := (.node moves8Part0948 moves8Part0951)
/-- Generated certificate helper. -/
noncomputable def moves8Part0953 : MoveTable := (.node moves8Part0945 moves8Part0952)
/-- Generated certificate helper. -/
noncomputable def moves8Part0954 : MoveTable := (.node moves8Part0938 moves8Part0953)
/-- Generated certificate helper. -/
noncomputable def moves8Part0955 : MoveTable := (.node moves8Part0923 moves8Part0954)
/-- Generated certificate helper. -/
noncomputable def moves8Part0956 : MoveTable := (.leaf (⟨8, 0, (18, 0, 0), ((21, 20, 0), (20, -21,
    0), (0,
    0, 29)), 0xb4, 0x2c053, 0x2a18d0c1323829510e36792e652e6e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0957 : MoveTable := (.leaf (⟨10, 1, (18, 0, 0),
    ((21, 0, 20), (0, 29, 0), (20, 0, -21)), 0x6c, 0x2c053, 0x651560a1c224477054d22a4ef6c26b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0958 : MoveTable := (.node moves8Part0956 moves8Part0957)
/-- Generated certificate helper. -/
noncomputable def moves8Part0959 : MoveTable := (.leaf (⟨3, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0960 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((21, -20, 0), (20,
    21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x23cd75a9d318ad101eb4415ac80649, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0961 : MoveTable := (.node moves8Part0959 moves8Part0960)
/-- Generated certificate helper. -/
noncomputable def moves8Part0962 : MoveTable := (.node moves8Part0958 moves8Part0961)
/-- Generated certificate helper. -/
noncomputable def moves8Part0963 : MoveTable := (.leaf (⟨8, 9, (19, 0, 0), ((-3, -24, -16), (16,
    12, -21), (24, -11, 12)), 0x63, 0x1035c,
    0xda6555c44654ce8510b49c121bdb1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0964 : MoveTable := (.leaf (⟨10, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12,
    21), (-24, 11, 12)), 0xc9, 0x14e5, 0x59ea9b11f1734c282143a49812cee0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0965 : MoveTable := (.node moves8Part0963 moves8Part0964)
/-- Generated certificate helper. -/
noncomputable def moves8Part0966 : MoveTable := (.leaf (⟨6,
    7, (10, 0, 0), ((3, 16, 24), (16, -21, 12), (-24, -12, 11)), 0xe1, 0x1a868,
    0x50c1643251715a1592e9352a79c1e2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0967 : MoveTable := (.leaf (⟨9, 5, (19, 0, 0), ((-3, -16, 24), (-24,
    -12,
    -11), (16, -21, -12)), 0x87, 0x1b1a, 0x5c0c23d6612b9f1551370118890db6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0968 : MoveTable := (.node moves8Part0966 moves8Part0967)
/-- Generated certificate helper. -/
noncomputable def moves8Part0969 : MoveTable := (.node moves8Part0965 moves8Part0968)
/-- Generated certificate helper. -/
noncomputable def moves8Part0970 : MoveTable := (.node moves8Part0962 moves8Part0969)
/-- Generated certificate helper. -/
noncomputable def moves8Part0971 : MoveTable := (.leaf (⟨6, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0972 : MoveTable := (.leaf (⟨2, 10, (10, 0, 0), ((3, -16, -24),
    (-24, 12, -11), (16, 21, -12)), 0x87, 0x13305, 0x19d6f2562e9a60a68accba0a1900d4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0973 : MoveTable := (.node moves8Part0971 moves8Part0972)
/-- Generated certificate helper. -/
noncomputable def moves8Part0974 : MoveTable := (.leaf (⟨4, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x3a64078e2da4168ab1c6b04b3ba882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0975 : MoveTable := (.leaf (⟨7, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0976 : MoveTable := (.node moves8Part0974 moves8Part0975)
/-- Generated certificate helper. -/
noncomputable def moves8Part0977 : MoveTable := (.node moves8Part0973 moves8Part0976)
/-- Generated certificate helper. -/
noncomputable def moves8Part0978 : MoveTable := (.leaf (⟨4, 15, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x518378367501511a3c6449e4e1598b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0979 : MoveTable := (.leaf (⟨0, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (24, 3, -16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0980 : MoveTable := (.node moves8Part0978 moves8Part0979)
/-- Generated certificate helper. -/
noncomputable def moves8Part0981 : MoveTable := (.leaf (⟨7,
    16, (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (24, 16, 3)), 0x72, 0x2340d,
    0x8b5007a8b51b093b096774241a26e6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0982 : MoveTable := (.leaf (⟨8, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16,
    3), (-12, 21, 16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0983 : MoveTable := (.node moves8Part0981 moves8Part0982)
/-- Generated certificate helper. -/
noncomputable def moves8Part0984 : MoveTable := (.node moves8Part0980 moves8Part0983)
/-- Generated certificate helper. -/
noncomputable def moves8Part0985 : MoveTable := (.node moves8Part0977 moves8Part0984)
/-- Generated certificate helper. -/
noncomputable def moves8Part0986 : MoveTable := (.node moves8Part0970 moves8Part0985)
/-- Generated certificate helper. -/
noncomputable def moves8Part0987 : MoveTable := (.leaf (⟨9, 19, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (-12, -21, -16)),
    0xb1, 0x14a58, 0xa3c5645cb335469702076488a5b621, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0988 : MoveTable := (.leaf (⟨7, 15, (8, 0, 0), ((11, 12,
    24), (-12, -21, 16), (24, -16, -3)), 0x72, 0x20a99, 0x9092c3add6a0de4020b10c153356ed, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0989 : MoveTable := (.node moves8Part0987 moves8Part0988)
/-- Generated certificate helper. -/
noncomputable def moves8Part0990 : MoveTable := (.leaf (⟨1, 15, (21, 0, 0), ((-11, -24, 12), (12,
    -16, -21), (-24, 3, -16)), 0x1b,
    0x2046b, 0x3a5d2b096c7d0832822832ae16c2b3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0991 : MoveTable := (.leaf (⟨5, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x20901342ef03691ac945724f358ecc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0992 : MoveTable := (.node moves8Part0990 moves8Part0991)
/-- Generated certificate helper. -/
noncomputable def moves8Part0993 : MoveTable := (.node moves8Part0989 moves8Part0992)
/-- Generated certificate helper. -/
noncomputable def moves8Part0994 : MoveTable := (.leaf (⟨3, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24, 11)), 0xb4,
    0x29622, 0x4d056010cb3a8a383ae17c5b265513, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0995 : MoveTable := (.leaf (⟨3, 21, (11, 0, 0), ((-21, 16, -12),
    (16, 3, -24), (-12, -24, -11)), 0xb4, 0x14741, 0x71543591270dcc89d62c836d2a01e2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0996 : MoveTable := (.node moves8Part0994 moves8Part0995)
/-- Generated certificate helper. -/
noncomputable def moves8Part0997 : MoveTable := (.leaf (⟨7, 26, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (-12, 11, -24)), 0x36, 0xc615,
    0x20c406a92882cc193e96a9dc5bb233, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0998 : MoveTable := (.leaf (⟨9, 22, (18, 0, 0), ((21, -12, 16), (-12,
    11,
    24), (-16, -24, 3)), 0x93, 0x202d5, 0xade8d61ac484a2e1166a5a5e808c07, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part0999 : MoveTable := (.node moves8Part0997 moves8Part0998)
/-- Generated certificate helper. -/
noncomputable def moves8Part1000 : MoveTable := (.node moves8Part0996 moves8Part0999)
/-- Generated certificate helper. -/
noncomputable def moves8Part1001 : MoveTable := (.node moves8Part0993 moves8Part1000)
/-- Generated certificate helper. -/
noncomputable def moves8Part1002 : MoveTable := (.leaf (⟨5, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12, -11, -24)), 0x63,
    0x21a13, 0x3d4ae65e717cad45c0261900253509, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1003 : MoveTable := (.leaf (⟨6, 20, (18, 0, 0), ((21, 12, 16),
    (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x6b1e88ce5585dc13954310126a2ec4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1004 : MoveTable := (.node moves8Part1002 moves8Part1003)
/-- Generated certificate helper. -/
noncomputable def moves8Part1005 : MoveTable := (.leaf (⟨9, 21, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x3a48b1a8ae41ae1646b313c14959b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1006 : MoveTable := (.leaf (⟨10, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0x508039060b399042d193ba6cd8beae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1007 : MoveTable := (.node moves8Part1005 moves8Part1006)
/-- Generated certificate helper. -/
noncomputable def moves8Part1008 : MoveTable := (.node moves8Part1004 moves8Part1007)
/-- Generated certificate helper. -/
noncomputable def moves8Part1009 : MoveTable := (.leaf (⟨2, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x35e41b1c7ac6d2088a6821349a977, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1010 : MoveTable := (.leaf (⟨3, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, 21, -20)), 0xb1, 0x2521a, 0x684ac788ce9c2f401067446aa4cacb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1011 : MoveTable := (.node moves8Part1009 moves8Part1010)
/-- Generated certificate helper. -/
noncomputable def moves8Part1012 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1014 : MoveTable := (.node moves8Part1012 moves8Part1013)
/-- Generated certificate helper. -/
noncomputable def moves8Part1015 : MoveTable := (.node moves8Part1011 moves8Part1014)
/-- Generated certificate helper. -/
noncomputable def moves8Part1016 : MoveTable := (.node moves8Part1008 moves8Part1015)
/-- Generated certificate helper. -/
noncomputable def moves8Part1017 : MoveTable := (.node moves8Part1001 moves8Part1016)
/-- Generated certificate helper. -/
noncomputable def moves8Part1018 : MoveTable := (.node moves8Part0986 moves8Part1017)
/-- Generated certificate helper. -/
noncomputable def moves8Part1019 : MoveTable := (.node moves8Part0955 moves8Part1018)
/-- Generated certificate helper. -/
noncomputable def moves8Part1020 : MoveTable := (.node moves8Part0892 moves8Part1019)
/-- Generated certificate helper. -/
noncomputable def moves8Part1021 : MoveTable := (.node moves8Part0765 moves8Part1020)
/-- Generated certificate helper. -/
noncomputable def moves8Part1022 : MoveTable := (.node moves8Part0510 moves8Part1021)
/-- Generated certificate helper. -/
noncomputable def moves8Part1023 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0,
    0x1942c, 0x228eb40d15a8f72b6af1248c9c861, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2, -1)), 0, 0x1035c,
    0x21a951bcaa9304e041090da379b4eb, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1025 : MoveTable := (.node moves8Part1023 moves8Part1024)
/-- Generated certificate helper. -/
noncomputable def moves8Part1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x6dd76386714c100730527d54629074, 0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1027 : MoveTable := (.leaf (⟨9, 1,
    (1, 0, 0), ((1, 2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0xb06f16cd6780128649c2312b478d45,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1028 : MoveTable := (.node moves8Part1026 moves8Part1027)
/-- Generated certificate helper. -/
noncomputable def moves8Part1029 : MoveTable := (.node moves8Part1025 moves8Part1028)
/-- Generated certificate helper. -/
noncomputable def moves8Part1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1032 : MoveTable := (.node moves8Part1030 moves8Part1031)
/-- Generated certificate helper. -/
noncomputable def moves8Part1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1035 : MoveTable := (.node moves8Part1033 moves8Part1034)
/-- Generated certificate helper. -/
noncomputable def moves8Part1036 : MoveTable := (.node moves8Part1032 moves8Part1035)
/-- Generated certificate helper. -/
noncomputable def moves8Part1037 : MoveTable := (.node moves8Part1029 moves8Part1036)
/-- Generated certificate helper. -/
noncomputable def moves8Part1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1040 : MoveTable := (.node moves8Part1038 moves8Part1039)
/-- Generated certificate helper. -/
noncomputable def moves8Part1041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1043 : MoveTable := (.node moves8Part1041 moves8Part1042)
/-- Generated certificate helper. -/
noncomputable def moves8Part1044 : MoveTable := (.node moves8Part1040 moves8Part1043)
/-- Generated certificate helper. -/
noncomputable def moves8Part1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1047 : MoveTable := (.node moves8Part1045 moves8Part1046)
/-- Generated certificate helper. -/
noncomputable def moves8Part1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1050 : MoveTable := (.node moves8Part1048 moves8Part1049)
/-- Generated certificate helper. -/
noncomputable def moves8Part1051 : MoveTable := (.node moves8Part1047 moves8Part1050)
/-- Generated certificate helper. -/
noncomputable def moves8Part1052 : MoveTable := (.node moves8Part1044 moves8Part1051)
/-- Generated certificate helper. -/
noncomputable def moves8Part1053 : MoveTable := (.node moves8Part1037 moves8Part1052)
/-- Generated certificate helper. -/
noncomputable def moves8Part1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1056 : MoveTable := (.node moves8Part1054 moves8Part1055)
/-- Generated certificate helper. -/
noncomputable def moves8Part1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1059 : MoveTable := (.node moves8Part1057 moves8Part1058)
/-- Generated certificate helper. -/
noncomputable def moves8Part1060 : MoveTable := (.node moves8Part1056 moves8Part1059)
/-- Generated certificate helper. -/
noncomputable def moves8Part1061 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1063 : MoveTable := (.node moves8Part1061 moves8Part1062)
/-- Generated certificate helper. -/
noncomputable def moves8Part1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1066 : MoveTable := (.node moves8Part1064 moves8Part1065)
/-- Generated certificate helper. -/
noncomputable def moves8Part1067 : MoveTable := (.node moves8Part1063 moves8Part1066)
/-- Generated certificate helper. -/
noncomputable def moves8Part1068 : MoveTable := (.node moves8Part1060 moves8Part1067)
/-- Generated certificate helper. -/
noncomputable def moves8Part1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1071 : MoveTable := (.node moves8Part1069 moves8Part1070)
/-- Generated certificate helper. -/
noncomputable def moves8Part1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1074 : MoveTable := (.node moves8Part1072 moves8Part1073)
/-- Generated certificate helper. -/
noncomputable def moves8Part1075 : MoveTable := (.node moves8Part1071 moves8Part1074)
/-- Generated certificate helper. -/
noncomputable def moves8Part1076 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1078 : MoveTable := (.node moves8Part1076 moves8Part1077)
/-- Generated certificate helper. -/
noncomputable def moves8Part1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1081 : MoveTable := (.node moves8Part1079 moves8Part1080)
/-- Generated certificate helper. -/
noncomputable def moves8Part1082 : MoveTable := (.node moves8Part1078 moves8Part1081)
/-- Generated certificate helper. -/
noncomputable def moves8Part1083 : MoveTable := (.node moves8Part1075 moves8Part1082)
/-- Generated certificate helper. -/
noncomputable def moves8Part1084 : MoveTable := (.node moves8Part1068 moves8Part1083)
/-- Generated certificate helper. -/
noncomputable def moves8Part1085 : MoveTable := (.node moves8Part1053 moves8Part1084)
/-- Generated certificate helper. -/
noncomputable def moves8Part1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0x4b6ee216d20c66a041e243166a5467,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1088 : MoveTable := (.node moves8Part1086 moves8Part1087)
/-- Generated certificate helper. -/
noncomputable def moves8Part1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0,
    5, 0), (4, 0, 3)), 0xc6, 0, 0x958a475da954e2113e0038eb432d88,
    0xc84de98d58f92380c1c9502b77caf57378451⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1090 : MoveTable := (.leaf (⟨8, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0),
    (0, 0, 5)), 0x4b, 0, 0x4dd4070cb1236861424b99d15659e1,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1091 : MoveTable := (.node moves8Part1089 moves8Part1090)
/-- Generated certificate helper. -/
noncomputable def moves8Part1092 : MoveTable := (.node moves8Part1088 moves8Part1091)
/-- Generated certificate helper. -/
noncomputable def moves8Part1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x9a570ba154639afac6d231c8510c01,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0xb5e9594e11010675a5486082e698af,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1095 : MoveTable := (.node moves8Part1093 moves8Part1094)
/-- Generated certificate helper. -/
noncomputable def moves8Part1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1098 : MoveTable := (.node moves8Part1096 moves8Part1097)
/-- Generated certificate helper. -/
noncomputable def moves8Part1099 : MoveTable := (.node moves8Part1095 moves8Part1098)
/-- Generated certificate helper. -/
noncomputable def moves8Part1100 : MoveTable := (.node moves8Part1092 moves8Part1099)
/-- Generated certificate helper. -/
noncomputable def moves8Part1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1103 : MoveTable := (.node moves8Part1101 moves8Part1102)
/-- Generated certificate helper. -/
noncomputable def moves8Part1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1106 : MoveTable := (.node moves8Part1104 moves8Part1105)
/-- Generated certificate helper. -/
noncomputable def moves8Part1107 : MoveTable := (.node moves8Part1103 moves8Part1106)
/-- Generated certificate helper. -/
noncomputable def moves8Part1108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1110 : MoveTable := (.node moves8Part1108 moves8Part1109)
/-- Generated certificate helper. -/
noncomputable def moves8Part1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1113 : MoveTable := (.node moves8Part1111 moves8Part1112)
/-- Generated certificate helper. -/
noncomputable def moves8Part1114 : MoveTable := (.node moves8Part1110 moves8Part1113)
/-- Generated certificate helper. -/
noncomputable def moves8Part1115 : MoveTable := (.node moves8Part1107 moves8Part1114)
/-- Generated certificate helper. -/
noncomputable def moves8Part1116 : MoveTable := (.node moves8Part1100 moves8Part1115)
/-- Generated certificate helper. -/
noncomputable def moves8Part1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1119 : MoveTable := (.node moves8Part1117 moves8Part1118)
/-- Generated certificate helper. -/
noncomputable def moves8Part1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1122 : MoveTable := (.node moves8Part1120 moves8Part1121)
/-- Generated certificate helper. -/
noncomputable def moves8Part1123 : MoveTable := (.node moves8Part1119 moves8Part1122)
/-- Generated certificate helper. -/
noncomputable def moves8Part1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1125 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1126 : MoveTable := (.node moves8Part1124 moves8Part1125)
/-- Generated certificate helper. -/
noncomputable def moves8Part1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1129 : MoveTable := (.node moves8Part1127 moves8Part1128)
/-- Generated certificate helper. -/
noncomputable def moves8Part1130 : MoveTable := (.node moves8Part1126 moves8Part1129)
/-- Generated certificate helper. -/
noncomputable def moves8Part1131 : MoveTable := (.node moves8Part1123 moves8Part1130)
/-- Generated certificate helper. -/
noncomputable def moves8Part1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1134 : MoveTable := (.node moves8Part1132 moves8Part1133)
/-- Generated certificate helper. -/
noncomputable def moves8Part1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1137 : MoveTable := (.node moves8Part1135 moves8Part1136)
/-- Generated certificate helper. -/
noncomputable def moves8Part1138 : MoveTable := (.node moves8Part1134 moves8Part1137)
/-- Generated certificate helper. -/
noncomputable def moves8Part1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1140 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1141 : MoveTable := (.node moves8Part1139 moves8Part1140)
/-- Generated certificate helper. -/
noncomputable def moves8Part1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1144 : MoveTable := (.node moves8Part1142 moves8Part1143)
/-- Generated certificate helper. -/
noncomputable def moves8Part1145 : MoveTable := (.node moves8Part1141 moves8Part1144)
/-- Generated certificate helper. -/
noncomputable def moves8Part1146 : MoveTable := (.node moves8Part1138 moves8Part1145)
/-- Generated certificate helper. -/
noncomputable def moves8Part1147 : MoveTable := (.node moves8Part1131 moves8Part1146)
/-- Generated certificate helper. -/
noncomputable def moves8Part1148 : MoveTable := (.node moves8Part1116 moves8Part1147)
/-- Generated certificate helper. -/
noncomputable def moves8Part1149 : MoveTable := (.node moves8Part1085 moves8Part1148)
/-- Generated certificate helper. -/
noncomputable def moves8Part1150 : MoveTable := (.leaf (⟨9, 19, (8,
    0, 0), ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0,
    0x2f1865869bf695689cc1db61c8a04502b70abd⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1151 : MoveTable := (.leaf (⟨5, 3, (15, 0, 0), ((-3, 14, -18), (6, 18,
    13), (-22, 3, 6)), 0xd2, 0x4ad1, 0, 0x182b77207166fe577136b01bb4ea849741a089⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1152 : MoveTable := (.node moves8Part1150 moves8Part1151)
/-- Generated certificate helper. -/
noncomputable def moves8Part1153 : MoveTable := (.leaf (⟨5, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1154 : MoveTable := (.leaf (⟨0, 19, (15, 0, 0), ((-3, 6, -22), (-18,
    13, 6), (14, 18, 3)), 0xc6, 0x1560c, 0, 0x2f19b3704e5e6c11aab68fc414235ca80175d5⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1155 : MoveTable := (.node moves8Part1153 moves8Part1154)
/-- Generated certificate helper. -/
noncomputable def moves8Part1156 : MoveTable := (.node moves8Part1152 moves8Part1155)
/-- Generated certificate helper. -/
noncomputable def moves8Part1157 : MoveTable := (.leaf (⟨3, 23, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (-18, -13, -6)), 0x36, 0x1d811,
    0, 0x3722cf4a661f0e2ed5344f415dc808124cb7a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1158 : MoveTable := (.leaf (⟨7, 21, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (-22, 6, -3)), 0x6c, 0x56a1, 0, 0x1a17e257770803eb3d1537089956ab26b4a065⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1159 : MoveTable := (.node moves8Part1157 moves8Part1158)
/-- Generated certificate helper. -/
noncomputable def moves8Part1160 : MoveTable := (.leaf (⟨7, 3, (8, 0, 0), ((3, 14, -18), (-6, 18,
    13), (22, 3, 6)), 0x87, 0x429d, 0,
    0x1827ccae067b60e3468eebca2e5051db749103⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1161 : MoveTable := (.leaf (⟨7, 23, (15, 0, 0), ((-3, -22, -6), (14,
    3, -18), (18, -6, 13)), 0xe1, 0x1d508, 0, 0x372562702bf4cac574e1ec6402e4125c1ee46d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1162 : MoveTable := (.node moves8Part1160 moves8Part1161)
/-- Generated certificate helper. -/
noncomputable def moves8Part1163 : MoveTable := (.node moves8Part1159 moves8Part1162)
/-- Generated certificate helper. -/
noncomputable def moves8Part1164 : MoveTable := (.node moves8Part1156 moves8Part1163)
/-- Generated certificate helper. -/
noncomputable def moves8Part1165 : MoveTable := (.leaf (⟨10, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1166 : MoveTable := (.leaf (⟨9, 14, (16, 0, 0),
    ((13, -6, 18), (-18, 3, 14), (6, 22, 3)), 0x72, 0x2205d, 0,
    0x340298fc8864f9ac5753b35c246db4288df48c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1167 : MoveTable := (.node moves8Part1165 moves8Part1166)
/-- Generated certificate helper. -/
noncomputable def moves8Part1168 : MoveTable := (.leaf (⟨8, 10, (16, 0, 0), ((13, 6, -18),
    (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0, 0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1169 : MoveTable := (.leaf (⟨4, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318, 0,
    0x2837a58b8a03d20aedd9619c035631dd3e4aaa⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1170 : MoveTable := (.node moves8Part1168 moves8Part1169)
/-- Generated certificate helper. -/
noncomputable def moves8Part1171 : MoveTable := (.node moves8Part1167 moves8Part1170)
/-- Generated certificate helper. -/
noncomputable def moves8Part1172 : MoveTable := (.leaf (⟨10, 12, (16, 0, 0), ((13,
    6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0,
    0x5674e405f125d64cd1ee08b92ac0c68a7f4f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1173 : MoveTable := (.leaf (⟨4, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1174 : MoveTable := (.node moves8Part1172 moves8Part1173)
/-- Generated certificate helper. -/
noncomputable def moves8Part1175 : MoveTable := (.leaf (⟨3, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0,
    0x56072657264b6ef28d40c36448abd2a13bf1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1176 : MoveTable := (.leaf (⟨6, 12, (16, 0, 0), ((13, -6, -18), (6,
    22,
    -3), (18, -3, 14)), 0xb1, 0x1c445, 0, 0x562a78b04a6e4436369b3a5522165497c1faf⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1177 : MoveTable := (.node moves8Part1175 moves8Part1176)
/-- Generated certificate helper. -/
noncomputable def moves8Part1178 : MoveTable := (.node moves8Part1174 moves8Part1177)
/-- Generated certificate helper. -/
noncomputable def moves8Part1179 : MoveTable := (.node moves8Part1171 moves8Part1178)
/-- Generated certificate helper. -/
noncomputable def moves8Part1180 : MoveTable := (.node moves8Part1164 moves8Part1179)
/-- Generated certificate helper. -/
noncomputable def moves8Part1181 : MoveTable := (.leaf (⟨9, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b,
    0x2205d, 0, 0x6f84da9d0abda00b6c4b9945d8e59b71510e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1182 : MoveTable := (.leaf (⟨8, 5, (8, 0, 0), ((3, 22, -6),
    (18, -6, -13), (14, 3, 18)), 0x87, 0x210ea, 0, 0x216d224e69e3865f262f57b1293520073e068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1183 : MoveTable := (.node moves8Part1181 moves8Part1182)
/-- Generated certificate helper. -/
noncomputable def moves8Part1184 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (18, 13, -6)), 0x9c, 0x23a42, 0,
    0x27a9117bcb62e5769781ea6b052f008a8c7183⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1185 : MoveTable := (.leaf (⟨3, 3, (8, 0, 0), ((3, 18, -14), (-6, -13,
    -18), (22, -6, -3)), 0xc6, 0x2074a, 0, 0x4ccbad3ebc05d9b98a863a3c2eb6d15240d24⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1186 : MoveTable := (.node moves8Part1184 moves8Part1185)
/-- Generated certificate helper. -/
noncomputable def moves8Part1187 : MoveTable := (.node moves8Part1183 moves8Part1186)
/-- Generated certificate helper. -/
noncomputable def moves8Part1188 : MoveTable := (.leaf (⟨1, 17, (15, 0, 0), ((-3, 18, -14), (-22,
    -6, -3), (6, -13, -18)), 0x63,
    0x29622, 0, 0x6e4065c8d19bbcc18af49979ed04e9aa32c45⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1189 : MoveTable := (.leaf (⟨0, 23, (15, 0, 0), ((-3, 6,
    22), (14, 18, -3), (18, -13, 6)), 0x63, 0x2b214, 0,
    0x25b7c198d28b33d0d1b578b49020720571b7b9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1190 : MoveTable := (.node moves8Part1188 moves8Part1189)
/-- Generated certificate helper. -/
noncomputable def moves8Part1191 : MoveTable := (.leaf (⟨7, 16, (15, 0, 0), ((-3, 22, -6),
    (-14, 3, 18), (-18, -6, -13)), 0xe1, 0x28711, 0, 0x1b4acd5063cb7ca78826f4e88826c2ce39581d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1192 : MoveTable := (.leaf (⟨6, 3, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (-22, 3, -6)), 0x78, 0x20a99, 0,
    0x4ced8192b9f3af23bd18386dd479428b19109⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1193 : MoveTable := (.node moves8Part1191 moves8Part1192)
/-- Generated certificate helper. -/
noncomputable def moves8Part1194 : MoveTable := (.node moves8Part1190 moves8Part1193)
/-- Generated certificate helper. -/
noncomputable def moves8Part1195 : MoveTable := (.node moves8Part1187 moves8Part1194)
/-- Generated certificate helper. -/
noncomputable def moves8Part1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1198 : MoveTable := (.node moves8Part1196 moves8Part1197)
/-- Generated certificate helper. -/
noncomputable def moves8Part1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1201 : MoveTable := (.node moves8Part1199 moves8Part1200)
/-- Generated certificate helper. -/
noncomputable def moves8Part1202 : MoveTable := (.node moves8Part1198 moves8Part1201)
/-- Generated certificate helper. -/
noncomputable def moves8Part1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1205 : MoveTable := (.node moves8Part1203 moves8Part1204)
/-- Generated certificate helper. -/
noncomputable def moves8Part1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1208 : MoveTable := (.node moves8Part1206 moves8Part1207)
/-- Generated certificate helper. -/
noncomputable def moves8Part1209 : MoveTable := (.node moves8Part1205 moves8Part1208)
/-- Generated certificate helper. -/
noncomputable def moves8Part1210 : MoveTable := (.node moves8Part1202 moves8Part1209)
/-- Generated certificate helper. -/
noncomputable def moves8Part1211 : MoveTable := (.node moves8Part1195 moves8Part1210)
/-- Generated certificate helper. -/
noncomputable def moves8Part1212 : MoveTable := (.node moves8Part1180 moves8Part1211)
/-- Generated certificate helper. -/
noncomputable def moves8Part1213 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0xa352880583b44a49c807554d77b84b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1214 : MoveTable := (.leaf (⟨6, 3, (11, 0, 0), ((-21, 0, -20), (20, 0,
    -21), (0, 29, 0)), 0x63, 0x254c1, 0x405a3a3130892c591e60bbaab508cf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1215 : MoveTable := (.node moves8Part1213 moves8Part1214)
/-- Generated certificate helper. -/
noncomputable def moves8Part1216 : MoveTable := (.leaf (⟨9,
    1, (18, 0, 0), ((21, 0, -20), (0, 29, 0), (20, 0, 21)), 0x93, 0x2508b,
    0x9adb03bca9348151dc917082855994, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1217 : MoveTable := (.leaf (⟨1, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29),
    (20, 21, 0)), 0x87, 0x2c419, 0xb2282639418dc83ac8067c12b2cced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1218 : MoveTable := (.node moves8Part1216 moves8Part1217)
/-- Generated certificate helper. -/
noncomputable def moves8Part1219 : MoveTable := (.node moves8Part1215 moves8Part1218)
/-- Generated certificate helper. -/
noncomputable def moves8Part1220 : MoveTable := (.leaf (⟨9, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0xda6555c44654ce8510b49c121bdb1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1221 : MoveTable := (.leaf (⟨6, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1222 : MoveTable := (.node moves8Part1220 moves8Part1221)
/-- Generated certificate helper. -/
noncomputable def moves8Part1223 : MoveTable := (.leaf (⟨4,
    6, (19, 0, 0), ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0,
    0x656c07288744d776c82f8087129934, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1224 : MoveTable := (.leaf (⟨4, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (-24, -12, -11)), 0xb4, 0x13948, 0x78a70a9cd4ba564685c59450c05943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1225 : MoveTable := (.node moves8Part1223 moves8Part1224)
/-- Generated certificate helper. -/
noncomputable def moves8Part1226 : MoveTable := (.node moves8Part1222 moves8Part1225)
/-- Generated certificate helper. -/
noncomputable def moves8Part1227 : MoveTable := (.node moves8Part1219 moves8Part1226)
/-- Generated certificate helper. -/
noncomputable def moves8Part1228 : MoveTable := (.leaf (⟨10, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1229 : MoveTable := (.leaf (⟨3, 10, (19, 0, 0), ((-3, 16, 24),
    (24, -12, 11), (-16, -21, 12)), 0x87, 0x13305, 0x19d6f2562e9a60a68accba0a1900d4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1230 : MoveTable := (.node moves8Part1228 moves8Part1229)
/-- Generated certificate helper. -/
noncomputable def moves8Part1231 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1232 : MoveTable := (.leaf (⟨8, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11,
    12), (-16, 12, -21)), 0xc6, 0x19aa0, 0xb5c4e804935500b63cc51a5113d64d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1233 : MoveTable := (.node moves8Part1231 moves8Part1232)
/-- Generated certificate helper. -/
noncomputable def moves8Part1234 : MoveTable := (.node moves8Part1230 moves8Part1233)
/-- Generated certificate helper. -/
noncomputable def moves8Part1235 : MoveTable := (.leaf (⟨8, 15, (21, 0, 0), ((-11, 24, 12), (12,
    16, -21), (-24, -3, -16)), 0xb1, 0x466a,
    0x518378367501511a3c6449e4e1598b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1236 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((11, -24, 12), (12,
    16,
    21), (-24, -3, 16)), 0x1b, 0x23151, 0x7a0b1ab54020e6c5d8e2a4aee34121, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1237 : MoveTable := (.node moves8Part1235 moves8Part1236)
/-- Generated certificate helper. -/
noncomputable def moves8Part1238 : MoveTable := (.leaf (⟨11, 18, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (-12, 21, -16)), 0x4e, 0x2909c,
    0x229925b6e7b22261c1f5488140b8b3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1239 : MoveTable := (.leaf (⟨3, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16,
    3), (-12, 21, 16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1240 : MoveTable := (.node moves8Part1238 moves8Part1239)
/-- Generated certificate helper. -/
noncomputable def moves8Part1241 : MoveTable := (.node moves8Part1237 moves8Part1240)
/-- Generated certificate helper. -/
noncomputable def moves8Part1242 : MoveTable := (.node moves8Part1234 moves8Part1241)
/-- Generated certificate helper. -/
noncomputable def moves8Part1243 : MoveTable := (.node moves8Part1227 moves8Part1242)
/-- Generated certificate helper. -/
noncomputable def moves8Part1244 : MoveTable := (.leaf (⟨2, 12, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (12, 21, 16)), 0x4e,
    0xca83, 0x9b0b15c0540c88a69ee07d46943ac6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1245 : MoveTable := (.leaf (⟨10, 15, (21, 0, 0), ((-11, -12, -24),
    (12, 21, -16), (-24, 16, 3)), 0x72, 0x20a99, 0x9092c3add6a0de4020b10c153356ed, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1246 : MoveTable := (.node moves8Part1244 moves8Part1245)
/-- Generated certificate helper. -/
noncomputable def moves8Part1247 : MoveTable := (.leaf (⟨11, 16, (21, 0, 0), ((-11, -24, 12),
    (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8,
    0x29b58950f64c6411ecb0a60675e54, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1248 : MoveTable := (.leaf (⟨9, 15, (8, 0, 0), ((11, 24, 12), (-12,
    16,
    -21), (24, -3, -16)), 0x4e, 0x454b, 0xacdb0b84ca8a0a020df45b2c2748e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1249 : MoveTable := (.node moves8Part1247 moves8Part1248)
/-- Generated certificate helper. -/
noncomputable def moves8Part1250 : MoveTable := (.node moves8Part1246 moves8Part1249)
/-- Generated certificate helper. -/
noncomputable def moves8Part1251 : MoveTable := (.leaf (⟨0, 24, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (16, 3, 24)), 0xd2, 0x2b460,
    0x45cd521ca91ac20a3e626c99674550, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1252 : MoveTable := (.leaf (⟨4, 25, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x61907501642d049bdaad9be5180dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1253 : MoveTable := (.node moves8Part1251 moves8Part1252)
/-- Generated certificate helper. -/
noncomputable def moves8Part1254 : MoveTable := (.leaf (⟨7, 25, (18, 0, 0), ((21, -12, -16), (12,
    -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1255 : MoveTable := (.leaf (⟨8, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (-12, 11, 24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1256 : MoveTable := (.node moves8Part1254 moves8Part1255)
/-- Generated certificate helper. -/
noncomputable def moves8Part1257 : MoveTable := (.node moves8Part1253 moves8Part1256)
/-- Generated certificate helper. -/
noncomputable def moves8Part1258 : MoveTable := (.node moves8Part1250 moves8Part1257)
/-- Generated certificate helper. -/
noncomputable def moves8Part1259 : MoveTable := (.leaf (⟨7, 23, (11, 0, 0), ((-21, -12, 16), (12,
    11, 24), (-16, 24, -3)), 0x93,
    0x2885a, 0x9020a5882341c86616748dab7725ed, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1260 : MoveTable := (.leaf (⟨4, 21, (11, 0, 0), ((-21, -12, -16),
    (16, -24, -3), (-12, -11, 24)), 0x63, 0x14a58, 0x5a92e39483305178cd95a59f013412, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1261 : MoveTable := (.node moves8Part1259 moves8Part1260)
/-- Generated certificate helper. -/
noncomputable def moves8Part1262 : MoveTable := (.leaf (⟨6, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d, 0x1d062,
    0x936cc8ba0a7d05358c01ba2a639125, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1263 : MoveTable := (.leaf (⟨2, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0x508039060b399042d193ba6cd8beae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1264 : MoveTable := (.node moves8Part1262 moves8Part1263)
/-- Generated certificate helper. -/
noncomputable def moves8Part1265 : MoveTable := (.node moves8Part1261 moves8Part1264)
/-- Generated certificate helper. -/
noncomputable def moves8Part1266 : MoveTable := (.leaf (⟨5, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0xb2d32aa91119c04bd270339e22b1a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1267 : MoveTable := (.leaf (⟨4, 29, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20),
    (0, -20, -21)), 0x27, 0x2508b, 0x794cd7044cbce90180e44d6c85c64a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1268 : MoveTable := (.node moves8Part1266 moves8Part1267)
/-- Generated certificate helper. -/
noncomputable def moves8Part1269 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1271 : MoveTable := (.node moves8Part1269 moves8Part1270)
/-- Generated certificate helper. -/
noncomputable def moves8Part1272 : MoveTable := (.node moves8Part1268 moves8Part1271)
/-- Generated certificate helper. -/
noncomputable def moves8Part1273 : MoveTable := (.node moves8Part1265 moves8Part1272)
/-- Generated certificate helper. -/
noncomputable def moves8Part1274 : MoveTable := (.node moves8Part1258 moves8Part1273)
/-- Generated certificate helper. -/
noncomputable def moves8Part1275 : MoveTable := (.node moves8Part1243 moves8Part1274)
/-- Generated certificate helper. -/
noncomputable def moves8Part1276 : MoveTable := (.node moves8Part1212 moves8Part1275)
/-- Generated certificate helper. -/
noncomputable def moves8Part1277 : MoveTable := (.node moves8Part1149 moves8Part1276)
/-- Generated certificate helper. -/
noncomputable def moves8Part1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x22aefad0b24ac730b22d320ee85802, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1279 : MoveTable := (.leaf (⟨6, 1,
    (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c,
    0x21a951bcaa9304e041090da379b4eb, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1280 : MoveTable := (.node moves8Part1278 moves8Part1279)
/-- Generated certificate helper. -/
noncomputable def moves8Part1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x6dd76386714c100730527d54629074, 0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1282 : MoveTable := (.leaf (⟨1, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1283 : MoveTable := (.node moves8Part1281 moves8Part1282)
/-- Generated certificate helper. -/
noncomputable def moves8Part1284 : MoveTable := (.node moves8Part1280 moves8Part1283)
/-- Generated certificate helper. -/
noncomputable def moves8Part1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1286 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1287 : MoveTable := (.node moves8Part1285 moves8Part1286)
/-- Generated certificate helper. -/
noncomputable def moves8Part1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1290 : MoveTable := (.node moves8Part1288 moves8Part1289)
/-- Generated certificate helper. -/
noncomputable def moves8Part1291 : MoveTable := (.node moves8Part1287 moves8Part1290)
/-- Generated certificate helper. -/
noncomputable def moves8Part1292 : MoveTable := (.node moves8Part1284 moves8Part1291)
/-- Generated certificate helper. -/
noncomputable def moves8Part1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1295 : MoveTable := (.node moves8Part1293 moves8Part1294)
/-- Generated certificate helper. -/
noncomputable def moves8Part1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1298 : MoveTable := (.node moves8Part1296 moves8Part1297)
/-- Generated certificate helper. -/
noncomputable def moves8Part1299 : MoveTable := (.node moves8Part1295 moves8Part1298)
/-- Generated certificate helper. -/
noncomputable def moves8Part1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1301 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1302 : MoveTable := (.node moves8Part1300 moves8Part1301)
/-- Generated certificate helper. -/
noncomputable def moves8Part1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1305 : MoveTable := (.node moves8Part1303 moves8Part1304)
/-- Generated certificate helper. -/
noncomputable def moves8Part1306 : MoveTable := (.node moves8Part1302 moves8Part1305)
/-- Generated certificate helper. -/
noncomputable def moves8Part1307 : MoveTable := (.node moves8Part1299 moves8Part1306)
/-- Generated certificate helper. -/
noncomputable def moves8Part1308 : MoveTable := (.node moves8Part1292 moves8Part1307)
/-- Generated certificate helper. -/
noncomputable def moves8Part1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1311 : MoveTable := (.node moves8Part1309 moves8Part1310)
/-- Generated certificate helper. -/
noncomputable def moves8Part1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1314 : MoveTable := (.node moves8Part1312 moves8Part1313)
/-- Generated certificate helper. -/
noncomputable def moves8Part1315 : MoveTable := (.node moves8Part1311 moves8Part1314)
/-- Generated certificate helper. -/
noncomputable def moves8Part1316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1317 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1318 : MoveTable := (.node moves8Part1316 moves8Part1317)
/-- Generated certificate helper. -/
noncomputable def moves8Part1319 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1321 : MoveTable := (.node moves8Part1319 moves8Part1320)
/-- Generated certificate helper. -/
noncomputable def moves8Part1322 : MoveTable := (.node moves8Part1318 moves8Part1321)
/-- Generated certificate helper. -/
noncomputable def moves8Part1323 : MoveTable := (.node moves8Part1315 moves8Part1322)
/-- Generated certificate helper. -/
noncomputable def moves8Part1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1326 : MoveTable := (.node moves8Part1324 moves8Part1325)
/-- Generated certificate helper. -/
noncomputable def moves8Part1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1329 : MoveTable := (.node moves8Part1327 moves8Part1328)
/-- Generated certificate helper. -/
noncomputable def moves8Part1330 : MoveTable := (.node moves8Part1326 moves8Part1329)
/-- Generated certificate helper. -/
noncomputable def moves8Part1331 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1332 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1333 : MoveTable := (.node moves8Part1331 moves8Part1332)
/-- Generated certificate helper. -/
noncomputable def moves8Part1334 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1336 : MoveTable := (.node moves8Part1334 moves8Part1335)
/-- Generated certificate helper. -/
noncomputable def moves8Part1337 : MoveTable := (.node moves8Part1333 moves8Part1336)
/-- Generated certificate helper. -/
noncomputable def moves8Part1338 : MoveTable := (.node moves8Part1330 moves8Part1337)
/-- Generated certificate helper. -/
noncomputable def moves8Part1339 : MoveTable := (.node moves8Part1323 moves8Part1338)
/-- Generated certificate helper. -/
noncomputable def moves8Part1340 : MoveTable := (.node moves8Part1308 moves8Part1339)
/-- Generated certificate helper. -/
noncomputable def moves8Part1341 : MoveTable := (.leaf (⟨7, 0, (2, 0,
    0), ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x4326f386b614a0b251a653925bc403,
    0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1343 : MoveTable := (.node moves8Part1341 moves8Part1342)
/-- Generated certificate helper. -/
noncomputable def moves8Part1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4),
    (-4, 0, -3), (0, 5, 0)), 0x63, 0, 0xb54277cd885c24233684182372a5ca,
    0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1345 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0x4dd4070cb1236861424b99d15659e1,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1346 : MoveTable := (.node moves8Part1344 moves8Part1345)
/-- Generated certificate helper. -/
noncomputable def moves8Part1347 : MoveTable := (.node moves8Part1343 moves8Part1346)
/-- Generated certificate helper. -/
noncomputable def moves8Part1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x9a570ba154639afac6d231c8510c01,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x1942701844946d57b9ac4428954eeb,
    0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1350 : MoveTable := (.node moves8Part1348 moves8Part1349)
/-- Generated certificate helper. -/
noncomputable def moves8Part1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1353 : MoveTable := (.node moves8Part1351 moves8Part1352)
/-- Generated certificate helper. -/
noncomputable def moves8Part1354 : MoveTable := (.node moves8Part1350 moves8Part1353)
/-- Generated certificate helper. -/
noncomputable def moves8Part1355 : MoveTable := (.node moves8Part1347 moves8Part1354)
/-- Generated certificate helper. -/
noncomputable def moves8Part1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1358 : MoveTable := (.node moves8Part1356 moves8Part1357)
/-- Generated certificate helper. -/
noncomputable def moves8Part1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1360 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1361 : MoveTable := (.node moves8Part1359 moves8Part1360)
/-- Generated certificate helper. -/
noncomputable def moves8Part1362 : MoveTable := (.node moves8Part1358 moves8Part1361)
/-- Generated certificate helper. -/
noncomputable def moves8Part1363 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1365 : MoveTable := (.node moves8Part1363 moves8Part1364)
/-- Generated certificate helper. -/
noncomputable def moves8Part1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1368 : MoveTable := (.node moves8Part1366 moves8Part1367)
/-- Generated certificate helper. -/
noncomputable def moves8Part1369 : MoveTable := (.node moves8Part1365 moves8Part1368)
/-- Generated certificate helper. -/
noncomputable def moves8Part1370 : MoveTable := (.node moves8Part1362 moves8Part1369)
/-- Generated certificate helper. -/
noncomputable def moves8Part1371 : MoveTable := (.node moves8Part1355 moves8Part1370)
/-- Generated certificate helper. -/
noncomputable def moves8Part1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1374 : MoveTable := (.node moves8Part1372 moves8Part1373)
/-- Generated certificate helper. -/
noncomputable def moves8Part1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1377 : MoveTable := (.node moves8Part1375 moves8Part1376)
/-- Generated certificate helper. -/
noncomputable def moves8Part1378 : MoveTable := (.node moves8Part1374 moves8Part1377)
/-- Generated certificate helper. -/
noncomputable def moves8Part1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1380 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1381 : MoveTable := (.node moves8Part1379 moves8Part1380)
/-- Generated certificate helper. -/
noncomputable def moves8Part1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1384 : MoveTable := (.node moves8Part1382 moves8Part1383)
/-- Generated certificate helper. -/
noncomputable def moves8Part1385 : MoveTable := (.node moves8Part1381 moves8Part1384)
/-- Generated certificate helper. -/
noncomputable def moves8Part1386 : MoveTable := (.node moves8Part1378 moves8Part1385)
/-- Generated certificate helper. -/
noncomputable def moves8Part1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1389 : MoveTable := (.node moves8Part1387 moves8Part1388)
/-- Generated certificate helper. -/
noncomputable def moves8Part1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1392 : MoveTable := (.node moves8Part1390 moves8Part1391)
/-- Generated certificate helper. -/
noncomputable def moves8Part1393 : MoveTable := (.node moves8Part1389 moves8Part1392)
/-- Generated certificate helper. -/
noncomputable def moves8Part1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1395 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1396 : MoveTable := (.node moves8Part1394 moves8Part1395)
/-- Generated certificate helper. -/
noncomputable def moves8Part1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1399 : MoveTable := (.node moves8Part1397 moves8Part1398)
/-- Generated certificate helper. -/
noncomputable def moves8Part1400 : MoveTable := (.node moves8Part1396 moves8Part1399)
/-- Generated certificate helper. -/
noncomputable def moves8Part1401 : MoveTable := (.node moves8Part1393 moves8Part1400)
/-- Generated certificate helper. -/
noncomputable def moves8Part1402 : MoveTable := (.node moves8Part1386 moves8Part1401)
/-- Generated certificate helper. -/
noncomputable def moves8Part1403 : MoveTable := (.node moves8Part1371 moves8Part1402)
/-- Generated certificate helper. -/
noncomputable def moves8Part1404 : MoveTable := (.node moves8Part1340 moves8Part1403)
/-- Generated certificate helper. -/
noncomputable def moves8Part1405 : MoveTable := (.leaf (⟨4, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1406 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, -14, 18), (-22, 3,
    6), (6, 18, 13)), 0x1e, 0x15843, 0, 0x220df28299dcdedecc5e343abca8940d90a924⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1407 : MoveTable := (.node moves8Part1405 moves8Part1406)
/-- Generated certificate helper. -/
noncomputable def moves8Part1408 : MoveTable := (.leaf (⟨1, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1409 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0), ((-3, 6, -22), (14, 18,
    3), (-18, 13, 6)), 0xc9, 0x1c445, 0, 0x3538bb2d5ee44a9a07a5d5d2a0024bec11f198⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1410 : MoveTable := (.node moves8Part1408 moves8Part1409)
/-- Generated certificate helper. -/
noncomputable def moves8Part1411 : MoveTable := (.node moves8Part1407 moves8Part1410)
/-- Generated certificate helper. -/
noncomputable def moves8Part1412 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)), 0x9c, 0x4ad1,
    0, 0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1413 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (-22, 6, -3)), 0x6c, 0x56a1, 0, 0x1a17e257770803eb3d1537089956ab26b4a065⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1414 : MoveTable := (.node moves8Part1412 moves8Part1413)
/-- Generated certificate helper. -/
noncomputable def moves8Part1415 : MoveTable := (.leaf (⟨6, 21, (15, 0, 0), ((-3, -14, 18), (6,
    -18, -13), (22, 3, 6)), 0xd2, 0x545c, 0,
    0x1a17488f063971676786a9daaa715999641523⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1416 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 22, 6), (-14, -3,
    18), (18, -6, 13)), 0xb4, 0x1c350, 0, 0x3535e65123b6da4155e9ae7482c50a1e2e606c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1417 : MoveTable := (.node moves8Part1415 moves8Part1416)
/-- Generated certificate helper. -/
noncomputable def moves8Part1418 : MoveTable := (.node moves8Part1414 moves8Part1417)
/-- Generated certificate helper. -/
noncomputable def moves8Part1419 : MoveTable := (.node moves8Part1411 moves8Part1418)
/-- Generated certificate helper. -/
noncomputable def moves8Part1420 : MoveTable := (.leaf (⟨11, 13, (16, 0, 0), ((13, -18, -6), (18,
    14, -3), (-6, 3, -22)), 0x1b,
    0x210ea, 0, 0x2a3e09305350ec449a6582593cc7bec195d27d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1421 : MoveTable := (.leaf (⟨5, 9, (7, 0, 0), ((-13, 6,
    -18), (6, 22, 3), (-18, 3, 14)), 0x4e, 0x284cc, 0,
    0x3023acbd60e0d7181544e97d102fdcb2ab7131⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1422 : MoveTable := (.node moves8Part1420 moves8Part1421)
/-- Generated certificate helper. -/
noncomputable def moves8Part1423 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, -6, 18),
    (-18, -3, -14), (-6, 22, 3)), 0x27, 0x2a80b, 0, 0x2838b02fea50bdde04c88ad369d8980f692b95⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1424 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318, 0,
    0x2837a58b8a03d20aedd9619c035631dd3e4aaa⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1425 : MoveTable := (.node moves8Part1423 moves8Part1424)
/-- Generated certificate helper. -/
noncomputable def moves8Part1426 : MoveTable := (.node moves8Part1422 moves8Part1425)
/-- Generated certificate helper. -/
noncomputable def moves8Part1427 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13,
    6, 18), (18, 3, -14), (6, -22, 3)), 0x8d, 0x15843, 0,
    0x74645e14f568bec90165a5d1b0e04ec797155⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1428 : MoveTable := (.leaf (⟨5, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1429 : MoveTable := (.node moves8Part1427 moves8Part1428)
/-- Generated certificate helper. -/
noncomputable def moves8Part1430 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, 18, -6), (-18,
    -14, -3), (-6, 3, 22)), 0x1b, 0x15119, 0,
    0x740f62862de986765bb48274cc7d5b0054abc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1431 : MoveTable := (.leaf (⟨11, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1432 : MoveTable := (.node moves8Part1430 moves8Part1431)
/-- Generated certificate helper. -/
noncomputable def moves8Part1433 : MoveTable := (.node moves8Part1429 moves8Part1432)
/-- Generated certificate helper. -/
noncomputable def moves8Part1434 : MoveTable := (.node moves8Part1426 moves8Part1433)
/-- Generated certificate helper. -/
noncomputable def moves8Part1435 : MoveTable := (.node moves8Part1419 moves8Part1434)
/-- Generated certificate helper. -/
noncomputable def moves8Part1436 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (-22, -3, 6)),
    0x78, 0x284cc, 0, 0x2d939e4c02fcc88fbd43b45563332ecc424a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1437 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0), ((-3,
    -22, 6), (14, 3, 18), (-18, 6, 13)), 0xe1, 0x232a8, 0,
    0x27acae32711bb852aa374f7024b64044fe0f0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1438 : MoveTable := (.node moves8Part1436 moves8Part1437)
/-- Generated certificate helper. -/
noncomputable def moves8Part1439 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 6, 22),
    (-14, 18, -3), (18, 13, -6)), 0x9c, 0x23a42, 0, 0x27a9117bcb62e5769781ea6b052f008a8c7183⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1440 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (6, 13, 18)), 0x36, 0x2a318, 0,
    0x11a4f6ee3447b2fbab8d982caa67e51050489⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1441 : MoveTable := (.node moves8Part1439 moves8Part1440)
/-- Generated certificate helper. -/
noncomputable def moves8Part1442 : MoveTable := (.node moves8Part1438 moves8Part1441)
/-- Generated certificate helper. -/
noncomputable def moves8Part1443 : MoveTable := (.leaf (⟨6, 21, (15, 0, 0), ((-3,
    18, -14), (6, -13, -18), (22, 6, 3)), 0xc6, 0x282a3, 0,
    0x2d201dc95df8dc054cf4fa9aeac55a262a069⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1444 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14, 18, -3)), 0x93, 0x2205d, 0, 0x1f9935d5b9d1155893a63a9598016147a1439b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1445 : MoveTable := (.node moves8Part1443 moves8Part1444)
/-- Generated certificate helper. -/
noncomputable def moves8Part1446 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (-18, -6, -13)), 0xb4, 0x2074a, 0,
    0x195a49716b896c23a92eb6f80447ca8c39dc1c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1447 : MoveTable := (.leaf (⟨1, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0, 0x2de5c1823dd2a761ad9c59659669c6aa19528⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1448 : MoveTable := (.node moves8Part1446 moves8Part1447)
/-- Generated certificate helper. -/
noncomputable def moves8Part1449 : MoveTable := (.node moves8Part1445 moves8Part1448)
/-- Generated certificate helper. -/
noncomputable def moves8Part1450 : MoveTable := (.node moves8Part1442 moves8Part1449)
/-- Generated certificate helper. -/
noncomputable def moves8Part1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1453 : MoveTable := (.node moves8Part1451 moves8Part1452)
/-- Generated certificate helper. -/
noncomputable def moves8Part1454 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1456 : MoveTable := (.node moves8Part1454 moves8Part1455)
/-- Generated certificate helper. -/
noncomputable def moves8Part1457 : MoveTable := (.node moves8Part1453 moves8Part1456)
/-- Generated certificate helper. -/
noncomputable def moves8Part1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1460 : MoveTable := (.node moves8Part1458 moves8Part1459)
/-- Generated certificate helper. -/
noncomputable def moves8Part1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1463 : MoveTable := (.node moves8Part1461 moves8Part1462)
/-- Generated certificate helper. -/
noncomputable def moves8Part1464 : MoveTable := (.node moves8Part1460 moves8Part1463)
/-- Generated certificate helper. -/
noncomputable def moves8Part1465 : MoveTable := (.node moves8Part1457 moves8Part1464)
/-- Generated certificate helper. -/
noncomputable def moves8Part1466 : MoveTable := (.node moves8Part1450 moves8Part1465)
/-- Generated certificate helper. -/
noncomputable def moves8Part1467 : MoveTable := (.node moves8Part1435 moves8Part1466)
/-- Generated certificate helper. -/
noncomputable def moves8Part1468 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1469 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0),
    ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x75d75129e63c813244b60a06d65209,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1470 : MoveTable := (.node moves8Part1468 moves8Part1469)
/-- Generated certificate helper. -/
noncomputable def moves8Part1471 : MoveTable := (.leaf (⟨5, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x33d42aaeee98247b16244c28c68d01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1472 : MoveTable := (.leaf (⟨5, 2, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (20, 21, 0)), 0x78, 0x2c2c2, 0x8ae657b526b4064954e165d481500e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1473 : MoveTable := (.node moves8Part1471 moves8Part1472)
/-- Generated certificate helper. -/
noncomputable def moves8Part1474 : MoveTable := (.node moves8Part1470 moves8Part1473)
/-- Generated certificate helper. -/
noncomputable def moves8Part1475 : MoveTable := (.leaf (⟨5, 6, (19, 0, 0), ((-3, -24, -16), (-16,
    -12, 21), (-24, 11, -12)), 0x9c, 0xb544,
    0x346824c0a37c82dbcd68500f5231d6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1476 : MoveTable := (.leaf (⟨11, 6, (10, 0, 0), ((3, 24, -16), (16,
    12,
    21), (24, -11, -12)), 0x63, 0x1942c, 0x7588c3d5405a2f30b5f228d30a08d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1477 : MoveTable := (.node moves8Part1475 moves8Part1476)
/-- Generated certificate helper. -/
noncomputable def moves8Part1478 : MoveTable := (.leaf (⟨5, 4, (19, 0, 0), ((-3, -16, -24), (-24,
    -12, 11), (-16, 21, -12)), 0x78, 0x108e9,
    0x5809553ad27858249e682de23851a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1479 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (-24, -12, -11)), 0xb4, 0x13948, 0x78a70a9cd4ba564685c59450c05943, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1480 : MoveTable := (.node moves8Part1478 moves8Part1479)
/-- Generated certificate helper. -/
noncomputable def moves8Part1481 : MoveTable := (.node moves8Part1477 moves8Part1480)
/-- Generated certificate helper. -/
noncomputable def moves8Part1482 : MoveTable := (.node moves8Part1474 moves8Part1481)
/-- Generated certificate helper. -/
noncomputable def moves8Part1483 : MoveTable := (.leaf (⟨11, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0xb9471a40cd3a5130bc4c02ea472a56, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1484 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 16, 24), (-16,
    -21,
    12), (24, -12, 11)), 0x4b, 0x1a14c, 0x8c988b006a0b4ae4dc8b13e133d686, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1485 : MoveTable := (.node moves8Part1483 moves8Part1484)
/-- Generated certificate helper. -/
noncomputable def moves8Part1486 : MoveTable := (.leaf (⟨7,
    7, (10, 0, 0), ((3, -24, 16), (16, -12, -21), (-24, -11, -12)), 0x9c, 0x1ab01,
    0xb307154808285cd225773c28233eb3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1487 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 24, 16), (-16,
    12,
    -21), (24, 11, -12)), 0x63, 0x13a21, 0xacccfa08f05dc89734a1021521c6cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1488 : MoveTable := (.node moves8Part1486 moves8Part1487)
/-- Generated certificate helper. -/
noncomputable def moves8Part1489 : MoveTable := (.node moves8Part1485 moves8Part1488)
/-- Generated certificate helper. -/
noncomputable def moves8Part1490 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (12, 16, -21)), 0x27, 0x1422b,
    0x408b49bef619935838e05922c0c9aa, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1491 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16,
    -21), (-24, -3, 16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1492 : MoveTable := (.node moves8Part1490 moves8Part1491)
/-- Generated certificate helper. -/
noncomputable def moves8Part1493 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x931446ac31038f0a99237d2c2ba265, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1494 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, 12, -24), (-12,
    21,
    16), (24, 16, -3)), 0xd8, 0x1c445, 0xb9a89905d059ec224c6c2d5ea4022d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1495 : MoveTable := (.node moves8Part1493 moves8Part1494)
/-- Generated certificate helper. -/
noncomputable def moves8Part1496 : MoveTable := (.node moves8Part1492 moves8Part1495)
/-- Generated certificate helper. -/
noncomputable def moves8Part1497 : MoveTable := (.node moves8Part1489 moves8Part1496)
/-- Generated certificate helper. -/
noncomputable def moves8Part1498 : MoveTable := (.node moves8Part1482 moves8Part1497)
/-- Generated certificate helper. -/
noncomputable def moves8Part1499 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, 12, -24), (-12,
    -21, -16), (-24, 16, -3)),
    0x8d, 0x58ca, 0xae03616e699ece4c8554022d7a894, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1500 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -12,
    -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x8856d2299281dc01a4d52cd1715a8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1501 : MoveTable := (.node moves8Part1499 moves8Part1500)
/-- Generated certificate helper. -/
noncomputable def moves8Part1502 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16, 21), (24, -3, 16)), 0xe4,
    0x232a8, 0x29b58950f64c6411ecb0a60675e54, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1503 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (-12, 16, -21)), 0xd8, 0x14741, 0xb5df3a1448aa4c301dd0536416448b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1504 : MoveTable := (.node moves8Part1502 moves8Part1503)
/-- Generated certificate helper. -/
noncomputable def moves8Part1505 : MoveTable := (.node moves8Part1501 moves8Part1504)
/-- Generated certificate helper. -/
noncomputable def moves8Part1506 : MoveTable := (.leaf (⟨7, 24, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (16, 3, 24)), 0xd2,
    0x2b460, 0x45cd521ca91ac20a3e626c99674550, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1507 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21, 16, -12),
    (-16, -3, 24), (-12, -24, -11)), 0x1e, 0x15119, 0x5d1f27559681aed110090a0e32c553, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1508 : MoveTable := (.node moves8Part1506 moves8Part1507)
/-- Generated certificate helper. -/
noncomputable def moves8Part1509 : MoveTable := (.leaf (⟨7, 24, (11, 0, 0), ((-21, 12, 16), (-12,
    11, -24), (16, 24, 3)), 0xc6, 0x1d284,
    0x8da12535cc13e7402c233d5372a086, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1510 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, -12, 16), (12,
    -11,
    -24), (-16, -24, 3)), 0x39, 0x2b214, 0x218a84dcf508c0b9d04f7314d84a36, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1511 : MoveTable := (.node moves8Part1509 moves8Part1510)
/-- Generated certificate helper. -/
noncomputable def moves8Part1512 : MoveTable := (.node moves8Part1508 moves8Part1511)
/-- Generated certificate helper. -/
noncomputable def moves8Part1513 : MoveTable := (.node moves8Part1505 moves8Part1512)
/-- Generated certificate helper. -/
noncomputable def moves8Part1514 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21, -12, 16), (-16,
    24, -3), (-12, -11, -24)), 0x36,
    0x2a80b, 0x88e68504a74900269af0acad462dcf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1515 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 12, 16),
    (16, -24, -3), (12, 11, -24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1516 : MoveTable := (.node moves8Part1514 moves8Part1515)
/-- Generated certificate helper. -/
noncomputable def moves8Part1517 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d, 0x1d062,
    0x936cc8ba0a7d05358c01ba2a639125, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1518 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 16, 12), (16,
    -3,
    -24), (12, -24, 11)), 0xe1, 0x2a318, 0x404678966a20920341b7a2e4fabacc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1519 : MoveTable := (.node moves8Part1517 moves8Part1518)
/-- Generated certificate helper. -/
noncomputable def moves8Part1520 : MoveTable := (.node moves8Part1516 moves8Part1519)
/-- Generated certificate helper. -/
noncomputable def moves8Part1521 : MoveTable := (.leaf (⟨4, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    20), (0, 20, -21)), 0xd8, 0x2508b,
    0x231a7039e38cab611825a291782d33, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1522 : MoveTable := (.leaf (⟨4, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, -21, 20)), 0xe4, 0x2c419, 0x5de6a4d20829822b4ab171c6c7900d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1523 : MoveTable := (.node moves8Part1521 moves8Part1522)
/-- Generated certificate helper. -/
noncomputable def moves8Part1524 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1526 : MoveTable := (.node moves8Part1524 moves8Part1525)
/-- Generated certificate helper. -/
noncomputable def moves8Part1527 : MoveTable := (.node moves8Part1523 moves8Part1526)
/-- Generated certificate helper. -/
noncomputable def moves8Part1528 : MoveTable := (.node moves8Part1520 moves8Part1527)
/-- Generated certificate helper. -/
noncomputable def moves8Part1529 : MoveTable := (.node moves8Part1513 moves8Part1528)
/-- Generated certificate helper. -/
noncomputable def moves8Part1530 : MoveTable := (.node moves8Part1498 moves8Part1529)
/-- Generated certificate helper. -/
noncomputable def moves8Part1531 : MoveTable := (.node moves8Part1467 moves8Part1530)
/-- Generated certificate helper. -/
noncomputable def moves8Part1532 : MoveTable := (.node moves8Part1404 moves8Part1531)
/-- Generated certificate helper. -/
noncomputable def moves8Part1533 : MoveTable := (.node moves8Part1277 moves8Part1532)
/-- Generated certificate helper. -/
noncomputable def moves8Part1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x8b4ab386e073ec6a208a9b2a910e50, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1535 : MoveTable := (.leaf (⟨5, 2,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115,
    0xb50c08a20e3aeeaa95ed990620a64c, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1536 : MoveTable := (.node moves8Part1534 moves8Part1535)
/-- Generated certificate helper. -/
noncomputable def moves8Part1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2,
    0x64d3518a12451447b8d66c56509c17, 0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1538 : MoveTable := (.leaf (⟨5, 2,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (2, 1, -2)), 0, 0xbb10,
    0x24c43485922d5af59d57a5806445d0, 0x37657113eb1d196615a02e2d17033982b491af⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1539 : MoveTable := (.node moves8Part1537 moves8Part1538)
/-- Generated certificate helper. -/
noncomputable def moves8Part1540 : MoveTable := (.node moves8Part1536 moves8Part1539)
/-- Generated certificate helper. -/
noncomputable def moves8Part1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1542 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1543 : MoveTable := (.node moves8Part1541 moves8Part1542)
/-- Generated certificate helper. -/
noncomputable def moves8Part1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1546 : MoveTable := (.node moves8Part1544 moves8Part1545)
/-- Generated certificate helper. -/
noncomputable def moves8Part1547 : MoveTable := (.node moves8Part1543 moves8Part1546)
/-- Generated certificate helper. -/
noncomputable def moves8Part1548 : MoveTable := (.node moves8Part1540 moves8Part1547)
/-- Generated certificate helper. -/
noncomputable def moves8Part1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1551 : MoveTable := (.node moves8Part1549 moves8Part1550)
/-- Generated certificate helper. -/
noncomputable def moves8Part1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1554 : MoveTable := (.node moves8Part1552 moves8Part1553)
/-- Generated certificate helper. -/
noncomputable def moves8Part1555 : MoveTable := (.node moves8Part1551 moves8Part1554)
/-- Generated certificate helper. -/
noncomputable def moves8Part1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1557 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1558 : MoveTable := (.node moves8Part1556 moves8Part1557)
/-- Generated certificate helper. -/
noncomputable def moves8Part1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1561 : MoveTable := (.node moves8Part1559 moves8Part1560)
/-- Generated certificate helper. -/
noncomputable def moves8Part1562 : MoveTable := (.node moves8Part1558 moves8Part1561)
/-- Generated certificate helper. -/
noncomputable def moves8Part1563 : MoveTable := (.node moves8Part1555 moves8Part1562)
/-- Generated certificate helper. -/
noncomputable def moves8Part1564 : MoveTable := (.node moves8Part1548 moves8Part1563)
/-- Generated certificate helper. -/
noncomputable def moves8Part1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1567 : MoveTable := (.node moves8Part1565 moves8Part1566)
/-- Generated certificate helper. -/
noncomputable def moves8Part1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1570 : MoveTable := (.node moves8Part1568 moves8Part1569)
/-- Generated certificate helper. -/
noncomputable def moves8Part1571 : MoveTable := (.node moves8Part1567 moves8Part1570)
/-- Generated certificate helper. -/
noncomputable def moves8Part1572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1573 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1574 : MoveTable := (.node moves8Part1572 moves8Part1573)
/-- Generated certificate helper. -/
noncomputable def moves8Part1575 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1577 : MoveTable := (.node moves8Part1575 moves8Part1576)
/-- Generated certificate helper. -/
noncomputable def moves8Part1578 : MoveTable := (.node moves8Part1574 moves8Part1577)
/-- Generated certificate helper. -/
noncomputable def moves8Part1579 : MoveTable := (.node moves8Part1571 moves8Part1578)
/-- Generated certificate helper. -/
noncomputable def moves8Part1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1582 : MoveTable := (.node moves8Part1580 moves8Part1581)
/-- Generated certificate helper. -/
noncomputable def moves8Part1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1585 : MoveTable := (.node moves8Part1583 moves8Part1584)
/-- Generated certificate helper. -/
noncomputable def moves8Part1586 : MoveTable := (.node moves8Part1582 moves8Part1585)
/-- Generated certificate helper. -/
noncomputable def moves8Part1587 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1588 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1589 : MoveTable := (.node moves8Part1587 moves8Part1588)
/-- Generated certificate helper. -/
noncomputable def moves8Part1590 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1592 : MoveTable := (.node moves8Part1590 moves8Part1591)
/-- Generated certificate helper. -/
noncomputable def moves8Part1593 : MoveTable := (.node moves8Part1589 moves8Part1592)
/-- Generated certificate helper. -/
noncomputable def moves8Part1594 : MoveTable := (.node moves8Part1586 moves8Part1593)
/-- Generated certificate helper. -/
noncomputable def moves8Part1595 : MoveTable := (.node moves8Part1579 moves8Part1594)
/-- Generated certificate helper. -/
noncomputable def moves8Part1596 : MoveTable := (.node moves8Part1564 moves8Part1595)
/-- Generated certificate helper. -/
noncomputable def moves8Part1597 : MoveTable := (.leaf (⟨9, 2, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0xa98ec1a28b141e0546612ba4db2497,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0, -3)), 0x93, 0, 0x4b6ee216d20c66a041e243166a5467,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1599 : MoveTable := (.node moves8Part1597 moves8Part1598)
/-- Generated certificate helper. -/
noncomputable def moves8Part1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0,
    -5, 0), (4, 0, 3)), 0x93, 0, 0x202724056f614f7a24d68d4628354e,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0x715b24dae48a8338080f3558740d74,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1602 : MoveTable := (.node moves8Part1600 moves8Part1601)
/-- Generated certificate helper. -/
noncomputable def moves8Part1603 : MoveTable := (.node moves8Part1599 moves8Part1602)
/-- Generated certificate helper. -/
noncomputable def moves8Part1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x339e22b1a14254b390609d63785a54,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0xacef1b429221c034a16a7184f6142d,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1606 : MoveTable := (.node moves8Part1604 moves8Part1605)
/-- Generated certificate helper. -/
noncomputable def moves8Part1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1609 : MoveTable := (.node moves8Part1607 moves8Part1608)
/-- Generated certificate helper. -/
noncomputable def moves8Part1610 : MoveTable := (.node moves8Part1606 moves8Part1609)
/-- Generated certificate helper. -/
noncomputable def moves8Part1611 : MoveTable := (.node moves8Part1603 moves8Part1610)
/-- Generated certificate helper. -/
noncomputable def moves8Part1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1614 : MoveTable := (.node moves8Part1612 moves8Part1613)
/-- Generated certificate helper. -/
noncomputable def moves8Part1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1617 : MoveTable := (.node moves8Part1615 moves8Part1616)
/-- Generated certificate helper. -/
noncomputable def moves8Part1618 : MoveTable := (.node moves8Part1614 moves8Part1617)
/-- Generated certificate helper. -/
noncomputable def moves8Part1619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1621 : MoveTable := (.node moves8Part1619 moves8Part1620)
/-- Generated certificate helper. -/
noncomputable def moves8Part1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1624 : MoveTable := (.node moves8Part1622 moves8Part1623)
/-- Generated certificate helper. -/
noncomputable def moves8Part1625 : MoveTable := (.node moves8Part1621 moves8Part1624)
/-- Generated certificate helper. -/
noncomputable def moves8Part1626 : MoveTable := (.node moves8Part1618 moves8Part1625)
/-- Generated certificate helper. -/
noncomputable def moves8Part1627 : MoveTable := (.node moves8Part1611 moves8Part1626)
/-- Generated certificate helper. -/
noncomputable def moves8Part1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1630 : MoveTable := (.node moves8Part1628 moves8Part1629)
/-- Generated certificate helper. -/
noncomputable def moves8Part1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1633 : MoveTable := (.node moves8Part1631 moves8Part1632)
/-- Generated certificate helper. -/
noncomputable def moves8Part1634 : MoveTable := (.node moves8Part1630 moves8Part1633)
/-- Generated certificate helper. -/
noncomputable def moves8Part1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1636 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1637 : MoveTable := (.node moves8Part1635 moves8Part1636)
/-- Generated certificate helper. -/
noncomputable def moves8Part1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1640 : MoveTable := (.node moves8Part1638 moves8Part1639)
/-- Generated certificate helper. -/
noncomputable def moves8Part1641 : MoveTable := (.node moves8Part1637 moves8Part1640)
/-- Generated certificate helper. -/
noncomputable def moves8Part1642 : MoveTable := (.node moves8Part1634 moves8Part1641)
/-- Generated certificate helper. -/
noncomputable def moves8Part1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1645 : MoveTable := (.node moves8Part1643 moves8Part1644)
/-- Generated certificate helper. -/
noncomputable def moves8Part1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1648 : MoveTable := (.node moves8Part1646 moves8Part1647)
/-- Generated certificate helper. -/
noncomputable def moves8Part1649 : MoveTable := (.node moves8Part1645 moves8Part1648)
/-- Generated certificate helper. -/
noncomputable def moves8Part1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1651 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1652 : MoveTable := (.node moves8Part1650 moves8Part1651)
/-- Generated certificate helper. -/
noncomputable def moves8Part1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1655 : MoveTable := (.node moves8Part1653 moves8Part1654)
/-- Generated certificate helper. -/
noncomputable def moves8Part1656 : MoveTable := (.node moves8Part1652 moves8Part1655)
/-- Generated certificate helper. -/
noncomputable def moves8Part1657 : MoveTable := (.node moves8Part1649 moves8Part1656)
/-- Generated certificate helper. -/
noncomputable def moves8Part1658 : MoveTable := (.node moves8Part1642 moves8Part1657)
/-- Generated certificate helper. -/
noncomputable def moves8Part1659 : MoveTable := (.node moves8Part1627 moves8Part1658)
/-- Generated certificate helper. -/
noncomputable def moves8Part1660 : MoveTable := (.node moves8Part1596 moves8Part1659)
/-- Generated certificate helper. -/
noncomputable def moves8Part1661 : MoveTable := (.leaf (⟨7, 20, (8,
    0, 0), ((3, -22, -6), (-18, -6, 13), (14, -3, 18)), 0xd2, 0xd423, 0,
    0x30e7da69642862d57cba259035433ec448875d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1662 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, -14, 18), (-6,
    -18, -13), (22, -3, -6)), 0xd2, 0x4ad1, 0, 0x182b77207166fe577136b01bb4ea849741a089⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1663 : MoveTable := (.node moves8Part1661 moves8Part1662)
/-- Generated certificate helper. -/
noncomputable def moves8Part1664 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (6, -13, 18)), 0x9c, 0xd702, 0,
    0x1c30a392a476c9df00ed7243be16d254d30965⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1665 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, 6, -22), (14,
    18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0, 0x37283f0c56a65a1e26ad97c2240143ae21f5b9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1666 : MoveTable := (.node moves8Part1664 moves8Part1665)
/-- Generated certificate helper. -/
noncomputable def moves8Part1667 : MoveTable := (.node moves8Part1663 moves8Part1666)
/-- Generated certificate helper. -/
noncomputable def moves8Part1668 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)), 0x9c, 0x4ad1, 0,
    0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1669 : MoveTable := (.leaf (⟨2, 3, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (22, -6, 3)), 0x39, 0x466a, 0, 0x182766767f4a036f1c0d75181d77a364a42464⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1670 : MoveTable := (.node moves8Part1668 moves8Part1669)
/-- Generated certificate helper. -/
noncomputable def moves8Part1671 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (-22, -3, -6)), 0x78, 0x1c445, 0,
    0x261831511dbb915ea97535cd91af2a25832ce0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1672 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3, -18)), 0x2d, 0xc15a, 0, 0x2d0469d23b711bb0d9e976b50aa901263e502f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1673 : MoveTable := (.node moves8Part1671 moves8Part1672)
/-- Generated certificate helper. -/
noncomputable def moves8Part1674 : MoveTable := (.node moves8Part1670 moves8Part1673)
/-- Generated certificate helper. -/
noncomputable def moves8Part1675 : MoveTable := (.node moves8Part1667 moves8Part1674)
/-- Generated certificate helper. -/
noncomputable def moves8Part1676 : MoveTable := (.leaf (⟨1, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)), 0x4e,
    0x2a0e1, 0, 0x283e85115b12fcc0bb6dc449b8e6b68185565c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1677 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, -6,
    18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1678 : MoveTable := (.node moves8Part1676 moves8Part1677)
/-- Generated certificate helper. -/
noncomputable def moves8Part1679 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1680 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558, 0,
    0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1681 : MoveTable := (.node moves8Part1679 moves8Part1680)
/-- Generated certificate helper. -/
noncomputable def moves8Part1682 : MoveTable := (.node moves8Part1678 moves8Part1681)
/-- Generated certificate helper. -/
noncomputable def moves8Part1683 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13,
    6, 18), (-6, 22, -3), (-18, -3, 14)), 0xb1, 0x4ad1, 0,
    0x398b1a3270caad932051e7c2f5313b6587517⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1684 : MoveTable := (.leaf (⟨1, 11, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (-6, -3, -22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1685 : MoveTable := (.node moves8Part1683 moves8Part1684)
/-- Generated certificate helper. -/
noncomputable def moves8Part1686 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (-6, 3, 22)), 0x4e, 0xc15a, 0,
    0x75172096a9c88e344b30a17c8e6ddf205ce9d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1687 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0, 0x1b393a6141d354ac17ae98465838dd35d178d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1688 : MoveTable := (.node moves8Part1686 moves8Part1687)
/-- Generated certificate helper. -/
noncomputable def moves8Part1689 : MoveTable := (.node moves8Part1685 moves8Part1688)
/-- Generated certificate helper. -/
noncomputable def moves8Part1690 : MoveTable := (.node moves8Part1682 moves8Part1689)
/-- Generated certificate helper. -/
noncomputable def moves8Part1691 : MoveTable := (.node moves8Part1675 moves8Part1690)
/-- Generated certificate helper. -/
noncomputable def moves8Part1692 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)),
    0x2d, 0x202d5, 0, 0x4c9bdc5c82ddc04dadc7955d2123aaed4a083⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1693 : MoveTable := (.leaf (⟨7, 20, (8, 0, 0), ((3,
    22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1694 : MoveTable := (.node moves8Part1692 moves8Part1693)
/-- Generated certificate helper. -/
noncomputable def moves8Part1695 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, -6,
    -22), (14, -18, 3), (18, 13, -6)), 0xc9, 0x2b881, 0,
    0x25b9955ac320f5f2b689a87b890e00489cf5a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1696 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3), (6, 13, 18)), 0xc9, 0x29503, 0, 0x6edb291e4828c93b5c027753749858ef28966⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1697 : MoveTable := (.node moves8Part1695 moves8Part1696)
/-- Generated certificate helper. -/
noncomputable def moves8Part1698 : MoveTable := (.node moves8Part1694 moves8Part1697)
/-- Generated certificate helper. -/
noncomputable def moves8Part1699 : MoveTable := (.leaf (⟨2, 18, (8, 0, 0), ((3, -18, 14), (6, -13,
    -18), (22, 6, 3)), 0x39, 0x2b460, 0,
    0x5258e3c6e217a3c3bb7515613532e5c951c06⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1700 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, 6, 22), (-14,
    -18,
    3), (18, -13, 6)), 0xc9, 0x202d5, 0, 0x1958ba56a116d4e90fc6fa53a8238185904f97⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1701 : MoveTable := (.node moves8Part1699 moves8Part1700)
/-- Generated certificate helper. -/
noncomputable def moves8Part1702 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (14, -3, -18)), 0xd2, 0x21558, 0,
    0x216c44ed7491adafa5366ec98c04aa5427d03c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1703 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42, 0, 0x33ee4765460cd71d4aa457960a86bf6402ce6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1704 : MoveTable := (.node moves8Part1702 moves8Part1703)
/-- Generated certificate helper. -/
noncomputable def moves8Part1705 : MoveTable := (.node moves8Part1701 moves8Part1704)
/-- Generated certificate helper. -/
noncomputable def moves8Part1706 : MoveTable := (.node moves8Part1698 moves8Part1705)
/-- Generated certificate helper. -/
noncomputable def moves8Part1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1709 : MoveTable := (.node moves8Part1707 moves8Part1708)
/-- Generated certificate helper. -/
noncomputable def moves8Part1710 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1712 : MoveTable := (.node moves8Part1710 moves8Part1711)
/-- Generated certificate helper. -/
noncomputable def moves8Part1713 : MoveTable := (.node moves8Part1709 moves8Part1712)
/-- Generated certificate helper. -/
noncomputable def moves8Part1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1716 : MoveTable := (.node moves8Part1714 moves8Part1715)
/-- Generated certificate helper. -/
noncomputable def moves8Part1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1719 : MoveTable := (.node moves8Part1717 moves8Part1718)
/-- Generated certificate helper. -/
noncomputable def moves8Part1720 : MoveTable := (.node moves8Part1716 moves8Part1719)
/-- Generated certificate helper. -/
noncomputable def moves8Part1721 : MoveTable := (.node moves8Part1713 moves8Part1720)
/-- Generated certificate helper. -/
noncomputable def moves8Part1722 : MoveTable := (.node moves8Part1706 moves8Part1721)
/-- Generated certificate helper. -/
noncomputable def moves8Part1723 : MoveTable := (.node moves8Part1691 moves8Part1722)
/-- Generated certificate helper. -/
noncomputable def moves8Part1724 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29),
    (-20, 21, 0)), 0xd2, 0x2c2c2, 0xa9cc15116192f13025569e655a60f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1725 : MoveTable := (.leaf (⟨8, 1, (18, 0, 0),
    ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x495e783573a8246892e3a32ca4044e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1726 : MoveTable := (.node moves8Part1724 moves8Part1725)
/-- Generated certificate helper. -/
noncomputable def moves8Part1727 : MoveTable := (.leaf (⟨6, 2, (18, 0, 0), ((21, 0, -20), (0, -29,
    0), (-20, 0, -21)), 0x6c,
    0x25650, 0xa21d70304a0d4f224076694cb4c5f3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1728 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (-20, -21, 0)), 0x2d, 0x254c1, 0x3b4b34adf001ab220e375058ea0ac8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1729 : MoveTable := (.node moves8Part1727 moves8Part1728)
/-- Generated certificate helper. -/
noncomputable def moves8Part1730 : MoveTable := (.node moves8Part1726 moves8Part1729)
/-- Generated certificate helper. -/
noncomputable def moves8Part1731 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, 24, 16), (24, -11,
    12), (-16, -12, 21)), 0x39, 0x1754,
    0x156015ccc7744afa5d4940c9603592, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1732 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12,
    21), (-24, 11, 12)), 0xc9, 0x14e5, 0x59ea9b11f1734c282143a49812cee0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1733 : MoveTable := (.node moves8Part1731 moves8Part1732)
/-- Generated certificate helper. -/
noncomputable def moves8Part1734 : MoveTable := (.leaf (⟨1,
    5, (10, 0, 0), ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2,
    0x6da43620044dd547c4ae984f530970, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1735 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (24, 12, 11)), 0xe1, 0xbb10, 0x4d0a61c6020bdb25dd1321dcab0195, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1736 : MoveTable := (.node moves8Part1734 moves8Part1735)
/-- Generated certificate helper. -/
noncomputable def moves8Part1737 : MoveTable := (.node moves8Part1733 moves8Part1736)
/-- Generated certificate helper. -/
noncomputable def moves8Part1738 : MoveTable := (.node moves8Part1730 moves8Part1737)
/-- Generated certificate helper. -/
noncomputable def moves8Part1739 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (-16, -21, -12)), 0xd2,
    0x14e5, 0xcea711a0b8bdc5ba68ab347243080, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1740 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x3914e05aacbae687864da24c588c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1741 : MoveTable := (.node moves8Part1739 moves8Part1740)
/-- Generated certificate helper. -/
noncomputable def moves8Part1742 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, -24, 16), (24, 11,
    12), (-16, 12, 21)), 0x93, 0x8953,
    0x1a2c46824cbd12a8b9e5a88309ace6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1743 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1744 : MoveTable := (.node moves8Part1742 moves8Part1743)
/-- Generated certificate helper. -/
noncomputable def moves8Part1745 : MoveTable := (.node moves8Part1741 moves8Part1744)
/-- Generated certificate helper. -/
noncomputable def moves8Part1746 : MoveTable := (.leaf (⟨6, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)), 0x72, 0xd423,
    0x752622a420ac1e3322366c8eab916c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1747 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, 24, -12), (-24,
    -3,
    16), (12, 16, 21)), 0xd8, 0x29503, 0x5b2e43a9b28d8c878eb0080a9989d4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1748 : MoveTable := (.node moves8Part1746 moves8Part1747)
/-- Generated certificate helper. -/
noncomputable def moves8Part1749 : MoveTable := (.leaf (⟨10,
    17, (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (-24, -16, -3)), 0x27, 0x2b214,
    0x3add64b263aaa45051b14189713c30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1750 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, -12, 24), (24,
    16,
    -3), (-12, 21, 16)), 0x1b, 0xd0d4, 0x2cc2e051227d47089ac8b9d6d6488a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1751 : MoveTable := (.node moves8Part1749 moves8Part1750)
/-- Generated certificate helper. -/
noncomputable def moves8Part1752 : MoveTable := (.node moves8Part1748 moves8Part1751)
/-- Generated certificate helper. -/
noncomputable def moves8Part1753 : MoveTable := (.node moves8Part1745 moves8Part1752)
/-- Generated certificate helper. -/
noncomputable def moves8Part1754 : MoveTable := (.node moves8Part1738 moves8Part1753)
/-- Generated certificate helper. -/
noncomputable def moves8Part1755 : MoveTable := (.leaf (⟨10, 17, (21, 0, 0), ((-11, -12, 24),
    (-12, -21, -16), (-24, 16, -3)),
    0x72, 0x1d811, 0x322e478a01a022d554b259ece62473, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1756 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, 12,
    24), (24, -16, -3), (-12, -21, 16)), 0xb1, 0x298d0, 0x3ddab9314434516abe03995c1a0049, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1757 : MoveTable := (.node moves8Part1755 moves8Part1756)
/-- Generated certificate helper. -/
noncomputable def moves8Part1758 : MoveTable := (.leaf (⟨6, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d,
    0x210ea, 0x1a1f6a992e6dce00924a2ae6265230, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1759 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (12, -16, 21)), 0x8d, 0xd702, 0x52514e8e1be15b450662c9751e4d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1760 : MoveTable := (.node moves8Part1758 moves8Part1759)
/-- Generated certificate helper. -/
noncomputable def moves8Part1761 : MoveTable := (.node moves8Part1757 moves8Part1760)
/-- Generated certificate helper. -/
noncomputable def moves8Part1762 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (16, 3, 24)), 0x87,
    0x232a8, 0x706039466fab6f6124b45914041d86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1763 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, 16, -12),
    (12, 24, 11), (16, 3, -24)), 0xd2, 0x454b, 0x7856049d0314caa8464ea32b6b91a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1764 : MoveTable := (.node moves8Part1762 moves8Part1763)
/-- Generated certificate helper. -/
noncomputable def moves8Part1765 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (-12, 11, -24)), 0x36, 0xc615,
    0x20c406a92882cc193e96a9dc5bb233, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1766 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (-12, 11, 24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1767 : MoveTable := (.node moves8Part1765 moves8Part1766)
/-- Generated certificate helper. -/
noncomputable def moves8Part1768 : MoveTable := (.node moves8Part1764 moves8Part1767)
/-- Generated certificate helper. -/
noncomputable def moves8Part1769 : MoveTable := (.node moves8Part1761 moves8Part1768)
/-- Generated certificate helper. -/
noncomputable def moves8Part1770 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12, -11, -24)), 0x63,
    0x21a13, 0x3d4ae65e717cad45c0261900253509, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1771 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21, 12, 16),
    (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x6b1e88ce5585dc13954310126a2ec4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1772 : MoveTable := (.node moves8Part1770 moves8Part1771)
/-- Generated certificate helper. -/
noncomputable def moves8Part1773 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (16, -3, 24)), 0x78, 0x1c0a9,
    0x22c0a3a0cc48a856d6d70b8708c9f3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1774 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, -16, -12),
    (12,
    -24, 11), (16, -3, -24)), 0x2d, 0x2074a, 0x652d525ccd8c1d2989450bc0b3a468, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1775 : MoveTable := (.node moves8Part1773 moves8Part1774)
/-- Generated certificate helper. -/
noncomputable def moves8Part1776 : MoveTable := (.node moves8Part1772 moves8Part1775)
/-- Generated certificate helper. -/
noncomputable def moves8Part1777 : MoveTable := (.leaf (⟨7, 29, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, -21, -20)), 0x1b, 0x2c419,
    0x8a15592576200e384e970b58513dc6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1778 : MoveTable := (.leaf (⟨7, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, 21, -20)), 0xb1, 0x2521a, 0x684ac788ce9c2f401067446aa4cacb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1779 : MoveTable := (.node moves8Part1777 moves8Part1778)
/-- Generated certificate helper. -/
noncomputable def moves8Part1780 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1782 : MoveTable := (.node moves8Part1780 moves8Part1781)
/-- Generated certificate helper. -/
noncomputable def moves8Part1783 : MoveTable := (.node moves8Part1779 moves8Part1782)
/-- Generated certificate helper. -/
noncomputable def moves8Part1784 : MoveTable := (.node moves8Part1776 moves8Part1783)
/-- Generated certificate helper. -/
noncomputable def moves8Part1785 : MoveTable := (.node moves8Part1769 moves8Part1784)
/-- Generated certificate helper. -/
noncomputable def moves8Part1786 : MoveTable := (.node moves8Part1754 moves8Part1785)
/-- Generated certificate helper. -/
noncomputable def moves8Part1787 : MoveTable := (.node moves8Part1723 moves8Part1786)
/-- Generated certificate helper. -/
noncomputable def moves8Part1788 : MoveTable := (.node moves8Part1660 moves8Part1787)
/-- Generated certificate helper. -/
noncomputable def moves8Part1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x8b4ab386e073ec6a208a9b2a910e50, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1790 : MoveTable := (.leaf (⟨10, 0,
    (2, 0, 0), ((-1, 2, -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x396f10342bb38cf251481565383069,
    0x31583f923349dc8b4376d9709528b028b8aa67⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1791 : MoveTable := (.node moves8Part1789 moves8Part1790)
/-- Generated certificate helper. -/
noncomputable def moves8Part1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x4898494c23695f552ee7401d485a26,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x916957dd4498d696c581102d071d06,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1794 : MoveTable := (.node moves8Part1792 moves8Part1793)
/-- Generated certificate helper. -/
noncomputable def moves8Part1795 : MoveTable := (.node moves8Part1791 moves8Part1794)
/-- Generated certificate helper. -/
noncomputable def moves8Part1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1798 : MoveTable := (.node moves8Part1796 moves8Part1797)
/-- Generated certificate helper. -/
noncomputable def moves8Part1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1801 : MoveTable := (.node moves8Part1799 moves8Part1800)
/-- Generated certificate helper. -/
noncomputable def moves8Part1802 : MoveTable := (.node moves8Part1798 moves8Part1801)
/-- Generated certificate helper. -/
noncomputable def moves8Part1803 : MoveTable := (.node moves8Part1795 moves8Part1802)
/-- Generated certificate helper. -/
noncomputable def moves8Part1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1806 : MoveTable := (.node moves8Part1804 moves8Part1805)
/-- Generated certificate helper. -/
noncomputable def moves8Part1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1809 : MoveTable := (.node moves8Part1807 moves8Part1808)
/-- Generated certificate helper. -/
noncomputable def moves8Part1810 : MoveTable := (.node moves8Part1806 moves8Part1809)
/-- Generated certificate helper. -/
noncomputable def moves8Part1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1813 : MoveTable := (.node moves8Part1811 moves8Part1812)
/-- Generated certificate helper. -/
noncomputable def moves8Part1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1816 : MoveTable := (.node moves8Part1814 moves8Part1815)
/-- Generated certificate helper. -/
noncomputable def moves8Part1817 : MoveTable := (.node moves8Part1813 moves8Part1816)
/-- Generated certificate helper. -/
noncomputable def moves8Part1818 : MoveTable := (.node moves8Part1810 moves8Part1817)
/-- Generated certificate helper. -/
noncomputable def moves8Part1819 : MoveTable := (.node moves8Part1803 moves8Part1818)
/-- Generated certificate helper. -/
noncomputable def moves8Part1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1822 : MoveTable := (.node moves8Part1820 moves8Part1821)
/-- Generated certificate helper. -/
noncomputable def moves8Part1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1824 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1825 : MoveTable := (.node moves8Part1823 moves8Part1824)
/-- Generated certificate helper. -/
noncomputable def moves8Part1826 : MoveTable := (.node moves8Part1822 moves8Part1825)
/-- Generated certificate helper. -/
noncomputable def moves8Part1827 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1829 : MoveTable := (.node moves8Part1827 moves8Part1828)
/-- Generated certificate helper. -/
noncomputable def moves8Part1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1832 : MoveTable := (.node moves8Part1830 moves8Part1831)
/-- Generated certificate helper. -/
noncomputable def moves8Part1833 : MoveTable := (.node moves8Part1829 moves8Part1832)
/-- Generated certificate helper. -/
noncomputable def moves8Part1834 : MoveTable := (.node moves8Part1826 moves8Part1833)
/-- Generated certificate helper. -/
noncomputable def moves8Part1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1837 : MoveTable := (.node moves8Part1835 moves8Part1836)
/-- Generated certificate helper. -/
noncomputable def moves8Part1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1840 : MoveTable := (.node moves8Part1838 moves8Part1839)
/-- Generated certificate helper. -/
noncomputable def moves8Part1841 : MoveTable := (.node moves8Part1837 moves8Part1840)
/-- Generated certificate helper. -/
noncomputable def moves8Part1842 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1844 : MoveTable := (.node moves8Part1842 moves8Part1843)
/-- Generated certificate helper. -/
noncomputable def moves8Part1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1847 : MoveTable := (.node moves8Part1845 moves8Part1846)
/-- Generated certificate helper. -/
noncomputable def moves8Part1848 : MoveTable := (.node moves8Part1844 moves8Part1847)
/-- Generated certificate helper. -/
noncomputable def moves8Part1849 : MoveTable := (.node moves8Part1841 moves8Part1848)
/-- Generated certificate helper. -/
noncomputable def moves8Part1850 : MoveTable := (.node moves8Part1834 moves8Part1849)
/-- Generated certificate helper. -/
noncomputable def moves8Part1851 : MoveTable := (.node moves8Part1819 moves8Part1850)
/-- Generated certificate helper. -/
noncomputable def moves8Part1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0x1c22aab84da193661cb79a08b03e41,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x53a0d18a3535a893dd855bd019c880,
    0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1854 : MoveTable := (.node moves8Part1852 moves8Part1853)
/-- Generated certificate helper. -/
noncomputable def moves8Part1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0xef14954e6989482c52ad8e19bd0c,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1856 : MoveTable := (.leaf (⟨10, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1857 : MoveTable := (.node moves8Part1855 moves8Part1856)
/-- Generated certificate helper. -/
noncomputable def moves8Part1858 : MoveTable := (.node moves8Part1854 moves8Part1857)
/-- Generated certificate helper. -/
noncomputable def moves8Part1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0xbad53a25106b1eeb56511100609c65,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x208c0384a3ada32635cf5de6a4d208,
    0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1861 : MoveTable := (.node moves8Part1859 moves8Part1860)
/-- Generated certificate helper. -/
noncomputable def moves8Part1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1864 : MoveTable := (.node moves8Part1862 moves8Part1863)
/-- Generated certificate helper. -/
noncomputable def moves8Part1865 : MoveTable := (.node moves8Part1861 moves8Part1864)
/-- Generated certificate helper. -/
noncomputable def moves8Part1866 : MoveTable := (.node moves8Part1858 moves8Part1865)
/-- Generated certificate helper. -/
noncomputable def moves8Part1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1869 : MoveTable := (.node moves8Part1867 moves8Part1868)
/-- Generated certificate helper. -/
noncomputable def moves8Part1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1872 : MoveTable := (.node moves8Part1870 moves8Part1871)
/-- Generated certificate helper. -/
noncomputable def moves8Part1873 : MoveTable := (.node moves8Part1869 moves8Part1872)
/-- Generated certificate helper. -/
noncomputable def moves8Part1874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1876 : MoveTable := (.node moves8Part1874 moves8Part1875)
/-- Generated certificate helper. -/
noncomputable def moves8Part1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1879 : MoveTable := (.node moves8Part1877 moves8Part1878)
/-- Generated certificate helper. -/
noncomputable def moves8Part1880 : MoveTable := (.node moves8Part1876 moves8Part1879)
/-- Generated certificate helper. -/
noncomputable def moves8Part1881 : MoveTable := (.node moves8Part1873 moves8Part1880)
/-- Generated certificate helper. -/
noncomputable def moves8Part1882 : MoveTable := (.node moves8Part1866 moves8Part1881)
/-- Generated certificate helper. -/
noncomputable def moves8Part1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1885 : MoveTable := (.node moves8Part1883 moves8Part1884)
/-- Generated certificate helper. -/
noncomputable def moves8Part1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1888 : MoveTable := (.node moves8Part1886 moves8Part1887)
/-- Generated certificate helper. -/
noncomputable def moves8Part1889 : MoveTable := (.node moves8Part1885 moves8Part1888)
/-- Generated certificate helper. -/
noncomputable def moves8Part1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1891 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1892 : MoveTable := (.node moves8Part1890 moves8Part1891)
/-- Generated certificate helper. -/
noncomputable def moves8Part1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1895 : MoveTable := (.node moves8Part1893 moves8Part1894)
/-- Generated certificate helper. -/
noncomputable def moves8Part1896 : MoveTable := (.node moves8Part1892 moves8Part1895)
/-- Generated certificate helper. -/
noncomputable def moves8Part1897 : MoveTable := (.node moves8Part1889 moves8Part1896)
/-- Generated certificate helper. -/
noncomputable def moves8Part1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1900 : MoveTable := (.node moves8Part1898 moves8Part1899)
/-- Generated certificate helper. -/
noncomputable def moves8Part1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1903 : MoveTable := (.node moves8Part1901 moves8Part1902)
/-- Generated certificate helper. -/
noncomputable def moves8Part1904 : MoveTable := (.node moves8Part1900 moves8Part1903)
/-- Generated certificate helper. -/
noncomputable def moves8Part1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1906 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1907 : MoveTable := (.node moves8Part1905 moves8Part1906)
/-- Generated certificate helper. -/
noncomputable def moves8Part1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1910 : MoveTable := (.node moves8Part1908 moves8Part1909)
/-- Generated certificate helper. -/
noncomputable def moves8Part1911 : MoveTable := (.node moves8Part1907 moves8Part1910)
/-- Generated certificate helper. -/
noncomputable def moves8Part1912 : MoveTable := (.node moves8Part1904 moves8Part1911)
/-- Generated certificate helper. -/
noncomputable def moves8Part1913 : MoveTable := (.node moves8Part1897 moves8Part1912)
/-- Generated certificate helper. -/
noncomputable def moves8Part1914 : MoveTable := (.node moves8Part1882 moves8Part1913)
/-- Generated certificate helper. -/
noncomputable def moves8Part1915 : MoveTable := (.node moves8Part1851 moves8Part1914)
/-- Generated certificate helper. -/
noncomputable def moves8Part1916 : MoveTable := (.leaf (⟨3, 6, (8,
    0, 0), ((3, -22, -6), (14, -3, 18), (-18, -6, 13)), 0xe1, 0x466a, 0,
    0x2ac9522b736c44613dd15fb0c0e256466982fc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1917 : MoveTable := (.leaf (⟨5, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1918 : MoveTable := (.node moves8Part1916 moves8Part1917)
/-- Generated certificate helper. -/
noncomputable def moves8Part1919 : MoveTable := (.leaf (⟨11, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1920 : MoveTable := (.leaf (⟨4, 6, (8, 0, 0), ((3, -6, 22), (14, 18,
    3), (-18, 13, 6)), 0x36, 0x429d, 0, 0x2ac746d2251abd25e8de0bd51c613432207277⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1921 : MoveTable := (.node moves8Part1919 moves8Part1920)
/-- Generated certificate helper. -/
noncomputable def moves8Part1922 : MoveTable := (.node moves8Part1918 moves8Part1921)
/-- Generated certificate helper. -/
noncomputable def moves8Part1923 : MoveTable := (.leaf (⟨10, 19, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (-14, 18, 3)), 0x93, 0x15843, 0,
    0x2f133f2986d93e1f56534980524b184a8abba2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1924 : MoveTable := (.leaf (⟨2, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1, 0, 0x1a17e257770803eb3d1537089956ab26b4a065⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1925 : MoveTable := (.node moves8Part1923 moves8Part1924)
/-- Generated certificate helper. -/
noncomputable def moves8Part1926 : MoveTable := (.leaf (⟨10, 21, (8, 0, 0), ((3, 14, -18), (-6,
    18, 13), (-22, -3, -6)), 0xd2, 0x545c, 0,
    0x1a17488f063971676786a9daaa715999641523⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1927 : MoveTable := (.leaf (⟨10, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1928 : MoveTable := (.node moves8Part1926 moves8Part1927)
/-- Generated certificate helper. -/
noncomputable def moves8Part1929 : MoveTable := (.node moves8Part1925 moves8Part1928)
/-- Generated certificate helper. -/
noncomputable def moves8Part1930 : MoveTable := (.node moves8Part1922 moves8Part1929)
/-- Generated certificate helper. -/
noncomputable def moves8Part1931 : MoveTable := (.leaf (⟨3, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1932 : MoveTable := (.leaf (⟨2, 15, (16, 0, 0),
    ((13, -6, 18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1933 : MoveTable := (.node moves8Part1931 moves8Part1932)
/-- Generated certificate helper. -/
noncomputable def moves8Part1934 : MoveTable := (.leaf (⟨0, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1935 : MoveTable := (.leaf (⟨5, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318, 0,
    0x2837a58b8a03d20aedd9619c035631dd3e4aaa⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1936 : MoveTable := (.node moves8Part1934 moves8Part1935)
/-- Generated certificate helper. -/
noncomputable def moves8Part1937 : MoveTable := (.node moves8Part1933 moves8Part1936)
/-- Generated certificate helper. -/
noncomputable def moves8Part1938 : MoveTable := (.leaf (⟨8, 9, (16, 0, 0), ((13,
    6, 18), (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0,
    0x58835832f4eba5d13055c6cab720bf448f136⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1939 : MoveTable := (.leaf (⟨7, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1940 : MoveTable := (.node moves8Part1938 moves8Part1939)
/-- Generated certificate helper. -/
noncomputable def moves8Part1941 : MoveTable := (.leaf (⟨9, 13, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (-6, 3, 22)), 0x4e, 0xc15a, 0,
    0x75172096a9c88e344b30a17c8e6ddf205ce9d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1942 : MoveTable := (.leaf (⟨7, 15, (7, 0, 0), ((-13, 6, 18), (6, 22,
    -3), (18, -3, 14)), 0x4e, 0x429d, 0, 0x3951b841b5913be80926d52edc29e978ba3b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1943 : MoveTable := (.node moves8Part1941 moves8Part1942)
/-- Generated certificate helper. -/
noncomputable def moves8Part1944 : MoveTable := (.node moves8Part1940 moves8Part1943)
/-- Generated certificate helper. -/
noncomputable def moves8Part1945 : MoveTable := (.node moves8Part1937 moves8Part1944)
/-- Generated certificate helper. -/
noncomputable def moves8Part1946 : MoveTable := (.node moves8Part1930 moves8Part1945)
/-- Generated certificate helper. -/
noncomputable def moves8Part1947 : MoveTable := (.leaf (⟨4, 22, (15, 0, 0), ((-3, -14, -18), (22,
    3, -6), (-6, 18, -13)),
    0xe1, 0x2a644, 0, 0x1173667a0b7cd0d78b33b7366502a2af22921⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1948 : MoveTable := (.leaf (⟨3, 1, (8, 0, 0), ((3,
    22, -6), (-14, -3, -18), (18, -6, -13)), 0xe1, 0x232a8, 0,
    0x27acae32711bb852aa374f7024b64044fe0f0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1949 : MoveTable := (.node moves8Part1947 moves8Part1948)
/-- Generated certificate helper. -/
noncomputable def moves8Part1950 : MoveTable := (.leaf (⟨11, 6, (8, 0, 0), ((3, 6, 22),
    (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0, 0x1956ac94b49d12f7787a349c88d018547bf260⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1951 : MoveTable := (.leaf (⟨8, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6, 13, 18)), 0x9c, 0x22343, 0,
    0x6fd36b0ecc49c1794c82565b3688dcce20547⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1952 : MoveTable := (.node moves8Part1950 moves8Part1951)
/-- Generated certificate helper. -/
noncomputable def moves8Part1953 : MoveTable := (.node moves8Part1949 moves8Part1952)
/-- Generated certificate helper. -/
noncomputable def moves8Part1954 : MoveTable := (.leaf (⟨6, 0, (8, 0, 0), ((3, -18,
    14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea, 0,
    0x103059d7ea55cb476df1578a70e3d2644144b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1955 : MoveTable := (.leaf (⟨4, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14, 18, -3)), 0x6c, 0x21685, 0, 0x2166ca3ac20ee2e56cddfa6224629a8150bf94⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1956 : MoveTable := (.node moves8Part1954 moves8Part1955)
/-- Generated certificate helper. -/
noncomputable def moves8Part1957 : MoveTable := (.leaf (⟨10, 6, (15, 0, 0), ((-3, 22, -6), (-14,
    3, 18), (18, 6, 13)), 0xb4, 0x2074a, 0,
    0x195a49716b896c23a92eb6f80447ca8c39dc1c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1958 : MoveTable := (.leaf (⟨4, 7, (15, 0, 0), ((-3, 14, 18), (-22, 3,
    -6), (-6, -18, 13)), 0xe1, 0x22ac8, 0, 0x6fed45a4b670cf258b14148eccb732e809c8a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1959 : MoveTable := (.node moves8Part1957 moves8Part1958)
/-- Generated certificate helper. -/
noncomputable def moves8Part1960 : MoveTable := (.node moves8Part1956 moves8Part1959)
/-- Generated certificate helper. -/
noncomputable def moves8Part1961 : MoveTable := (.node moves8Part1953 moves8Part1960)
/-- Generated certificate helper. -/
noncomputable def moves8Part1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1964 : MoveTable := (.node moves8Part1962 moves8Part1963)
/-- Generated certificate helper. -/
noncomputable def moves8Part1965 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1967 : MoveTable := (.node moves8Part1965 moves8Part1966)
/-- Generated certificate helper. -/
noncomputable def moves8Part1968 : MoveTable := (.node moves8Part1964 moves8Part1967)
/-- Generated certificate helper. -/
noncomputable def moves8Part1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1971 : MoveTable := (.node moves8Part1969 moves8Part1970)
/-- Generated certificate helper. -/
noncomputable def moves8Part1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1974 : MoveTable := (.node moves8Part1972 moves8Part1973)
/-- Generated certificate helper. -/
noncomputable def moves8Part1975 : MoveTable := (.node moves8Part1971 moves8Part1974)
/-- Generated certificate helper. -/
noncomputable def moves8Part1976 : MoveTable := (.node moves8Part1968 moves8Part1975)
/-- Generated certificate helper. -/
noncomputable def moves8Part1977 : MoveTable := (.node moves8Part1961 moves8Part1976)
/-- Generated certificate helper. -/
noncomputable def moves8Part1978 : MoveTable := (.node moves8Part1946 moves8Part1977)
/-- Generated certificate helper. -/
noncomputable def moves8Part1979 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1980 : MoveTable := (.leaf (⟨11, 3, (11, 0, 0),
    ((-21, 0, -20), (20, 0, -21), (0, 29, 0)), 0x63, 0x254c1, 0x405a3a3130892c591e60bbaab508cf,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1981 : MoveTable := (.node moves8Part1979 moves8Part1980)
/-- Generated certificate helper. -/
noncomputable def moves8Part1982 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0), ((21, 0, -20), (-20, 0,
    -21), (0, 29, 0)), 0xc9,
    0x2521a, 0x825941b4282d89104cf27984a5d5d7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1983 : MoveTable := (.leaf (⟨5, 1, (18, 0, 0), ((21, -20, 0), (0,
    0, 29), (20, 21, 0)), 0x87, 0x2c419, 0xb2282639418dc83ac8067c12b2cced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1984 : MoveTable := (.node moves8Part1982 moves8Part1983)
/-- Generated certificate helper. -/
noncomputable def moves8Part1985 : MoveTable := (.node moves8Part1981 moves8Part1984)
/-- Generated certificate helper. -/
noncomputable def moves8Part1986 : MoveTable := (.leaf (⟨2, 5, (10, 0, 0), ((3, 24, 16), (24, -11,
    12), (-16, -12, 21)), 0x39, 0x1754,
    0x156015ccc7744afa5d4940c9603592, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1987 : MoveTable := (.leaf (⟨7, 5, (19, 0, 0), ((-3, -24, 16), (-24,
    11,
    12), (16, 12, 21)), 0xc6, 0x86ac, 0x6480d25903526972bdd131d7380455, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1988 : MoveTable := (.node moves8Part1986 moves8Part1987)
/-- Generated certificate helper. -/
noncomputable def moves8Part1989 : MoveTable := (.leaf (⟨7,
    6, (19, 0, 0), ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0,
    0x656c07288744d776c82f8087129934, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1990 : MoveTable := (.leaf (⟨5, 10, (10, 0, 0), ((3, 16, -24), (-24,
    -12,
    -11), (16, -21, -12)), 0x78, 0x1ab01, 0x45c2504a86135964cd5038deba91d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1991 : MoveTable := (.node moves8Part1989 moves8Part1990)
/-- Generated certificate helper. -/
noncomputable def moves8Part1992 : MoveTable := (.node moves8Part1988 moves8Part1991)
/-- Generated certificate helper. -/
noncomputable def moves8Part1993 : MoveTable := (.node moves8Part1985 moves8Part1992)
/-- Generated certificate helper. -/
noncomputable def moves8Part1994 : MoveTable := (.leaf (⟨3, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1995 : MoveTable := (.leaf (⟨9, 6, (10, 0, 0), ((3, -16, -24),
    (16, 21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x3914e05aacbae687864da24c588c50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1996 : MoveTable := (.node moves8Part1994 moves8Part1995)
/-- Generated certificate helper. -/
noncomputable def moves8Part1997 : MoveTable := (.leaf (⟨8, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1998 : MoveTable := (.leaf (⟨0, 7, (10, 0, 0), ((3, -24, -16), (16,
    -12,
    21), (-24, -11, 12)), 0x63, 0x13a21, 0xacccfa08f05dc89734a1021521c6cc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part1999 : MoveTable := (.node moves8Part1997 moves8Part1998)
/-- Generated certificate helper. -/
noncomputable def moves8Part2000 : MoveTable := (.node moves8Part1996 moves8Part1999)
/-- Generated certificate helper. -/
noncomputable def moves8Part2001 : MoveTable := (.leaf (⟨0, 13, (21, 0, 0), ((-11, 24, 12), (24,
    3, 16), (-12, -16, 21)), 0x8d, 0x152e0,
    0x6ce85128c795d840aed17540980d0f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2002 : MoveTable := (.leaf (⟨7, 13, (8, 0, 0), ((11, -24, 12), (-24,
    -3,
    16), (12, 16, 21)), 0x27, 0x2a318, 0x43e03025d5b442b6125731c4aa15b3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2003 : MoveTable := (.node moves8Part2001 moves8Part2002)
/-- Generated certificate helper. -/
noncomputable def moves8Part2004 : MoveTable := (.leaf (⟨10,
    13, (21, 0, 0), ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2005 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((11, -12, 24), (12,
    -21,
    -16), (24, 16, -3)), 0x8d, 0x1d284, 0xc04f25d066c414916aa98d2c758eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2006 : MoveTable := (.node moves8Part2004 moves8Part2005)
/-- Generated certificate helper. -/
noncomputable def moves8Part2007 : MoveTable := (.node moves8Part2003 moves8Part2006)
/-- Generated certificate helper. -/
noncomputable def moves8Part2008 : MoveTable := (.node moves8Part2000 moves8Part2007)
/-- Generated certificate helper. -/
noncomputable def moves8Part2009 : MoveTable := (.node moves8Part1993 moves8Part2008)
/-- Generated certificate helper. -/
noncomputable def moves8Part2010 : MoveTable := (.leaf (⟨3, 14, (21, 0, 0), ((-11, -12, 24), (12,
    21, 16), (24, -16, 3)), 0x8d,
    0x58ca, 0xae03616e699ece4c8554022d7a894, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2011 : MoveTable := (.leaf (⟨10, 14, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16), (-24, 16, 3)), 0x27, 0x2885a, 0x251ea8b50015532b3a67b998580c2b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2012 : MoveTable := (.node moves8Part2010 moves8Part2011)
/-- Generated certificate helper. -/
noncomputable def moves8Part2013 : MoveTable := (.leaf (⟨6, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (-12, 16, 21)), 0x72, 0x22629,
    0x22d919054d7400730ea9122857ced7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2014 : MoveTable := (.leaf (⟨1, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x20901342ef03691ac945724f358ecc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2015 : MoveTable := (.node moves8Part2013 moves8Part2014)
/-- Generated certificate helper. -/
noncomputable def moves8Part2016 : MoveTable := (.node moves8Part2012 moves8Part2015)
/-- Generated certificate helper. -/
noncomputable def moves8Part2017 : MoveTable := (.leaf (⟨7, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x4d056010cb3a8a383ae17c5b265513, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2018 : MoveTable := (.leaf (⟨10, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3,
    -24), (-12, -24, -11)), 0xb4, 0x14741, 0x71543591270dcc89d62c836d2a01e2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2019 : MoveTable := (.node moves8Part2017 moves8Part2018)
/-- Generated certificate helper. -/
noncomputable def moves8Part2020 : MoveTable := (.leaf (⟨10, 27, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x956965b1ee33617224401c5130a8e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2021 : MoveTable := (.leaf (⟨4, 24, (11, 0, 0), ((-21, 12, -16), (-12,
    11,
    24), (16, 24, -3)), 0x39, 0x2b214, 0x218a84dcf508c0b9d04f7314d84a36, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2022 : MoveTable := (.node moves8Part2020 moves8Part2021)
/-- Generated certificate helper. -/
noncomputable def moves8Part2023 : MoveTable := (.node moves8Part2019 moves8Part2022)
/-- Generated certificate helper. -/
noncomputable def moves8Part2024 : MoveTable := (.node moves8Part2016 moves8Part2023)
/-- Generated certificate helper. -/
noncomputable def moves8Part2025 : MoveTable := (.leaf (⟨5, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9,
    0x298d0, 0xb128b4984050ce570617956337a1ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2026 : MoveTable := (.leaf (⟨4, 22, (18, 0, 0), ((21, 12, 16),
    (-12, -11, 24), (-16, 24, 3)), 0x39, 0x4ad1, 0x4ad0f184e028953941d1bd5b433096, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2027 : MoveTable := (.node moves8Part2025 moves8Part2026)
/-- Generated certificate helper. -/
noncomputable def moves8Part2028 : MoveTable := (.leaf (⟨3, 22, (18, 0, 0), ((21, 16, -12), (-12,
    24, 11), (-16, 3, -24)), 0x87, 0x466a,
    0x1a0e902c2f5166274a3033497b5594, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2029 : MoveTable := (.leaf (⟨9, 26, (18, 0, 0), ((21, 16, 12), (16,
    -3,
    -24), (-12, 24, -11)), 0xb4, 0x21558, 0x75eb13ccac951f681961134891a00a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2030 : MoveTable := (.node moves8Part2028 moves8Part2029)
/-- Generated certificate helper. -/
noncomputable def moves8Part2031 : MoveTable := (.node moves8Part2027 moves8Part2030)
/-- Generated certificate helper. -/
noncomputable def moves8Part2032 : MoveTable := (.leaf (⟨7, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x35e41b1c7ac6d2088a6821349a977, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2033 : MoveTable := (.leaf (⟨6, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    -21),
    (0, 21, -20)), 0x1b, 0x2c2c2, 0x4428954eeb104c58d6566808f60cee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2034 : MoveTable := (.node moves8Part2032 moves8Part2033)
/-- Generated certificate helper. -/
noncomputable def moves8Part2035 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2037 : MoveTable := (.node moves8Part2035 moves8Part2036)
/-- Generated certificate helper. -/
noncomputable def moves8Part2038 : MoveTable := (.node moves8Part2034 moves8Part2037)
/-- Generated certificate helper. -/
noncomputable def moves8Part2039 : MoveTable := (.node moves8Part2031 moves8Part2038)
/-- Generated certificate helper. -/
noncomputable def moves8Part2040 : MoveTable := (.node moves8Part2024 moves8Part2039)
/-- Generated certificate helper. -/
noncomputable def moves8Part2041 : MoveTable := (.node moves8Part2009 moves8Part2040)
/-- Generated certificate helper. -/
noncomputable def moves8Part2042 : MoveTable := (.node moves8Part1978 moves8Part2041)
/-- Generated certificate helper. -/
noncomputable def moves8Part2043 : MoveTable := (.node moves8Part1915 moves8Part2042)
/-- Generated certificate helper. -/
noncomputable def moves8Part2044 : MoveTable := (.node moves8Part1788 moves8Part2043)
/-- Generated certificate helper. -/
noncomputable def moves8Part2045 : MoveTable := (.node moves8Part1533 moves8Part2044)
/-- Generated certificate helper. -/
noncomputable def moves8Part2046 : MoveTable := (.node moves8Part1022 moves8Part2045)
/-- Generated certificate helper. -/
noncomputable def moves8Part2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (2, 2, -1)),
    0, 0x1942c, 0x228eb40d15a8f72b6af1248c9c861, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305,
    0xadca492a8f1a66b885ac81c06122ce, 0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2049 : MoveTable := (.node moves8Part2047 moves8Part2048)
/-- Generated certificate helper. -/
noncomputable def moves8Part2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x4898494c23695f552ee7401d485a26, 0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2051 : MoveTable := (.leaf (⟨8, 1,
    (1, 0, 0), ((1, 2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0xb06f16cd6780128649c2312b478d45,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2052 : MoveTable := (.node moves8Part2050 moves8Part2051)
/-- Generated certificate helper. -/
noncomputable def moves8Part2053 : MoveTable := (.node moves8Part2049 moves8Part2052)
/-- Generated certificate helper. -/
noncomputable def moves8Part2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2056 : MoveTable := (.node moves8Part2054 moves8Part2055)
/-- Generated certificate helper. -/
noncomputable def moves8Part2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2059 : MoveTable := (.node moves8Part2057 moves8Part2058)
/-- Generated certificate helper. -/
noncomputable def moves8Part2060 : MoveTable := (.node moves8Part2056 moves8Part2059)
/-- Generated certificate helper. -/
noncomputable def moves8Part2061 : MoveTable := (.node moves8Part2053 moves8Part2060)
/-- Generated certificate helper. -/
noncomputable def moves8Part2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2064 : MoveTable := (.node moves8Part2062 moves8Part2063)
/-- Generated certificate helper. -/
noncomputable def moves8Part2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2067 : MoveTable := (.node moves8Part2065 moves8Part2066)
/-- Generated certificate helper. -/
noncomputable def moves8Part2068 : MoveTable := (.node moves8Part2064 moves8Part2067)
/-- Generated certificate helper. -/
noncomputable def moves8Part2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2071 : MoveTable := (.node moves8Part2069 moves8Part2070)
/-- Generated certificate helper. -/
noncomputable def moves8Part2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2074 : MoveTable := (.node moves8Part2072 moves8Part2073)
/-- Generated certificate helper. -/
noncomputable def moves8Part2075 : MoveTable := (.node moves8Part2071 moves8Part2074)
/-- Generated certificate helper. -/
noncomputable def moves8Part2076 : MoveTable := (.node moves8Part2068 moves8Part2075)
/-- Generated certificate helper. -/
noncomputable def moves8Part2077 : MoveTable := (.node moves8Part2061 moves8Part2076)
/-- Generated certificate helper. -/
noncomputable def moves8Part2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2080 : MoveTable := (.node moves8Part2078 moves8Part2079)
/-- Generated certificate helper. -/
noncomputable def moves8Part2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2083 : MoveTable := (.node moves8Part2081 moves8Part2082)
/-- Generated certificate helper. -/
noncomputable def moves8Part2084 : MoveTable := (.node moves8Part2080 moves8Part2083)
/-- Generated certificate helper. -/
noncomputable def moves8Part2085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2087 : MoveTable := (.node moves8Part2085 moves8Part2086)
/-- Generated certificate helper. -/
noncomputable def moves8Part2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2090 : MoveTable := (.node moves8Part2088 moves8Part2089)
/-- Generated certificate helper. -/
noncomputable def moves8Part2091 : MoveTable := (.node moves8Part2087 moves8Part2090)
/-- Generated certificate helper. -/
noncomputable def moves8Part2092 : MoveTable := (.node moves8Part2084 moves8Part2091)
/-- Generated certificate helper. -/
noncomputable def moves8Part2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2095 : MoveTable := (.node moves8Part2093 moves8Part2094)
/-- Generated certificate helper. -/
noncomputable def moves8Part2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2098 : MoveTable := (.node moves8Part2096 moves8Part2097)
/-- Generated certificate helper. -/
noncomputable def moves8Part2099 : MoveTable := (.node moves8Part2095 moves8Part2098)
/-- Generated certificate helper. -/
noncomputable def moves8Part2100 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2102 : MoveTable := (.node moves8Part2100 moves8Part2101)
/-- Generated certificate helper. -/
noncomputable def moves8Part2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2105 : MoveTable := (.node moves8Part2103 moves8Part2104)
/-- Generated certificate helper. -/
noncomputable def moves8Part2106 : MoveTable := (.node moves8Part2102 moves8Part2105)
/-- Generated certificate helper. -/
noncomputable def moves8Part2107 : MoveTable := (.node moves8Part2099 moves8Part2106)
/-- Generated certificate helper. -/
noncomputable def moves8Part2108 : MoveTable := (.node moves8Part2092 moves8Part2107)
/-- Generated certificate helper. -/
noncomputable def moves8Part2109 : MoveTable := (.node moves8Part2077 moves8Part2108)
/-- Generated certificate helper. -/
noncomputable def moves8Part2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, -4, 0), (4,
    -3, 0), (0, 0, 5)), 0x1e, 0, 0xb088d3a60a0cdc3456e53322f92c14,
    0x85ad35b5aad773d8d31c22ef211427381ca60⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0),
    (4, 0, -3)), 0x93, 0, 0x4b6ee216d20c66a041e243166a5467,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2112 : MoveTable := (.node moves8Part2110 moves8Part2111)
/-- Generated certificate helper. -/
noncomputable def moves8Part2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0,
    -5, 0), (-4, 0, -3)), 0x39, 0, 0xac4436c1ca4d2c62b2e7012530a1eb,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2115 : MoveTable := (.node moves8Part2113 moves8Part2114)
/-- Generated certificate helper. -/
noncomputable def moves8Part2116 : MoveTable := (.node moves8Part2112 moves8Part2115)
/-- Generated certificate helper. -/
noncomputable def moves8Part2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x821349a97773d8d8cab628ce130082,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x1942701844946d57b9ac4428954eeb,
    0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2119 : MoveTable := (.node moves8Part2117 moves8Part2118)
/-- Generated certificate helper. -/
noncomputable def moves8Part2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2122 : MoveTable := (.node moves8Part2120 moves8Part2121)
/-- Generated certificate helper. -/
noncomputable def moves8Part2123 : MoveTable := (.node moves8Part2119 moves8Part2122)
/-- Generated certificate helper. -/
noncomputable def moves8Part2124 : MoveTable := (.node moves8Part2116 moves8Part2123)
/-- Generated certificate helper. -/
noncomputable def moves8Part2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2127 : MoveTable := (.node moves8Part2125 moves8Part2126)
/-- Generated certificate helper. -/
noncomputable def moves8Part2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2129 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2130 : MoveTable := (.node moves8Part2128 moves8Part2129)
/-- Generated certificate helper. -/
noncomputable def moves8Part2131 : MoveTable := (.node moves8Part2127 moves8Part2130)
/-- Generated certificate helper. -/
noncomputable def moves8Part2132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2134 : MoveTable := (.node moves8Part2132 moves8Part2133)
/-- Generated certificate helper. -/
noncomputable def moves8Part2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2137 : MoveTable := (.node moves8Part2135 moves8Part2136)
/-- Generated certificate helper. -/
noncomputable def moves8Part2138 : MoveTable := (.node moves8Part2134 moves8Part2137)
/-- Generated certificate helper. -/
noncomputable def moves8Part2139 : MoveTable := (.node moves8Part2131 moves8Part2138)
/-- Generated certificate helper. -/
noncomputable def moves8Part2140 : MoveTable := (.node moves8Part2124 moves8Part2139)
/-- Generated certificate helper. -/
noncomputable def moves8Part2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2143 : MoveTable := (.node moves8Part2141 moves8Part2142)
/-- Generated certificate helper. -/
noncomputable def moves8Part2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2146 : MoveTable := (.node moves8Part2144 moves8Part2145)
/-- Generated certificate helper. -/
noncomputable def moves8Part2147 : MoveTable := (.node moves8Part2143 moves8Part2146)
/-- Generated certificate helper. -/
noncomputable def moves8Part2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2149 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2150 : MoveTable := (.node moves8Part2148 moves8Part2149)
/-- Generated certificate helper. -/
noncomputable def moves8Part2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2153 : MoveTable := (.node moves8Part2151 moves8Part2152)
/-- Generated certificate helper. -/
noncomputable def moves8Part2154 : MoveTable := (.node moves8Part2150 moves8Part2153)
/-- Generated certificate helper. -/
noncomputable def moves8Part2155 : MoveTable := (.node moves8Part2147 moves8Part2154)
/-- Generated certificate helper. -/
noncomputable def moves8Part2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2158 : MoveTable := (.node moves8Part2156 moves8Part2157)
/-- Generated certificate helper. -/
noncomputable def moves8Part2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2161 : MoveTable := (.node moves8Part2159 moves8Part2160)
/-- Generated certificate helper. -/
noncomputable def moves8Part2162 : MoveTable := (.node moves8Part2158 moves8Part2161)
/-- Generated certificate helper. -/
noncomputable def moves8Part2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2164 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2165 : MoveTable := (.node moves8Part2163 moves8Part2164)
/-- Generated certificate helper. -/
noncomputable def moves8Part2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2168 : MoveTable := (.node moves8Part2166 moves8Part2167)
/-- Generated certificate helper. -/
noncomputable def moves8Part2169 : MoveTable := (.node moves8Part2165 moves8Part2168)
/-- Generated certificate helper. -/
noncomputable def moves8Part2170 : MoveTable := (.node moves8Part2162 moves8Part2169)
/-- Generated certificate helper. -/
noncomputable def moves8Part2171 : MoveTable := (.node moves8Part2155 moves8Part2170)
/-- Generated certificate helper. -/
noncomputable def moves8Part2172 : MoveTable := (.node moves8Part2140 moves8Part2171)
/-- Generated certificate helper. -/
noncomputable def moves8Part2173 : MoveTable := (.node moves8Part2109 moves8Part2172)
/-- Generated certificate helper. -/
noncomputable def moves8Part2174 : MoveTable := (.leaf (⟨3, 5, (15,
    0, 0), ((-3, 22, 6), (-18, -6, 13), (-14, 3, -18)), 0x78, 0xc4e8, 0,
    0x2d08e1a793b485ecbdc99971cc804d44a7869c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2175 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2176 : MoveTable := (.node moves8Part2174 moves8Part2175)
/-- Generated certificate helper. -/
noncomputable def moves8Part2177 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2178 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, -6, 22), (14, 18,
    3), (18, -13, -6)), 0x63, 0x545c, 0, 0x28d7c2f32d58ada1c9d649c598623c70107656⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2179 : MoveTable := (.node moves8Part2177 moves8Part2178)
/-- Generated certificate helper. -/
noncomputable def moves8Part2180 : MoveTable := (.node moves8Part2176 moves8Part2179)
/-- Generated certificate helper. -/
noncomputable def moves8Part2181 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)), 0x9c, 0x4ad1,
    0, 0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2182 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (-6, -13, 18)), 0x36, 0xd423, 0, 0x1c366e3497101266bd062f36a93ab41e72ac46⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2183 : MoveTable := (.node moves8Part2181 moves8Part2182)
/-- Generated certificate helper. -/
noncomputable def moves8Part2184 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, -14, 18), (22,
    3, 6), (6, -18, -13)), 0xe1, 0xc615, 0,
    0x20063cd20d7ba1ef2a6dedcc1e33491d42a162⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2185 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (-14, -3, 18)), 0x78, 0x15119, 0, 0x2f14edf333330b34f8e134a5868801643ed44e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2186 : MoveTable := (.node moves8Part2184 moves8Part2185)
/-- Generated certificate helper. -/
noncomputable def moves8Part2187 : MoveTable := (.node moves8Part2183 moves8Part2186)
/-- Generated certificate helper. -/
noncomputable def moves8Part2188 : MoveTable := (.node moves8Part2180 moves8Part2187)
/-- Generated certificate helper. -/
noncomputable def moves8Part2189 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72,
    0x2046b, 0, 0x321e0d4c3448da48f67d40974cabde05a45e1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2190 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, -6,
    18), (6, 22, 3), (18, -3, -14)), 0xe4, 0x2340d, 0,
    0x2c24957c901d38207b33759a2831ab2e4c74ef⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2191 : MoveTable := (.node moves8Part2189 moves8Part2190)
/-- Generated certificate helper. -/
noncomputable def moves8Part2192 : MoveTable := (.leaf (⟨4, 10, (16, 0, 0), ((13, 6, -18),
    (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0, 0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2193 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (-18, 14, -3)), 0xd8, 0x28711, 0,
    0x302616076ac7d4028eb9a75d873a5124fe46c9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2194 : MoveTable := (.node moves8Part2192 moves8Part2193)
/-- Generated certificate helper. -/
noncomputable def moves8Part2195 : MoveTable := (.node moves8Part2191 moves8Part2194)
/-- Generated certificate helper. -/
noncomputable def moves8Part2196 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13,
    6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0,
    0x5674e405f125d64cd1ee08b92ac0c68a7f4f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2197 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, -18, 6), (6, 3,
    22), (18, -14, -3)), 0x27, 0x466a, 0, 0x39234d153383025f53da9216b782add3ede08⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2198 : MoveTable := (.node moves8Part2196 moves8Part2197)
/-- Generated certificate helper. -/
noncomputable def moves8Part2199 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, 18, -6), (6, -3,
    -22), (-18, -14, -3)), 0x8d, 0x5313, 0,
    0x581f5ab81d859d6e6a390093d44ceb614c6dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2200 : MoveTable := (.leaf (⟨4, 10, (16, 0, 0), ((13, -6, -18), (6,
    22,
    -3), (-18, 3, -14)), 0xe4, 0x1d284, 0, 0x37223aa04e4f4c74361f1b5d6026d0b6c9b8e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2201 : MoveTable := (.node moves8Part2199 moves8Part2200)
/-- Generated certificate helper. -/
noncomputable def moves8Part2202 : MoveTable := (.node moves8Part2198 moves8Part2201)
/-- Generated certificate helper. -/
noncomputable def moves8Part2203 : MoveTable := (.node moves8Part2195 moves8Part2202)
/-- Generated certificate helper. -/
noncomputable def moves8Part2204 : MoveTable := (.node moves8Part2188 moves8Part2203)
/-- Generated certificate helper. -/
noncomputable def moves8Part2205 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, -14, -18), (-6,
    18, -13), (-22, -3,
    6)), 0x87, 0x2b214, 0, 0x526c60bb8f1cb0514abfbb2e9cc4933339940⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2206 : MoveTable := (.leaf (⟨3, 5, (15, 0, 0),
    ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0,
    0x216d224e69e3865f262f57b1293520073e068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2207 : MoveTable := (.node moves8Part2205 moves8Part2206)
/-- Generated certificate helper. -/
noncomputable def moves8Part2208 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, 6, 22),
    (14, -18, 3), (18, 13, -6)), 0x36, 0x2885a, 0, 0x1b4628b5bcdf02735972768c04f118966b7640⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2209 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3), (-6, -13, -18)), 0x9c, 0x22343, 0,
    0x6fd36b0ecc49c1794c82565b3688dcce20547⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2210 : MoveTable := (.node moves8Part2208 moves8Part2209)
/-- Generated certificate helper. -/
noncomputable def moves8Part2211 : MoveTable := (.node moves8Part2207 moves8Part2210)
/-- Generated certificate helper. -/
noncomputable def moves8Part2212 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3,
    -18, 14), (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0,
    0x6e4065c8d19bbcc18af49979ed04e9aa32c45⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2213 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5, 0, 0x1958ba56a116d4e90fc6fa53a8238185904f97⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2214 : MoveTable := (.node moves8Part2212 moves8Part2213)
/-- Generated certificate helper. -/
noncomputable def moves8Part2215 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0,
    0x237cc0cc7cd3bd2b843e2cd90c05a21617545d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2216 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, 14, 18), (22,
    -3, 6), (6, 18, -13)), 0x1e, 0x21a13, 0, 0x10ee8353498fb71b7ca87b751248cf0712165⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2217 : MoveTable := (.node moves8Part2215 moves8Part2216)
/-- Generated certificate helper. -/
noncomputable def moves8Part2218 : MoveTable := (.node moves8Part2214 moves8Part2217)
/-- Generated certificate helper. -/
noncomputable def moves8Part2219 : MoveTable := (.node moves8Part2211 moves8Part2218)
/-- Generated certificate helper. -/
noncomputable def moves8Part2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2222 : MoveTable := (.node moves8Part2220 moves8Part2221)
/-- Generated certificate helper. -/
noncomputable def moves8Part2223 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2224 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2225 : MoveTable := (.node moves8Part2223 moves8Part2224)
/-- Generated certificate helper. -/
noncomputable def moves8Part2226 : MoveTable := (.node moves8Part2222 moves8Part2225)
/-- Generated certificate helper. -/
noncomputable def moves8Part2227 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2229 : MoveTable := (.node moves8Part2227 moves8Part2228)
/-- Generated certificate helper. -/
noncomputable def moves8Part2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2232 : MoveTable := (.node moves8Part2230 moves8Part2231)
/-- Generated certificate helper. -/
noncomputable def moves8Part2233 : MoveTable := (.node moves8Part2229 moves8Part2232)
/-- Generated certificate helper. -/
noncomputable def moves8Part2234 : MoveTable := (.node moves8Part2226 moves8Part2233)
/-- Generated certificate helper. -/
noncomputable def moves8Part2235 : MoveTable := (.node moves8Part2219 moves8Part2234)
/-- Generated certificate helper. -/
noncomputable def moves8Part2236 : MoveTable := (.node moves8Part2204 moves8Part2235)
/-- Generated certificate helper. -/
noncomputable def moves8Part2237 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, 20, 0), (20, -21,
    0), (0,
    0, 29)), 0xb4, 0x2c053, 0x2a18d0c1323829510e36792e652e6e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2238 : MoveTable := (.leaf (⟨6, 1, (18, 0, 0),
    ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x495e783573a8246892e3a32ca4044e,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2239 : MoveTable := (.node moves8Part2237 moves8Part2238)
/-- Generated certificate helper. -/
noncomputable def moves8Part2240 : MoveTable := (.leaf (⟨2, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2241 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, -20, 0), (20,
    21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x23cd75a9d318ad101eb4415ac80649, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2242 : MoveTable := (.node moves8Part2240 moves8Part2241)
/-- Generated certificate helper. -/
noncomputable def moves8Part2243 : MoveTable := (.node moves8Part2239 moves8Part2242)
/-- Generated certificate helper. -/
noncomputable def moves8Part2244 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x2cae6450206d84c9c12a590713b9f5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2245 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, 24, -16), (-24,
    11,
    12), (-16, -12, -21)), 0x6c, 0xb0a5, 0x48e28a9db27b0a6a2960bd9c20c264, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2246 : MoveTable := (.node moves8Part2244 moves8Part2245)
/-- Generated certificate helper. -/
noncomputable def moves8Part2247 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, -16, -24), (-24,
    -12, 11), (16, -21, 12)), 0x2d, 0x8ae2,
    0x6da43620044dd547c4ae984f530970, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2248 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, -16, 24), (-24,
    -12,
    -11), (-16, 21, 12)), 0xd2, 0x2959, 0x69a1488cb79a127609e1b494e25560, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2249 : MoveTable := (.node moves8Part2247 moves8Part2248)
/-- Generated certificate helper. -/
noncomputable def moves8Part2250 : MoveTable := (.node moves8Part2246 moves8Part2249)
/-- Generated certificate helper. -/
noncomputable def moves8Part2251 : MoveTable := (.node moves8Part2243 moves8Part2250)
/-- Generated certificate helper. -/
noncomputable def moves8Part2252 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0xcea711a0b8bdc5ba68ab347243080, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2253 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, 16, 24), (-24,
    12,
    -11), (-16, -21, 12)), 0x2d, 0x1035c, 0x959caa900b1302f44ce9336901c6e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2254 : MoveTable := (.node moves8Part2252 moves8Part2253)
/-- Generated certificate helper. -/
noncomputable def moves8Part2255 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2256 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11,
    12), (-16, 12, -21)), 0xc6, 0x19aa0, 0xb5c4e804935500b63cc51a5113d64d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2257 : MoveTable := (.node moves8Part2255 moves8Part2256)
/-- Generated certificate helper. -/
noncomputable def moves8Part2258 : MoveTable := (.node moves8Part2254 moves8Part2257)
/-- Generated certificate helper. -/
noncomputable def moves8Part2259 : MoveTable := (.leaf (⟨3, 15, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x518378367501511a3c6449e4e1598b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2260 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, 24, -12), (-12,
    -16,
    -21), (24, 3, -16)), 0x1b, 0x23151, 0x7a0b1ab54020e6c5d8e2a4aee34121, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2261 : MoveTable := (.node moves8Part2259 moves8Part2260)
/-- Generated certificate helper. -/
noncomputable def moves8Part2262 : MoveTable := (.leaf (⟨5,
    13, (8, 0, 0), ((11, -12, -24), (-24, -16, -3), (12, -21, 16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2263 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, 12, -24), (24,
    16,
    -3), (12, -21, -16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2264 : MoveTable := (.node moves8Part2262 moves8Part2263)
/-- Generated certificate helper. -/
noncomputable def moves8Part2265 : MoveTable := (.node moves8Part2261 moves8Part2264)
/-- Generated certificate helper. -/
noncomputable def moves8Part2266 : MoveTable := (.node moves8Part2258 moves8Part2265)
/-- Generated certificate helper. -/
noncomputable def moves8Part2267 : MoveTable := (.node moves8Part2251 moves8Part2266)
/-- Generated certificate helper. -/
noncomputable def moves8Part2268 : MoveTable := (.leaf (⟨5, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b,
    0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2269 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, -12, -24),
    (24, -16, -3), (12, 21, -16)), 0x1b, 0x21a13, 0xb190e1a5f5b81a722832151702c66c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2270 : MoveTable := (.node moves8Part2268 moves8Part2269)
/-- Generated certificate helper. -/
noncomputable def moves8Part2271 : MoveTable := (.leaf (⟨3, 15, (8, 0, 0), ((11, 24, -12), (-12,
    16, 21), (24, -3, 16)), 0x1b, 0x2046b,
    0x3a5d2b096c7d0832822832ae16c2b3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2272 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (24, -3, -16)), 0xb1, 0x1c350, 0x951d781829b2c471919343e256d40a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2273 : MoveTable := (.node moves8Part2271 moves8Part2272)
/-- Generated certificate helper. -/
noncomputable def moves8Part2274 : MoveTable := (.node moves8Part2270 moves8Part2273)
/-- Generated certificate helper. -/
noncomputable def moves8Part2275 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, -16, -12), (-12,
    -24, 11), (16, 3, 24)), 0x2d, 0x282a3,
    0x5c0321804a220c79b285755f16d937, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2276 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x61907501642d049bdaad9be5180dc1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2277 : MoveTable := (.node moves8Part2275 moves8Part2276)
/-- Generated certificate helper. -/
noncomputable def moves8Part2278 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x190a77254bba026ab271901a283ed4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2279 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11,
    -24), (-16, -24, 3)), 0xc6, 0x284cc, 0x1844b54012310e8a4cac6bd2ebd6d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2280 : MoveTable := (.node moves8Part2278 moves8Part2279)
/-- Generated certificate helper. -/
noncomputable def moves8Part2281 : MoveTable := (.node moves8Part2277 moves8Part2280)
/-- Generated certificate helper. -/
noncomputable def moves8Part2282 : MoveTable := (.node moves8Part2274 moves8Part2281)
/-- Generated certificate helper. -/
noncomputable def moves8Part2283 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (-12, -11, -24)), 0x9c,
    0x22ac8, 0x484d7c2966563345cc120ce54b96a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2284 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, -12, -16),
    (12, 11, -24), (-16, 24, 3)), 0x6c, 0x58ca, 0x7b5c9ade369d1852190708d6282a40, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2285 : MoveTable := (.node moves8Part2283 moves8Part2284)
/-- Generated certificate helper. -/
noncomputable def moves8Part2286 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, 16, -12), (-12,
    24, 11), (16, -3, 24)), 0xd2, 0x56a1,
    0xaba2fb36e964cb4410e682e4100d42, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2287 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, -16, -12),
    (-12, 24,
    -11), (-16, 3, 24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2288 : MoveTable := (.node moves8Part2286 moves8Part2287)
/-- Generated certificate helper. -/
noncomputable def moves8Part2289 : MoveTable := (.node moves8Part2285 moves8Part2288)
/-- Generated certificate helper. -/
noncomputable def moves8Part2290 : MoveTable := (.leaf (⟨9, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)), 0x4e, 0x2521a,
    0x3b98323da095a3531441bad53a2510, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2291 : MoveTable := (.leaf (⟨9, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, -21, 20)), 0xe4, 0x2c419, 0x5de6a4d20829822b4ab171c6c7900d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2292 : MoveTable := (.node moves8Part2290 moves8Part2291)
/-- Generated certificate helper. -/
noncomputable def moves8Part2293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2295 : MoveTable := (.node moves8Part2293 moves8Part2294)
/-- Generated certificate helper. -/
noncomputable def moves8Part2296 : MoveTable := (.node moves8Part2292 moves8Part2295)
/-- Generated certificate helper. -/
noncomputable def moves8Part2297 : MoveTable := (.node moves8Part2289 moves8Part2296)
/-- Generated certificate helper. -/
noncomputable def moves8Part2298 : MoveTable := (.node moves8Part2282 moves8Part2297)
/-- Generated certificate helper. -/
noncomputable def moves8Part2299 : MoveTable := (.node moves8Part2267 moves8Part2298)
/-- Generated certificate helper. -/
noncomputable def moves8Part2300 : MoveTable := (.node moves8Part2236 moves8Part2299)
/-- Generated certificate helper. -/
noncomputable def moves8Part2301 : MoveTable := (.node moves8Part2173 moves8Part2300)
/-- Generated certificate helper. -/
noncomputable def moves8Part2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0, 0x1942c,
    0x228eb40d15a8f72b6af1248c9c861, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2303 : MoveTable := (.leaf (⟨4, 3,
    (1, 0, 0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0xadca492a8f1a66b885ac81c06122ce,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2304 : MoveTable := (.node moves8Part2302 moves8Part2303)
/-- Generated certificate helper. -/
noncomputable def moves8Part2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x4898494c23695f552ee7401d485a26,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x916957dd4498d696c581102d071d06,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2307 : MoveTable := (.node moves8Part2305 moves8Part2306)
/-- Generated certificate helper. -/
noncomputable def moves8Part2308 : MoveTable := (.node moves8Part2304 moves8Part2307)
/-- Generated certificate helper. -/
noncomputable def moves8Part2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2311 : MoveTable := (.node moves8Part2309 moves8Part2310)
/-- Generated certificate helper. -/
noncomputable def moves8Part2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2314 : MoveTable := (.node moves8Part2312 moves8Part2313)
/-- Generated certificate helper. -/
noncomputable def moves8Part2315 : MoveTable := (.node moves8Part2311 moves8Part2314)
/-- Generated certificate helper. -/
noncomputable def moves8Part2316 : MoveTable := (.node moves8Part2308 moves8Part2315)
/-- Generated certificate helper. -/
noncomputable def moves8Part2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2319 : MoveTable := (.node moves8Part2317 moves8Part2318)
/-- Generated certificate helper. -/
noncomputable def moves8Part2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2322 : MoveTable := (.node moves8Part2320 moves8Part2321)
/-- Generated certificate helper. -/
noncomputable def moves8Part2323 : MoveTable := (.node moves8Part2319 moves8Part2322)
/-- Generated certificate helper. -/
noncomputable def moves8Part2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2326 : MoveTable := (.node moves8Part2324 moves8Part2325)
/-- Generated certificate helper. -/
noncomputable def moves8Part2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2329 : MoveTable := (.node moves8Part2327 moves8Part2328)
/-- Generated certificate helper. -/
noncomputable def moves8Part2330 : MoveTable := (.node moves8Part2326 moves8Part2329)
/-- Generated certificate helper. -/
noncomputable def moves8Part2331 : MoveTable := (.node moves8Part2323 moves8Part2330)
/-- Generated certificate helper. -/
noncomputable def moves8Part2332 : MoveTable := (.node moves8Part2316 moves8Part2331)
/-- Generated certificate helper. -/
noncomputable def moves8Part2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2335 : MoveTable := (.node moves8Part2333 moves8Part2334)
/-- Generated certificate helper. -/
noncomputable def moves8Part2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2338 : MoveTable := (.node moves8Part2336 moves8Part2337)
/-- Generated certificate helper. -/
noncomputable def moves8Part2339 : MoveTable := (.node moves8Part2335 moves8Part2338)
/-- Generated certificate helper. -/
noncomputable def moves8Part2340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2342 : MoveTable := (.node moves8Part2340 moves8Part2341)
/-- Generated certificate helper. -/
noncomputable def moves8Part2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2345 : MoveTable := (.node moves8Part2343 moves8Part2344)
/-- Generated certificate helper. -/
noncomputable def moves8Part2346 : MoveTable := (.node moves8Part2342 moves8Part2345)
/-- Generated certificate helper. -/
noncomputable def moves8Part2347 : MoveTable := (.node moves8Part2339 moves8Part2346)
/-- Generated certificate helper. -/
noncomputable def moves8Part2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2350 : MoveTable := (.node moves8Part2348 moves8Part2349)
/-- Generated certificate helper. -/
noncomputable def moves8Part2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2353 : MoveTable := (.node moves8Part2351 moves8Part2352)
/-- Generated certificate helper. -/
noncomputable def moves8Part2354 : MoveTable := (.node moves8Part2350 moves8Part2353)
/-- Generated certificate helper. -/
noncomputable def moves8Part2355 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2357 : MoveTable := (.node moves8Part2355 moves8Part2356)
/-- Generated certificate helper. -/
noncomputable def moves8Part2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2360 : MoveTable := (.node moves8Part2358 moves8Part2359)
/-- Generated certificate helper. -/
noncomputable def moves8Part2361 : MoveTable := (.node moves8Part2357 moves8Part2360)
/-- Generated certificate helper. -/
noncomputable def moves8Part2362 : MoveTable := (.node moves8Part2354 moves8Part2361)
/-- Generated certificate helper. -/
noncomputable def moves8Part2363 : MoveTable := (.node moves8Part2347 moves8Part2362)
/-- Generated certificate helper. -/
noncomputable def moves8Part2364 : MoveTable := (.node moves8Part2332 moves8Part2363)
/-- Generated certificate helper. -/
noncomputable def moves8Part2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xa98ec1a28b141e0546612ba4db2497,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)), 0xc6, 0, 0x7ac2894c04b9cacb1934729b010eb1,
    0xe9c1afbcd6c88ae63681e592b94ee9848044e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2367 : MoveTable := (.node moves8Part2365 moves8Part2366)
/-- Generated certificate helper. -/
noncomputable def moves8Part2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4,
    0, -3), (0, 5, 0)), 0x9c, 0, 0x8c8c0651eb45ea50ba6321ed0129a9,
    0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x87, 0, 0x689d554603b24d4b94ec0c9e059113,
    0x127aed06b633700cab7c5b3d508a64bbc13a01⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2370 : MoveTable := (.node moves8Part2368 moves8Part2369)
/-- Generated certificate helper. -/
noncomputable def moves8Part2371 : MoveTable := (.node moves8Part2367 moves8Part2370)
/-- Generated certificate helper. -/
noncomputable def moves8Part2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x821349a97773d8d8cab628ce130082,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0xacef1b429221c034a16a7184f6142d,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2374 : MoveTable := (.node moves8Part2372 moves8Part2373)
/-- Generated certificate helper. -/
noncomputable def moves8Part2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2377 : MoveTable := (.node moves8Part2375 moves8Part2376)
/-- Generated certificate helper. -/
noncomputable def moves8Part2378 : MoveTable := (.node moves8Part2374 moves8Part2377)
/-- Generated certificate helper. -/
noncomputable def moves8Part2379 : MoveTable := (.node moves8Part2371 moves8Part2378)
/-- Generated certificate helper. -/
noncomputable def moves8Part2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2382 : MoveTable := (.node moves8Part2380 moves8Part2381)
/-- Generated certificate helper. -/
noncomputable def moves8Part2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2384 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2385 : MoveTable := (.node moves8Part2383 moves8Part2384)
/-- Generated certificate helper. -/
noncomputable def moves8Part2386 : MoveTable := (.node moves8Part2382 moves8Part2385)
/-- Generated certificate helper. -/
noncomputable def moves8Part2387 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2389 : MoveTable := (.node moves8Part2387 moves8Part2388)
/-- Generated certificate helper. -/
noncomputable def moves8Part2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2392 : MoveTable := (.node moves8Part2390 moves8Part2391)
/-- Generated certificate helper. -/
noncomputable def moves8Part2393 : MoveTable := (.node moves8Part2389 moves8Part2392)
/-- Generated certificate helper. -/
noncomputable def moves8Part2394 : MoveTable := (.node moves8Part2386 moves8Part2393)
/-- Generated certificate helper. -/
noncomputable def moves8Part2395 : MoveTable := (.node moves8Part2379 moves8Part2394)
/-- Generated certificate helper. -/
noncomputable def moves8Part2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2398 : MoveTable := (.node moves8Part2396 moves8Part2397)
/-- Generated certificate helper. -/
noncomputable def moves8Part2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2401 : MoveTable := (.node moves8Part2399 moves8Part2400)
/-- Generated certificate helper. -/
noncomputable def moves8Part2402 : MoveTable := (.node moves8Part2398 moves8Part2401)
/-- Generated certificate helper. -/
noncomputable def moves8Part2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2404 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2405 : MoveTable := (.node moves8Part2403 moves8Part2404)
/-- Generated certificate helper. -/
noncomputable def moves8Part2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2408 : MoveTable := (.node moves8Part2406 moves8Part2407)
/-- Generated certificate helper. -/
noncomputable def moves8Part2409 : MoveTable := (.node moves8Part2405 moves8Part2408)
/-- Generated certificate helper. -/
noncomputable def moves8Part2410 : MoveTable := (.node moves8Part2402 moves8Part2409)
/-- Generated certificate helper. -/
noncomputable def moves8Part2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2413 : MoveTable := (.node moves8Part2411 moves8Part2412)
/-- Generated certificate helper. -/
noncomputable def moves8Part2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2416 : MoveTable := (.node moves8Part2414 moves8Part2415)
/-- Generated certificate helper. -/
noncomputable def moves8Part2417 : MoveTable := (.node moves8Part2413 moves8Part2416)
/-- Generated certificate helper. -/
noncomputable def moves8Part2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2419 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2420 : MoveTable := (.node moves8Part2418 moves8Part2419)
/-- Generated certificate helper. -/
noncomputable def moves8Part2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2423 : MoveTable := (.node moves8Part2421 moves8Part2422)
/-- Generated certificate helper. -/
noncomputable def moves8Part2424 : MoveTable := (.node moves8Part2420 moves8Part2423)
/-- Generated certificate helper. -/
noncomputable def moves8Part2425 : MoveTable := (.node moves8Part2417 moves8Part2424)
/-- Generated certificate helper. -/
noncomputable def moves8Part2426 : MoveTable := (.node moves8Part2410 moves8Part2425)
/-- Generated certificate helper. -/
noncomputable def moves8Part2427 : MoveTable := (.node moves8Part2395 moves8Part2426)
/-- Generated certificate helper. -/
noncomputable def moves8Part2428 : MoveTable := (.node moves8Part2364 moves8Part2427)
/-- Generated certificate helper. -/
noncomputable def moves8Part2429 : MoveTable := (.leaf (⟨0, 1, (15,
    0, 0), ((-3, 22, 6), (14, -3, 18), (-18, -6, 13)), 0x1e, 0x1c0a9, 0,
    0x3536edc48cb2b3dcddaaa1413d012d80960f1c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2430 : MoveTable := (.leaf (⟨3, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0, 0x261cf6c38a990e6a8e4d6e2c49057b49b01d66⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2431 : MoveTable := (.node moves8Part2429 moves8Part2430)
/-- Generated certificate helper. -/
noncomputable def moves8Part2432 : MoveTable := (.leaf (⟨2, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2433 : MoveTable := (.leaf (⟨11, 23, (15, 0, 0), ((-3, 6, -22), (14,
    18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0, 0x37283f0c56a65a1e26ad97c2240143ae21f5b9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2434 : MoveTable := (.node moves8Part2432 moves8Part2433)
/-- Generated certificate helper. -/
noncomputable def moves8Part2435 : MoveTable := (.node moves8Part2431 moves8Part2434)
/-- Generated certificate helper. -/
noncomputable def moves8Part2436 : MoveTable := (.leaf (⟨9, 16, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (-18, -13, -6)), 0xc9, 0x58ca,
    0, 0x28d532a59de0fe133a4b91b0e22710ccbb4ba0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2437 : MoveTable := (.leaf (⟨6, 22, (8, 0, 0), ((3, 18, 14), (-22,
    6, -3), (6, 13, -18)), 0xc9, 0x152e0, 0, 0x2209d1db6f0e25db5d1df0c914d5cbe0851029⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2438 : MoveTable := (.node moves8Part2436 moves8Part2437)
/-- Generated certificate helper. -/
noncomputable def moves8Part2439 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (22, 3, 6)), 0x2d, 0x1d284, 0,
    0x2428b5701df980da887d77dd158e226793a8c0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2440 : MoveTable := (.leaf (⟨4, 16, (8, 0, 0), ((3, 22, 6), (14, 3,
    -18), (18, -6, 13)), 0x1e, 0x5313, 0, 0x28d2dd8f542b3d389be232938f0b09a22ed812⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2441 : MoveTable := (.node moves8Part2439 moves8Part2440)
/-- Generated certificate helper. -/
noncomputable def moves8Part2442 : MoveTable := (.node moves8Part2438 moves8Part2441)
/-- Generated certificate helper. -/
noncomputable def moves8Part2443 : MoveTable := (.node moves8Part2435 moves8Part2442)
/-- Generated certificate helper. -/
noncomputable def moves8Part2444 : MoveTable := (.leaf (⟨0, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8,
    0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2445 : MoveTable := (.leaf (⟨11, 15, (16, 0, 0), ((13, -6,
    18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2446 : MoveTable := (.node moves8Part2444 moves8Part2445)
/-- Generated certificate helper. -/
noncomputable def moves8Part2447 : MoveTable := (.leaf (⟨1, 10, (7, 0, 0), ((-13, -6, 18),
    (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0, 0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2448 : MoveTable := (.leaf (⟨10, 14, (16, 0, 0), ((13, 18, 6), (-18,
    14, -3), (6, 3, -22)), 0x1b, 0x22343, 0,
    0x34089e457983c50b33aadd7b0e984260deb364⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2449 : MoveTable := (.node moves8Part2447 moves8Part2448)
/-- Generated certificate helper. -/
noncomputable def moves8Part2450 : MoveTable := (.node moves8Part2446 moves8Part2449)
/-- Generated certificate helper. -/
noncomputable def moves8Part2451 : MoveTable := (.leaf (⟨11, 10, (7, 0, 0), ((-13,
    -6, -18), (-6, 22, -3), (18, 3, -14)), 0x1b, 0x1d811, 0,
    0x377ca6057504de0ec1ea29b168d142ab770d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2452 : MoveTable := (.leaf (⟨7, 14, (16, 0, 0), ((13, 18, -6), (-18,
    14, 3), (6, 3, 22)), 0x4e, 0x1422b, 0, 0x1a3c4b233f8112a795d6ee1db144a1b0eed84⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2453 : MoveTable := (.node moves8Part2451 moves8Part2452)
/-- Generated certificate helper. -/
noncomputable def moves8Part2454 : MoveTable := (.leaf (⟨4, 9, (16, 0, 0), ((13, -18, 6), (-6, 3,
    22), (18, 14, 3)), 0x8d, 0x5313, 0,
    0x581f5ab81d859d6e6a390093d44ceb614c6dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2455 : MoveTable := (.leaf (⟨3, 11, (7, 0, 0), ((-13, 6, 18), (-18, 3,
    -14), (-6, -22, 3)), 0x72, 0x1560c, 0, 0x7442fa90be2c2b722813773da60760daaab92⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2456 : MoveTable := (.node moves8Part2454 moves8Part2455)
/-- Generated certificate helper. -/
noncomputable def moves8Part2457 : MoveTable := (.node moves8Part2453 moves8Part2456)
/-- Generated certificate helper. -/
noncomputable def moves8Part2458 : MoveTable := (.node moves8Part2450 moves8Part2457)
/-- Generated certificate helper. -/
noncomputable def moves8Part2459 : MoveTable := (.node moves8Part2443 moves8Part2458)
/-- Generated certificate helper. -/
noncomputable def moves8Part2460 : MoveTable := (.leaf (⟨9, 4, (15, 0, 0), ((-3, -14, -18), (-6,
    18, -13), (22, 3, -6)),
    0xd2, 0x2340d, 0, 0x336422ab0f3db8935a3b9a26ded4171231d60⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2461 : MoveTable := (.leaf (⟨1, 5, (15, 0, 0), ((-3,
    -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0,
    0x216d224e69e3865f262f57b1293520073e068f⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2462 : MoveTable := (.node moves8Part2460 moves8Part2461)
/-- Generated certificate helper. -/
noncomputable def moves8Part2463 : MoveTable := (.leaf (⟨8, 16, (15, 0, 0), ((-3, -6,
    -22), (-14, 18, -3), (-18, -13, 6)), 0x36, 0x2885a, 0,
    0x1b4628b5bcdf02735972768c04f118966b7640⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2464 : MoveTable := (.leaf (⟨4, 0, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (-6, -13, -18)), 0x63, 0x21558, 0, 0x10acb4feb026bab9bb0db924e8776131588a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2465 : MoveTable := (.node moves8Part2463 moves8Part2464)
/-- Generated certificate helper. -/
noncomputable def moves8Part2466 : MoveTable := (.node moves8Part2462 moves8Part2465)
/-- Generated certificate helper. -/
noncomputable def moves8Part2467 : MoveTable := (.leaf (⟨0, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0, 0x11389bc76e74c3077d75768232f356454902a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2468 : MoveTable := (.leaf (⟨10, 23, (15, 0, 0), ((-3, 6, 22), (14,
    18, -3), (18, -13, 6)), 0x63, 0x2b214, 0, 0x25b7c198d28b33d0d1b578b49020720571b7b9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2469 : MoveTable := (.node moves8Part2467 moves8Part2468)
/-- Generated certificate helper. -/
noncomputable def moves8Part2470 : MoveTable := (.leaf (⟨5, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0,
    0x237cc0cc7cd3bd2b843e2cd90c05a21617545d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2471 : MoveTable := (.leaf (⟨10, 17, (15, 0, 0), ((-3, 14, 18), (-22,
    3, -6), (6, 18, -13)), 0xb4, 0x298d0, 0, 0x6ee503b43251c7679b9015868ea7b6c9118ab⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2472 : MoveTable := (.node moves8Part2470 moves8Part2471)
/-- Generated certificate helper. -/
noncomputable def moves8Part2473 : MoveTable := (.node moves8Part2469 moves8Part2472)
/-- Generated certificate helper. -/
noncomputable def moves8Part2474 : MoveTable := (.node moves8Part2466 moves8Part2473)
/-- Generated certificate helper. -/
noncomputable def moves8Part2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2477 : MoveTable := (.node moves8Part2475 moves8Part2476)
/-- Generated certificate helper. -/
noncomputable def moves8Part2478 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2480 : MoveTable := (.node moves8Part2478 moves8Part2479)
/-- Generated certificate helper. -/
noncomputable def moves8Part2481 : MoveTable := (.node moves8Part2477 moves8Part2480)
/-- Generated certificate helper. -/
noncomputable def moves8Part2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2484 : MoveTable := (.node moves8Part2482 moves8Part2483)
/-- Generated certificate helper. -/
noncomputable def moves8Part2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2487 : MoveTable := (.node moves8Part2485 moves8Part2486)
/-- Generated certificate helper. -/
noncomputable def moves8Part2488 : MoveTable := (.node moves8Part2484 moves8Part2487)
/-- Generated certificate helper. -/
noncomputable def moves8Part2489 : MoveTable := (.node moves8Part2481 moves8Part2488)
/-- Generated certificate helper. -/
noncomputable def moves8Part2490 : MoveTable := (.node moves8Part2474 moves8Part2489)
/-- Generated certificate helper. -/
noncomputable def moves8Part2491 : MoveTable := (.node moves8Part2459 moves8Part2490)
/-- Generated certificate helper. -/
noncomputable def moves8Part2492 : MoveTable := (.leaf (⟨9, 0, (11, 0, 0), ((-21, -20, 0), (-20,
    21, 0),
    (0, 0, 29)), 0xe1, 0x2508b, 0x9b94bb99e48d843a54e04c830634a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2493 : MoveTable := (.leaf (⟨4, 2, (18, 0, 0),
    ((21, 0, 20), (0, 29, 0), (-20, 0, 21)), 0x39, 0x2508b, 0x50980bb91491ea1b0e049be29598ad,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2494 : MoveTable := (.node moves8Part2492 moves8Part2493)
/-- Generated certificate helper. -/
noncomputable def moves8Part2495 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2496 : MoveTable := (.leaf (⟨10, 2, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (20, 21, 0)), 0x78, 0x2c2c2, 0x8ae657b526b4064954e165d481500e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2497 : MoveTable := (.node moves8Part2495 moves8Part2496)
/-- Generated certificate helper. -/
noncomputable def moves8Part2498 : MoveTable := (.node moves8Part2494 moves8Part2497)
/-- Generated certificate helper. -/
noncomputable def moves8Part2499 : MoveTable := (.leaf (⟨11, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0xb80b36069250e08309cd7c6c4aa567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2500 : MoveTable := (.leaf (⟨3, 7, (19, 0, 0), ((-3, -24, 16), (-16,
    -12,
    -21), (24, -11, -12)), 0x36, 0x1a225, 0x4024a88d966b825bad249d5e615207, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2501 : MoveTable := (.node moves8Part2499 moves8Part2500)
/-- Generated certificate helper. -/
noncomputable def moves8Part2502 : MoveTable := (.leaf (⟨7, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63,
    0x7ca276a4605d110754ccb949610553, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2503 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((3, 16, -24), (-16,
    21,
    12), (-24, -12, -11)), 0x1e, 0x10b0b, 0x54c4125ae5331d544174181a989df2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2504 : MoveTable := (.node moves8Part2502 moves8Part2503)
/-- Generated certificate helper. -/
noncomputable def moves8Part2505 : MoveTable := (.node moves8Part2501 moves8Part2504)
/-- Generated certificate helper. -/
noncomputable def moves8Part2506 : MoveTable := (.node moves8Part2498 moves8Part2505)
/-- Generated certificate helper. -/
noncomputable def moves8Part2507 : MoveTable := (.leaf (⟨0, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0xb9471a40cd3a5130bc4c02ea472a56, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2508 : MoveTable := (.leaf (⟨4, 4, (10, 0, 0), ((3, -16, -24), (24,
    -12,
    11), (16, 21, -12)), 0x2d, 0x1035c, 0x959caa900b1302f44ce9336901c6e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2509 : MoveTable := (.node moves8Part2507 moves8Part2508)
/-- Generated certificate helper. -/
noncomputable def moves8Part2510 : MoveTable := (.leaf (⟨11, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x3a64078e2da4168ab1c6b04b3ba882, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2511 : MoveTable := (.leaf (⟨1, 6, (10, 0, 0), ((3, -24, -16), (16,
    -12,
    21), (24, 11, -12)), 0x36, 0xb82a, 0x19609152266864f42e77b3984a9c0a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2512 : MoveTable := (.node moves8Part2510 moves8Part2511)
/-- Generated certificate helper. -/
noncomputable def moves8Part2513 : MoveTable := (.node moves8Part2509 moves8Part2512)
/-- Generated certificate helper. -/
noncomputable def moves8Part2514 : MoveTable := (.leaf (⟨2, 17, (8, 0, 0), ((11, -24, -12), (12,
    16, -21), (24, 3, 16)), 0x1b, 0x1d062,
    0x7de060a0448d1a02aa556586b99d2e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2515 : MoveTable := (.leaf (⟨0, 15, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (-24, -3, 16)), 0xe4, 0x2074a, 0x62c56939271928f444059d60d0dd46, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2516 : MoveTable := (.node moves8Part2514 moves8Part2515)
/-- Generated certificate helper. -/
noncomputable def moves8Part2517 : MoveTable := (.leaf (⟨9,
    14, (8, 0, 0), ((11, -12, -24), (-12, 21, -16), (-24, -16, -3)), 0xd8, 0x284cc,
    0x21b153e84926a23cdd6584702b0d7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2518 : MoveTable := (.leaf (⟨4, 19, (8, 0, 0), ((11, -12, 24), (24,
    16, -3),
    (12, -21, -16)), 0x4e, 0x140cd, 0x996e8b09f448ea63c00e0c5ab5124c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2519 : MoveTable := (.node moves8Part2517 moves8Part2518)
/-- Generated certificate helper. -/
noncomputable def moves8Part2520 : MoveTable := (.node moves8Part2516 moves8Part2519)
/-- Generated certificate helper. -/
noncomputable def moves8Part2521 : MoveTable := (.node moves8Part2513 moves8Part2520)
/-- Generated certificate helper. -/
noncomputable def moves8Part2522 : MoveTable := (.node moves8Part2506 moves8Part2521)
/-- Generated certificate helper. -/
noncomputable def moves8Part2523 : MoveTable := (.leaf (⟨5, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (12, 21, 16)), 0xe4,
    0xd898, 0x126807066580eaf458d15124c6acf7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2524 : MoveTable := (.leaf (⟨9, 17, (21, 0, 0), ((-11, -12, -24),
    (-12, -21, 16), (-24, 16, 3)), 0xd8, 0x2b881, 0x1cd89b39672c9558b680805e2b90c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2525 : MoveTable := (.node moves8Part2523 moves8Part2524)
/-- Generated certificate helper. -/
noncomputable def moves8Part2526 : MoveTable := (.leaf (⟨0, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (-12, 16, 21)), 0x72, 0x22629,
    0x22d919054d7400730ea9122857ced7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2527 : MoveTable := (.leaf (⟨3, 16, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (24, -3, -16)), 0xb1, 0x1c350, 0x951d781829b2c471919343e256d40a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2528 : MoveTable := (.node moves8Part2526 moves8Part2527)
/-- Generated certificate helper. -/
noncomputable def moves8Part2529 : MoveTable := (.node moves8Part2525 moves8Part2528)
/-- Generated certificate helper. -/
noncomputable def moves8Part2530 : MoveTable := (.leaf (⟨1, 23, (11, 0, 0), ((-21, 16, 12), (12,
    24, -11), (-16, -3, -24)), 0x2d, 0x282a3,
    0x5c0321804a220c79b285755f16d937, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2531 : MoveTable := (.leaf (⟨3, 26, (11, 0, 0), ((-21, 16, -12), (-16,
    -3,
    24), (12, 24, 11)), 0x4b, 0xc15a, 0x6892440d403402ba4acfbba3599d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2532 : MoveTable := (.node moves8Part2530 moves8Part2531)
/-- Generated certificate helper. -/
noncomputable def moves8Part2533 : MoveTable := (.leaf (⟨3,
    23, (18, 0, 0), ((21, -12, -16), (-12, 11, -24), (16, 24, 3)), 0x39, 0x545c,
    0xb46f54b9af2b2933a0c40495012c61, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2534 : MoveTable := (.leaf (⟨8, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11,
    -24), (-16, -24, 3)), 0xc6, 0x284cc, 0x1844b54012310e8a4cac6bd2ebd6d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2535 : MoveTable := (.node moves8Part2533 moves8Part2534)
/-- Generated certificate helper. -/
noncomputable def moves8Part2536 : MoveTable := (.node moves8Part2532 moves8Part2535)
/-- Generated certificate helper. -/
noncomputable def moves8Part2537 : MoveTable := (.node moves8Part2529 moves8Part2536)
/-- Generated certificate helper. -/
noncomputable def moves8Part2538 : MoveTable := (.leaf (⟨10, 24, (11, 0, 0), ((-21, -12, 16),
    (-12, -11, -24), (16, -24, 3)), 0x6c,
    0x2b881, 0xa9ee9414c45806178a93b46506a98e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2539 : MoveTable := (.leaf (⟨2, 22, (18, 0, 0), ((21, 12, 16),
    (-12, -11, 24), (-16, 24, 3)), 0x39, 0x4ad1, 0x4ad0f184e028953941d1bd5b433096, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2540 : MoveTable := (.node moves8Part2538 moves8Part2539)
/-- Generated certificate helper. -/
noncomputable def moves8Part2541 : MoveTable := (.leaf (⟨7, 27, (18, 0, 0), ((21, 16, -12), (16,
    -3, 24), (12, -24, -11)), 0xb4, 0x152e0,
    0xb32ae93e8b6dcd0480829aa2519d01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2542 : MoveTable := (.leaf (⟨5, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24,
    11), (16, -3, -24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2543 : MoveTable := (.node moves8Part2541 moves8Part2542)
/-- Generated certificate helper. -/
noncomputable def moves8Part2544 : MoveTable := (.node moves8Part2540 moves8Part2543)
/-- Generated certificate helper. -/
noncomputable def moves8Part2545 : MoveTable := (.leaf (⟨8, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0xb2d32aa91119c04bd270339e22b1a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2546 : MoveTable := (.leaf (⟨9, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, 21, -20)), 0xb1, 0x2521a, 0x684ac788ce9c2f401067446aa4cacb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2547 : MoveTable := (.node moves8Part2545 moves8Part2546)
/-- Generated certificate helper. -/
noncomputable def moves8Part2548 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2550 : MoveTable := (.node moves8Part2548 moves8Part2549)
/-- Generated certificate helper. -/
noncomputable def moves8Part2551 : MoveTable := (.node moves8Part2547 moves8Part2550)
/-- Generated certificate helper. -/
noncomputable def moves8Part2552 : MoveTable := (.node moves8Part2544 moves8Part2551)
/-- Generated certificate helper. -/
noncomputable def moves8Part2553 : MoveTable := (.node moves8Part2537 moves8Part2552)
/-- Generated certificate helper. -/
noncomputable def moves8Part2554 : MoveTable := (.node moves8Part2522 moves8Part2553)
/-- Generated certificate helper. -/
noncomputable def moves8Part2555 : MoveTable := (.node moves8Part2491 moves8Part2554)
/-- Generated certificate helper. -/
noncomputable def moves8Part2556 : MoveTable := (.node moves8Part2428 moves8Part2555)
/-- Generated certificate helper. -/
noncomputable def moves8Part2557 : MoveTable := (.node moves8Part2301 moves8Part2556)
/-- Generated certificate helper. -/
noncomputable def moves8Part2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665,
    0xabcca2168363a4282408bb6cb09e33, 0x2997467d61f850e07bd3ecd2092805d5584966⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2559 : MoveTable := (.leaf (⟨0, 2,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115,
    0xb50c08a20e3aeeaa95ed990620a64c, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2560 : MoveTable := (.node moves8Part2558 moves8Part2559)
/-- Generated certificate helper. -/
noncomputable def moves8Part2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x4898494c23695f552ee7401d485a26, 0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2562 : MoveTable := (.leaf (⟨2, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2563 : MoveTable := (.node moves8Part2561 moves8Part2562)
/-- Generated certificate helper. -/
noncomputable def moves8Part2564 : MoveTable := (.node moves8Part2560 moves8Part2563)
/-- Generated certificate helper. -/
noncomputable def moves8Part2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2566 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2567 : MoveTable := (.node moves8Part2565 moves8Part2566)
/-- Generated certificate helper. -/
noncomputable def moves8Part2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2570 : MoveTable := (.node moves8Part2568 moves8Part2569)
/-- Generated certificate helper. -/
noncomputable def moves8Part2571 : MoveTable := (.node moves8Part2567 moves8Part2570)
/-- Generated certificate helper. -/
noncomputable def moves8Part2572 : MoveTable := (.node moves8Part2564 moves8Part2571)
/-- Generated certificate helper. -/
noncomputable def moves8Part2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2575 : MoveTable := (.node moves8Part2573 moves8Part2574)
/-- Generated certificate helper. -/
noncomputable def moves8Part2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2578 : MoveTable := (.node moves8Part2576 moves8Part2577)
/-- Generated certificate helper. -/
noncomputable def moves8Part2579 : MoveTable := (.node moves8Part2575 moves8Part2578)
/-- Generated certificate helper. -/
noncomputable def moves8Part2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2581 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2582 : MoveTable := (.node moves8Part2580 moves8Part2581)
/-- Generated certificate helper. -/
noncomputable def moves8Part2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2585 : MoveTable := (.node moves8Part2583 moves8Part2584)
/-- Generated certificate helper. -/
noncomputable def moves8Part2586 : MoveTable := (.node moves8Part2582 moves8Part2585)
/-- Generated certificate helper. -/
noncomputable def moves8Part2587 : MoveTable := (.node moves8Part2579 moves8Part2586)
/-- Generated certificate helper. -/
noncomputable def moves8Part2588 : MoveTable := (.node moves8Part2572 moves8Part2587)
/-- Generated certificate helper. -/
noncomputable def moves8Part2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2591 : MoveTable := (.node moves8Part2589 moves8Part2590)
/-- Generated certificate helper. -/
noncomputable def moves8Part2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2594 : MoveTable := (.node moves8Part2592 moves8Part2593)
/-- Generated certificate helper. -/
noncomputable def moves8Part2595 : MoveTable := (.node moves8Part2591 moves8Part2594)
/-- Generated certificate helper. -/
noncomputable def moves8Part2596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2597 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2598 : MoveTable := (.node moves8Part2596 moves8Part2597)
/-- Generated certificate helper. -/
noncomputable def moves8Part2599 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2601 : MoveTable := (.node moves8Part2599 moves8Part2600)
/-- Generated certificate helper. -/
noncomputable def moves8Part2602 : MoveTable := (.node moves8Part2598 moves8Part2601)
/-- Generated certificate helper. -/
noncomputable def moves8Part2603 : MoveTable := (.node moves8Part2595 moves8Part2602)
/-- Generated certificate helper. -/
noncomputable def moves8Part2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2606 : MoveTable := (.node moves8Part2604 moves8Part2605)
/-- Generated certificate helper. -/
noncomputable def moves8Part2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2609 : MoveTable := (.node moves8Part2607 moves8Part2608)
/-- Generated certificate helper. -/
noncomputable def moves8Part2610 : MoveTable := (.node moves8Part2606 moves8Part2609)
/-- Generated certificate helper. -/
noncomputable def moves8Part2611 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2612 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2613 : MoveTable := (.node moves8Part2611 moves8Part2612)
/-- Generated certificate helper. -/
noncomputable def moves8Part2614 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2616 : MoveTable := (.node moves8Part2614 moves8Part2615)
/-- Generated certificate helper. -/
noncomputable def moves8Part2617 : MoveTable := (.node moves8Part2613 moves8Part2616)
/-- Generated certificate helper. -/
noncomputable def moves8Part2618 : MoveTable := (.node moves8Part2610 moves8Part2617)
/-- Generated certificate helper. -/
noncomputable def moves8Part2619 : MoveTable := (.node moves8Part2603 moves8Part2618)
/-- Generated certificate helper. -/
noncomputable def moves8Part2620 : MoveTable := (.node moves8Part2588 moves8Part2619)
/-- Generated certificate helper. -/
noncomputable def moves8Part2621 : MoveTable := (.leaf (⟨5, 2, (3, 0,
    0), ((-3, -4, 0), (0, 0, 5), (4, -3, 0)), 0x2d, 0, 0x25ec9934ae9855178050a2c683b2a6,
    0xc8c5af949e9a649d022803e75b32af7513e21⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3),
    (0, 5, 0)), 0x36, 0, 0x5be8c01a512d6e81cdc14b542858e4,
    0xa4d2eb6a5f6a619c1789a7823b9e622990c13⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2623 : MoveTable := (.node moves8Part2621 moves8Part2622)
/-- Generated certificate helper. -/
noncomputable def moves8Part2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0,
    5, 0), (-4, 0, -3)), 0x93, 0, 0x202724056f614f7a24d68d4628354e,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2626 : MoveTable := (.node moves8Part2624 moves8Part2625)
/-- Generated certificate helper. -/
noncomputable def moves8Part2627 : MoveTable := (.node moves8Part2623 moves8Part2626)
/-- Generated certificate helper. -/
noncomputable def moves8Part2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, 3, 4)), 0x1b, 0, 0x2bda60b9825216919c0484653a56d7,
    0x3bc200274086b8a4b26a8ce7d6d366750a62fb⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x8c272ad2f638c804292b794cd7044c,
    0x39d1ad0209c80339aa2ca29d4199b4df5de2f4⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2630 : MoveTable := (.node moves8Part2628 moves8Part2629)
/-- Generated certificate helper. -/
noncomputable def moves8Part2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2633 : MoveTable := (.node moves8Part2631 moves8Part2632)
/-- Generated certificate helper. -/
noncomputable def moves8Part2634 : MoveTable := (.node moves8Part2630 moves8Part2633)
/-- Generated certificate helper. -/
noncomputable def moves8Part2635 : MoveTable := (.node moves8Part2627 moves8Part2634)
/-- Generated certificate helper. -/
noncomputable def moves8Part2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2638 : MoveTable := (.node moves8Part2636 moves8Part2637)
/-- Generated certificate helper. -/
noncomputable def moves8Part2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2641 : MoveTable := (.node moves8Part2639 moves8Part2640)
/-- Generated certificate helper. -/
noncomputable def moves8Part2642 : MoveTable := (.node moves8Part2638 moves8Part2641)
/-- Generated certificate helper. -/
noncomputable def moves8Part2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2645 : MoveTable := (.node moves8Part2643 moves8Part2644)
/-- Generated certificate helper. -/
noncomputable def moves8Part2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2648 : MoveTable := (.node moves8Part2646 moves8Part2647)
/-- Generated certificate helper. -/
noncomputable def moves8Part2649 : MoveTable := (.node moves8Part2645 moves8Part2648)
/-- Generated certificate helper. -/
noncomputable def moves8Part2650 : MoveTable := (.node moves8Part2642 moves8Part2649)
/-- Generated certificate helper. -/
noncomputable def moves8Part2651 : MoveTable := (.node moves8Part2635 moves8Part2650)
/-- Generated certificate helper. -/
noncomputable def moves8Part2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2654 : MoveTable := (.node moves8Part2652 moves8Part2653)
/-- Generated certificate helper. -/
noncomputable def moves8Part2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2657 : MoveTable := (.node moves8Part2655 moves8Part2656)
/-- Generated certificate helper. -/
noncomputable def moves8Part2658 : MoveTable := (.node moves8Part2654 moves8Part2657)
/-- Generated certificate helper. -/
noncomputable def moves8Part2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2661 : MoveTable := (.node moves8Part2659 moves8Part2660)
/-- Generated certificate helper. -/
noncomputable def moves8Part2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2664 : MoveTable := (.node moves8Part2662 moves8Part2663)
/-- Generated certificate helper. -/
noncomputable def moves8Part2665 : MoveTable := (.node moves8Part2661 moves8Part2664)
/-- Generated certificate helper. -/
noncomputable def moves8Part2666 : MoveTable := (.node moves8Part2658 moves8Part2665)
/-- Generated certificate helper. -/
noncomputable def moves8Part2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2669 : MoveTable := (.node moves8Part2667 moves8Part2668)
/-- Generated certificate helper. -/
noncomputable def moves8Part2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2672 : MoveTable := (.node moves8Part2670 moves8Part2671)
/-- Generated certificate helper. -/
noncomputable def moves8Part2673 : MoveTable := (.node moves8Part2669 moves8Part2672)
/-- Generated certificate helper. -/
noncomputable def moves8Part2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2676 : MoveTable := (.node moves8Part2674 moves8Part2675)
/-- Generated certificate helper. -/
noncomputable def moves8Part2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2679 : MoveTable := (.node moves8Part2677 moves8Part2678)
/-- Generated certificate helper. -/
noncomputable def moves8Part2680 : MoveTable := (.node moves8Part2676 moves8Part2679)
/-- Generated certificate helper. -/
noncomputable def moves8Part2681 : MoveTable := (.node moves8Part2673 moves8Part2680)
/-- Generated certificate helper. -/
noncomputable def moves8Part2682 : MoveTable := (.node moves8Part2666 moves8Part2681)
/-- Generated certificate helper. -/
noncomputable def moves8Part2683 : MoveTable := (.node moves8Part2651 moves8Part2682)
/-- Generated certificate helper. -/
noncomputable def moves8Part2684 : MoveTable := (.node moves8Part2620 moves8Part2683)
/-- Generated certificate helper. -/
noncomputable def moves8Part2685 : MoveTable := (.leaf (⟨8, 23, (15,
    0, 0), ((-3, 22, 6), (14, -3, 18), (18, 6, -13)), 0x4b, 0x1d062, 0,
    0x372669e584f0a358fca2e350b92225c0868f3d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2686 : MoveTable := (.leaf (⟨0, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2687 : MoveTable := (.node moves8Part2685 moves8Part2686)
/-- Generated certificate helper. -/
noncomputable def moves8Part2688 : MoveTable := (.leaf (⟨7, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2689 : MoveTable := (.leaf (⟨6, 1, (8, 0, 0), ((3, -6, 22), (-14, -18,
    -3), (18, -13, -6)), 0xc9, 0x1c445, 0, 0x3538bb2d5ee44a9a07a5d5d2a0024bec11f198⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2690 : MoveTable := (.node moves8Part2688 moves8Part2689)
/-- Generated certificate helper. -/
noncomputable def moves8Part2691 : MoveTable := (.node moves8Part2687 moves8Part2690)
/-- Generated certificate helper. -/
noncomputable def moves8Part2692 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)), 0x63, 0x1ca0a, 0,
    0x35324b6b6e5d1eaaf43c0d50d9e910105c3383⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2693 : MoveTable := (.leaf (⟨0, 4, (15, 0, 0), ((-3, -18, -14), (-6,
    -13, 18), (22, -6, 3)), 0xc6, 0x1c0a9, 0, 0x2618d999875434d2fc16aae7a098dc9a53980b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2694 : MoveTable := (.node moves8Part2692 moves8Part2693)
/-- Generated certificate helper. -/
noncomputable def moves8Part2695 : MoveTable := (.leaf (⟨7, 22, (15, 0, 0), ((-3, -14, 18), (22,
    3, 6), (-6, 18, 13)), 0xb4, 0x1560c, 0,
    0x2206b8f31539b1eb0b65afdc9a12415f522541⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2696 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14, -3, 18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2697 : MoveTable := (.node moves8Part2695 moves8Part2696)
/-- Generated certificate helper. -/
noncomputable def moves8Part2698 : MoveTable := (.node moves8Part2694 moves8Part2697)
/-- Generated certificate helper. -/
noncomputable def moves8Part2699 : MoveTable := (.node moves8Part2691 moves8Part2698)
/-- Generated certificate helper. -/
noncomputable def moves8Part2700 : MoveTable := (.leaf (⟨3, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72,
    0x2046b, 0, 0x321e0d4c3448da48f67d40974cabde05a45e1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2701 : MoveTable := (.leaf (⟨0, 15, (7, 0, 0), ((-13, 6,
    -18), (6, 22, 3), (18, -3, -14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2702 : MoveTable := (.node moves8Part2700 moves8Part2701)
/-- Generated certificate helper. -/
noncomputable def moves8Part2703 : MoveTable := (.leaf (⟨4, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2704 : MoveTable := (.leaf (⟨2, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558, 0,
    0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2705 : MoveTable := (.node moves8Part2703 moves8Part2704)
/-- Generated certificate helper. -/
noncomputable def moves8Part2706 : MoveTable := (.node moves8Part2702 moves8Part2705)
/-- Generated certificate helper. -/
noncomputable def moves8Part2707 : MoveTable := (.leaf (⟨4, 12, (16, 0, 0), ((13,
    6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0,
    0x5674e405f125d64cd1ee08b92ac0c68a7f4f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2708 : MoveTable := (.leaf (⟨11, 11, (16, 0, 0), ((13, 18, -6), (18,
    -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2709 : MoveTable := (.node moves8Part2707 moves8Part2708)
/-- Generated certificate helper. -/
noncomputable def moves8Part2710 : MoveTable := (.leaf (⟨9, 11, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (6, -3, -22)), 0x1b, 0x15119, 0,
    0x740f62862de986765bb48274cc7d5b0054abc⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2711 : MoveTable := (.leaf (⟨8, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0, 0x1b393a6141d354ac17ae98465838dd35d178d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2712 : MoveTable := (.node moves8Part2710 moves8Part2711)
/-- Generated certificate helper. -/
noncomputable def moves8Part2713 : MoveTable := (.node moves8Part2709 moves8Part2712)
/-- Generated certificate helper. -/
noncomputable def moves8Part2714 : MoveTable := (.node moves8Part2706 moves8Part2713)
/-- Generated certificate helper. -/
noncomputable def moves8Part2715 : MoveTable := (.node moves8Part2699 moves8Part2714)
/-- Generated certificate helper. -/
noncomputable def moves8Part2716 : MoveTable := (.leaf (⟨3, 22, (8, 0, 0), ((3, 14, 18), (-22, -3,
    6), (6, -18, 13)),
    0xe1, 0x2a644, 0, 0x1173667a0b7cd0d78b33b7366502a2af22921⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2717 : MoveTable := (.leaf (⟨9, 23, (15, 0, 0), ((-3,
    -22, 6), (14, 3, 18), (18, -6, -13)), 0xb4, 0x2b460, 0,
    0x25bc2a137959a8d68b3f0d6020974882ee8f2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2718 : MoveTable := (.node moves8Part2716 moves8Part2717)
/-- Generated certificate helper. -/
noncomputable def moves8Part2719 : MoveTable := (.leaf (⟨10, 20, (8, 0, 0), ((3, 6, 22),
    (-18, -13, 6), (14, -18, 3)), 0x93, 0x298d0, 0, 0x1d8824d6a3d9347335916ebd8c8d100ead7621⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2720 : MoveTable := (.leaf (⟨7, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151, 0,
    0x33b472cec06aa2797d09d543f0496cad380cb⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2721 : MoveTable := (.node moves8Part2719 moves8Part2720)
/-- Generated certificate helper. -/
noncomputable def moves8Part2722 : MoveTable := (.node moves8Part2718 moves8Part2721)
/-- Generated certificate helper. -/
noncomputable def moves8Part2723 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((3,
    -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0,
    0x5258e3c6e217a3c3bb7515613532e5c951c06⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2724 : MoveTable := (.leaf (⟨7, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5, 0, 0x1958ba56a116d4e90fc6fa53a8238185904f97⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2725 : MoveTable := (.node moves8Part2723 moves8Part2724)
/-- Generated certificate helper. -/
noncomputable def moves8Part2726 : MoveTable := (.leaf (⟨3, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0,
    0x237cc0cc7cd3bd2b843e2cd90c05a21617545d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2727 : MoveTable := (.leaf (⟨9, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0, 0x2de5c1823dd2a761ad9c59659669c6aa19528⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2728 : MoveTable := (.node moves8Part2726 moves8Part2727)
/-- Generated certificate helper. -/
noncomputable def moves8Part2729 : MoveTable := (.node moves8Part2725 moves8Part2728)
/-- Generated certificate helper. -/
noncomputable def moves8Part2730 : MoveTable := (.node moves8Part2722 moves8Part2729)
/-- Generated certificate helper. -/
noncomputable def moves8Part2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2733 : MoveTable := (.node moves8Part2731 moves8Part2732)
/-- Generated certificate helper. -/
noncomputable def moves8Part2734 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2736 : MoveTable := (.node moves8Part2734 moves8Part2735)
/-- Generated certificate helper. -/
noncomputable def moves8Part2737 : MoveTable := (.node moves8Part2733 moves8Part2736)
/-- Generated certificate helper. -/
noncomputable def moves8Part2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2740 : MoveTable := (.node moves8Part2738 moves8Part2739)
/-- Generated certificate helper. -/
noncomputable def moves8Part2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2743 : MoveTable := (.node moves8Part2741 moves8Part2742)
/-- Generated certificate helper. -/
noncomputable def moves8Part2744 : MoveTable := (.node moves8Part2740 moves8Part2743)
/-- Generated certificate helper. -/
noncomputable def moves8Part2745 : MoveTable := (.node moves8Part2737 moves8Part2744)
/-- Generated certificate helper. -/
noncomputable def moves8Part2746 : MoveTable := (.node moves8Part2730 moves8Part2745)
/-- Generated certificate helper. -/
noncomputable def moves8Part2747 : MoveTable := (.node moves8Part2715 moves8Part2746)
/-- Generated certificate helper. -/
noncomputable def moves8Part2748 : MoveTable := (.leaf (⟨10, 0, (18, 0, 0), ((21, 20, 0), (20,
    -21, 0), (0,
    0, 29)), 0xb4, 0x2c053, 0x2a18d0c1323829510e36792e652e6e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2749 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0),
    ((21, 0, 20), (0, 29, 0), (20, 0, -21)), 0x6c, 0x2c053, 0x651560a1c224477054d22a4ef6c26b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2750 : MoveTable := (.node moves8Part2748 moves8Part2749)
/-- Generated certificate helper. -/
noncomputable def moves8Part2751 : MoveTable := (.leaf (⟨9, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x33d42aaeee98247b16244c28c68d01, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2752 : MoveTable := (.leaf (⟨7, 0, (18, 0, 0), ((21, -20, 0), (20,
    21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x23cd75a9d318ad101eb4415ac80649, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2753 : MoveTable := (.node moves8Part2751 moves8Part2752)
/-- Generated certificate helper. -/
noncomputable def moves8Part2754 : MoveTable := (.node moves8Part2750 moves8Part2753)
/-- Generated certificate helper. -/
noncomputable def moves8Part2755 : MoveTable := (.leaf (⟨0, 10, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x2cae6450206d84c9c12a590713b9f5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2756 : MoveTable := (.leaf (⟨8, 6, (19, 0, 0), ((-3, -24, 16), (-16,
    -12,
    -21), (-24, 11, 12)), 0x63, 0x1942c, 0x7588c3d5405a2f30b5f228d30a08d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2757 : MoveTable := (.node moves8Part2755 moves8Part2756)
/-- Generated certificate helper. -/
noncomputable def moves8Part2758 : MoveTable := (.leaf (⟨11, 10, (10, 0, 0), ((3, 16, 24), (-24,
    -12, 11), (16, -21, 12)), 0xd2, 0x13a21,
    0x746a47ace3541336584da181209517, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2759 : MoveTable := (.leaf (⟨2, 8, (19, 0, 0), ((-3, -16, 24), (16,
    -21,
    -12), (-24, -12, -11)), 0x4b, 0x8953, 0x616979003382903719a2ad96f3c524, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2760 : MoveTable := (.node moves8Part2758 moves8Part2759)
/-- Generated certificate helper. -/
noncomputable def moves8Part2761 : MoveTable := (.node moves8Part2757 moves8Part2760)
/-- Generated certificate helper. -/
noncomputable def moves8Part2762 : MoveTable := (.node moves8Part2754 moves8Part2761)
/-- Generated certificate helper. -/
noncomputable def moves8Part2763 : MoveTable := (.leaf (⟨3, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0xcea711a0b8bdc5ba68ab347243080, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2764 : MoveTable := (.leaf (⟨9, 7, (10, 0, 0), ((3, -16, -24), (16,
    21,
    -12), (-24, 12, -11)), 0x4b, 0x1a14c, 0x8c988b006a0b4ae4dc8b13e133d686, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2765 : MoveTable := (.node moves8Part2763 moves8Part2764)
/-- Generated certificate helper. -/
noncomputable def moves8Part2766 : MoveTable := (.leaf (⟨4, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2767 : MoveTable := (.leaf (⟨4, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2768 : MoveTable := (.node moves8Part2766 moves8Part2767)
/-- Generated certificate helper. -/
noncomputable def moves8Part2769 : MoveTable := (.node moves8Part2765 moves8Part2768)
/-- Generated certificate helper. -/
noncomputable def moves8Part2770 : MoveTable := (.leaf (⟨10, 12, (8, 0, 0), ((11, -24, -12), (-24,
    -3, -16), (-12, -16, 21)), 0xd8, 0xc4e8,
    0x59453a321120552bb40740ecf355c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2771 : MoveTable := (.leaf (⟨7, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (24, 3, -16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2772 : MoveTable := (.node moves8Part2770 moves8Part2771)
/-- Generated certificate helper. -/
noncomputable def moves8Part2773 : MoveTable := (.leaf (⟨7,
    17, (8, 0, 0), ((11, -12, -24), (12, -21, 16), (24, 16, 3)), 0x27, 0x2b214,
    0x3add64b263aaa45051b14189713c30, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2774 : MoveTable := (.leaf (⟨4, 17, (21, 0, 0), ((-11, 12, -24), (-12,
    21,
    16), (-24, -16, 3)), 0x8d, 0x1d284, 0xc04f25d066c414916aa98d2c758eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2775 : MoveTable := (.node moves8Part2773 moves8Part2774)
/-- Generated certificate helper. -/
noncomputable def moves8Part2776 : MoveTable := (.node moves8Part2772 moves8Part2775)
/-- Generated certificate helper. -/
noncomputable def moves8Part2777 : MoveTable := (.node moves8Part2769 moves8Part2776)
/-- Generated certificate helper. -/
noncomputable def moves8Part2778 : MoveTable := (.node moves8Part2762 moves8Part2777)
/-- Generated certificate helper. -/
noncomputable def moves8Part2779 : MoveTable := (.leaf (⟨4, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b,
    0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2780 : MoveTable := (.leaf (⟨6, 16, (21, 0, 0), ((-11, -12, -24),
    (-12, -21, 16), (24, -16, -3)), 0x8d, 0x23a42, 0xa954f021b1991833ac5635d340ca0e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2781 : MoveTable := (.node moves8Part2779 moves8Part2780)
/-- Generated certificate helper. -/
noncomputable def moves8Part2782 : MoveTable := (.leaf (⟨6, 17, (8, 0, 0), ((11, 24, -12), (12,
    -16, -21), (24, -3, 16)), 0xb1, 0x2b460,
    0xb31633cdc9516b2a440dbbcd040482, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2783 : MoveTable := (.leaf (⟨11, 17, (21, 0, 0), ((-11, -24, -12),
    (-12,
    16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x20901342ef03691ac945724f358ecc, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2784 : MoveTable := (.node moves8Part2782 moves8Part2783)
/-- Generated certificate helper. -/
noncomputable def moves8Part2785 : MoveTable := (.node moves8Part2781 moves8Part2784)
/-- Generated certificate helper. -/
noncomputable def moves8Part2786 : MoveTable := (.leaf (⟨10, 20, (18, 0, 0), ((21, -16, -12),
    (-16, -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x4d056010cb3a8a383ae17c5b265513, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2787 : MoveTable := (.leaf (⟨7, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3,
    -24), (-12, -24, -11)), 0xb4, 0x14741, 0x71543591270dcc89d62c836d2a01e2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2788 : MoveTable := (.node moves8Part2786 moves8Part2787)
/-- Generated certificate helper. -/
noncomputable def moves8Part2789 : MoveTable := (.leaf (⟨6, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x190a77254bba026ab271901a283ed4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2790 : MoveTable := (.leaf (⟨3, 27, (18, 0, 0), ((21, -12, 16), (16,
    24,
    -3), (12, -11, -24)), 0x9c, 0x2a644, 0x3942a44c711008985ccd7b96ca5a55, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2791 : MoveTable := (.node moves8Part2789 moves8Part2790)
/-- Generated certificate helper. -/
noncomputable def moves8Part2792 : MoveTable := (.node moves8Part2788 moves8Part2791)
/-- Generated certificate helper. -/
noncomputable def moves8Part2793 : MoveTable := (.node moves8Part2785 moves8Part2792)
/-- Generated certificate helper. -/
noncomputable def moves8Part2794 : MoveTable := (.leaf (⟨9, 24, (11, 0, 0), ((-21, -12, 16), (-12,
    -11, -24), (16, -24, 3)), 0x6c,
    0x2b881, 0xa9ee9414c45806178a93b46506a98e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2795 : MoveTable := (.leaf (⟨1, 20, (11, 0, 0), ((-21, -12, -16),
    (16, -24, -3), (12, 11, -24)), 0x36, 0xd898, 0x6b1e88ce5585dc13954310126a2ec4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2796 : MoveTable := (.node moves8Part2794 moves8Part2795)
/-- Generated certificate helper. -/
noncomputable def moves8Part2797 : MoveTable := (.leaf (⟨0, 21, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x3a48b1a8ae41ae1646b313c14959b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2798 : MoveTable := (.leaf (⟨7, 22, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (-16, 3, 24)), 0x2d, 0x2074a, 0x652d525ccd8c1d2989450bc0b3a468, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2799 : MoveTable := (.node moves8Part2797 moves8Part2798)
/-- Generated certificate helper. -/
noncomputable def moves8Part2800 : MoveTable := (.node moves8Part2796 moves8Part2799)
/-- Generated certificate helper. -/
noncomputable def moves8Part2801 : MoveTable := (.leaf (⟨11, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)), 0x4e, 0x2521a,
    0x3b98323da095a3531441bad53a2510, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2802 : MoveTable := (.leaf (⟨10, 29, (0, 11, 0), ((29, 0, 0), (0, -21,
    20),
    (0, 20, 21)), 0xd8, 0x25650, 0x6082e698af8527721c0354a2b45aa9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2803 : MoveTable := (.node moves8Part2801 moves8Part2802)
/-- Generated certificate helper. -/
noncomputable def moves8Part2804 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2806 : MoveTable := (.node moves8Part2804 moves8Part2805)
/-- Generated certificate helper. -/
noncomputable def moves8Part2807 : MoveTable := (.node moves8Part2803 moves8Part2806)
/-- Generated certificate helper. -/
noncomputable def moves8Part2808 : MoveTable := (.node moves8Part2800 moves8Part2807)
/-- Generated certificate helper. -/
noncomputable def moves8Part2809 : MoveTable := (.node moves8Part2793 moves8Part2808)
/-- Generated certificate helper. -/
noncomputable def moves8Part2810 : MoveTable := (.node moves8Part2778 moves8Part2809)
/-- Generated certificate helper. -/
noncomputable def moves8Part2811 : MoveTable := (.node moves8Part2747 moves8Part2810)
/-- Generated certificate helper. -/
noncomputable def moves8Part2812 : MoveTable := (.node moves8Part2684 moves8Part2811)
/-- Generated certificate helper. -/
noncomputable def moves8Part2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2, 1, -2)), 0, 0x86ac,
    0x1a60c94c555209433ece0ac0dbc4e5, 0x2b87c25c69ba41647adbaec28509059748cd47⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2814 : MoveTable := (.leaf (⟨4, 2,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115,
    0xb50c08a20e3aeeaa95ed990620a64c, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2815 : MoveTable := (.node moves8Part2813 moves8Part2814)
/-- Generated certificate helper. -/
noncomputable def moves8Part2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x4898494c23695f552ee7401d485a26, 0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2817 : MoveTable := (.leaf (⟨5, 0,
    (1, 0, 0), ((1, 2, 2), (-2, 2, -1), (-2, -1, 2)), 0, 0x8953, 0xa8a7264123a110a759e629e3768161,
    0x2b8274cde4a0f65ddbd0f22a2ec04a0253aa71⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2818 : MoveTable := (.node moves8Part2816 moves8Part2817)
/-- Generated certificate helper. -/
noncomputable def moves8Part2819 : MoveTable := (.node moves8Part2815 moves8Part2818)
/-- Generated certificate helper. -/
noncomputable def moves8Part2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2822 : MoveTable := (.node moves8Part2820 moves8Part2821)
/-- Generated certificate helper. -/
noncomputable def moves8Part2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2825 : MoveTable := (.node moves8Part2823 moves8Part2824)
/-- Generated certificate helper. -/
noncomputable def moves8Part2826 : MoveTable := (.node moves8Part2822 moves8Part2825)
/-- Generated certificate helper. -/
noncomputable def moves8Part2827 : MoveTable := (.node moves8Part2819 moves8Part2826)
/-- Generated certificate helper. -/
noncomputable def moves8Part2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2830 : MoveTable := (.node moves8Part2828 moves8Part2829)
/-- Generated certificate helper. -/
noncomputable def moves8Part2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2833 : MoveTable := (.node moves8Part2831 moves8Part2832)
/-- Generated certificate helper. -/
noncomputable def moves8Part2834 : MoveTable := (.node moves8Part2830 moves8Part2833)
/-- Generated certificate helper. -/
noncomputable def moves8Part2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2837 : MoveTable := (.node moves8Part2835 moves8Part2836)
/-- Generated certificate helper. -/
noncomputable def moves8Part2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2840 : MoveTable := (.node moves8Part2838 moves8Part2839)
/-- Generated certificate helper. -/
noncomputable def moves8Part2841 : MoveTable := (.node moves8Part2837 moves8Part2840)
/-- Generated certificate helper. -/
noncomputable def moves8Part2842 : MoveTable := (.node moves8Part2834 moves8Part2841)
/-- Generated certificate helper. -/
noncomputable def moves8Part2843 : MoveTable := (.node moves8Part2827 moves8Part2842)
/-- Generated certificate helper. -/
noncomputable def moves8Part2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2846 : MoveTable := (.node moves8Part2844 moves8Part2845)
/-- Generated certificate helper. -/
noncomputable def moves8Part2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2849 : MoveTable := (.node moves8Part2847 moves8Part2848)
/-- Generated certificate helper. -/
noncomputable def moves8Part2850 : MoveTable := (.node moves8Part2846 moves8Part2849)
/-- Generated certificate helper. -/
noncomputable def moves8Part2851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2853 : MoveTable := (.node moves8Part2851 moves8Part2852)
/-- Generated certificate helper. -/
noncomputable def moves8Part2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2856 : MoveTable := (.node moves8Part2854 moves8Part2855)
/-- Generated certificate helper. -/
noncomputable def moves8Part2857 : MoveTable := (.node moves8Part2853 moves8Part2856)
/-- Generated certificate helper. -/
noncomputable def moves8Part2858 : MoveTable := (.node moves8Part2850 moves8Part2857)
/-- Generated certificate helper. -/
noncomputable def moves8Part2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2861 : MoveTable := (.node moves8Part2859 moves8Part2860)
/-- Generated certificate helper. -/
noncomputable def moves8Part2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2864 : MoveTable := (.node moves8Part2862 moves8Part2863)
/-- Generated certificate helper. -/
noncomputable def moves8Part2865 : MoveTable := (.node moves8Part2861 moves8Part2864)
/-- Generated certificate helper. -/
noncomputable def moves8Part2866 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2868 : MoveTable := (.node moves8Part2866 moves8Part2867)
/-- Generated certificate helper. -/
noncomputable def moves8Part2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2871 : MoveTable := (.node moves8Part2869 moves8Part2870)
/-- Generated certificate helper. -/
noncomputable def moves8Part2872 : MoveTable := (.node moves8Part2868 moves8Part2871)
/-- Generated certificate helper. -/
noncomputable def moves8Part2873 : MoveTable := (.node moves8Part2865 moves8Part2872)
/-- Generated certificate helper. -/
noncomputable def moves8Part2874 : MoveTable := (.node moves8Part2858 moves8Part2873)
/-- Generated certificate helper. -/
noncomputable def moves8Part2875 : MoveTable := (.node moves8Part2843 moves8Part2874)
/-- Generated certificate helper. -/
noncomputable def moves8Part2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x4326f386b614a0b251a653925bc403,
    0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2878 : MoveTable := (.node moves8Part2876 moves8Part2877)
/-- Generated certificate helper. -/
noncomputable def moves8Part2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4),
    (-4, 0, -3), (0, 5, 0)), 0x9c, 0, 0x8c8c0651eb45ea50ba6321ed0129a9,
    0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0x715b24dae48a8338080f3558740d74,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2881 : MoveTable := (.node moves8Part2879 moves8Part2880)
/-- Generated certificate helper. -/
noncomputable def moves8Part2882 : MoveTable := (.node moves8Part2878 moves8Part2881)
/-- Generated certificate helper. -/
noncomputable def moves8Part2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x821349a97773d8d8cab628ce130082,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)), 0x1b, 0, 0x443214c7b4ab16bd8e552e85c269,
    0x3bc014c20a543442645b1e7a3a57c363badb3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2885 : MoveTable := (.node moves8Part2883 moves8Part2884)
/-- Generated certificate helper. -/
noncomputable def moves8Part2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2888 : MoveTable := (.node moves8Part2886 moves8Part2887)
/-- Generated certificate helper. -/
noncomputable def moves8Part2889 : MoveTable := (.node moves8Part2885 moves8Part2888)
/-- Generated certificate helper. -/
noncomputable def moves8Part2890 : MoveTable := (.node moves8Part2882 moves8Part2889)
/-- Generated certificate helper. -/
noncomputable def moves8Part2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2893 : MoveTable := (.node moves8Part2891 moves8Part2892)
/-- Generated certificate helper. -/
noncomputable def moves8Part2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2895 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2896 : MoveTable := (.node moves8Part2894 moves8Part2895)
/-- Generated certificate helper. -/
noncomputable def moves8Part2897 : MoveTable := (.node moves8Part2893 moves8Part2896)
/-- Generated certificate helper. -/
noncomputable def moves8Part2898 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2900 : MoveTable := (.node moves8Part2898 moves8Part2899)
/-- Generated certificate helper. -/
noncomputable def moves8Part2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2903 : MoveTable := (.node moves8Part2901 moves8Part2902)
/-- Generated certificate helper. -/
noncomputable def moves8Part2904 : MoveTable := (.node moves8Part2900 moves8Part2903)
/-- Generated certificate helper. -/
noncomputable def moves8Part2905 : MoveTable := (.node moves8Part2897 moves8Part2904)
/-- Generated certificate helper. -/
noncomputable def moves8Part2906 : MoveTable := (.node moves8Part2890 moves8Part2905)
/-- Generated certificate helper. -/
noncomputable def moves8Part2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2909 : MoveTable := (.node moves8Part2907 moves8Part2908)
/-- Generated certificate helper. -/
noncomputable def moves8Part2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2912 : MoveTable := (.node moves8Part2910 moves8Part2911)
/-- Generated certificate helper. -/
noncomputable def moves8Part2913 : MoveTable := (.node moves8Part2909 moves8Part2912)
/-- Generated certificate helper. -/
noncomputable def moves8Part2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2915 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2916 : MoveTable := (.node moves8Part2914 moves8Part2915)
/-- Generated certificate helper. -/
noncomputable def moves8Part2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2919 : MoveTable := (.node moves8Part2917 moves8Part2918)
/-- Generated certificate helper. -/
noncomputable def moves8Part2920 : MoveTable := (.node moves8Part2916 moves8Part2919)
/-- Generated certificate helper. -/
noncomputable def moves8Part2921 : MoveTable := (.node moves8Part2913 moves8Part2920)
/-- Generated certificate helper. -/
noncomputable def moves8Part2922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2924 : MoveTable := (.node moves8Part2922 moves8Part2923)
/-- Generated certificate helper. -/
noncomputable def moves8Part2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2927 : MoveTable := (.node moves8Part2925 moves8Part2926)
/-- Generated certificate helper. -/
noncomputable def moves8Part2928 : MoveTable := (.node moves8Part2924 moves8Part2927)
/-- Generated certificate helper. -/
noncomputable def moves8Part2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2930 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2931 : MoveTable := (.node moves8Part2929 moves8Part2930)
/-- Generated certificate helper. -/
noncomputable def moves8Part2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2934 : MoveTable := (.node moves8Part2932 moves8Part2933)
/-- Generated certificate helper. -/
noncomputable def moves8Part2935 : MoveTable := (.node moves8Part2931 moves8Part2934)
/-- Generated certificate helper. -/
noncomputable def moves8Part2936 : MoveTable := (.node moves8Part2928 moves8Part2935)
/-- Generated certificate helper. -/
noncomputable def moves8Part2937 : MoveTable := (.node moves8Part2921 moves8Part2936)
/-- Generated certificate helper. -/
noncomputable def moves8Part2938 : MoveTable := (.node moves8Part2906 moves8Part2937)
/-- Generated certificate helper. -/
noncomputable def moves8Part2939 : MoveTable := (.node moves8Part2875 moves8Part2938)
/-- Generated certificate helper. -/
noncomputable def moves8Part2940 : MoveTable := (.leaf (⟨7, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2941 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0, 0x261cf6c38a990e6a8e4d6e2c49057b49b01d66⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2942 : MoveTable := (.node moves8Part2940 moves8Part2941)
/-- Generated certificate helper. -/
noncomputable def moves8Part2943 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3, 18, 14), (6, -13,
    18), (-22, -6, 3)), 0x6c, 0x454b, 0,
    0x182017afb4f2e8eaa1e6366549b4bacf020d28⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2944 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, 6, -22), (18,
    -13, -6), (14, 18, 3)), 0x6c, 0x140cd, 0, 0x32f6caae3de28b2a64c513d32c202b3431721b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2945 : MoveTable := (.node moves8Part2943 moves8Part2944)
/-- Generated certificate helper. -/
noncomputable def moves8Part2946 : MoveTable := (.node moves8Part2942 moves8Part2945)
/-- Generated certificate helper. -/
noncomputable def moves8Part2947 : MoveTable := (.leaf (⟨1, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)), 0x9c, 0x4ad1, 0,
    0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2948 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 18, 14), (22, -6,
    3), (6, 13, -18)), 0x63, 0x1422b, 0, 0x1e36ea159f5222e29c066d262d1bbc5c622827⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2949 : MoveTable := (.node moves8Part2947 moves8Part2948)
/-- Generated certificate helper. -/
noncomputable def moves8Part2950 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (22, 3, 6)), 0x2d, 0x1d284, 0,
    0x2428b5701df980da887d77dd158e226793a8c0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2951 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2952 : MoveTable := (.node moves8Part2950 moves8Part2951)
/-- Generated certificate helper. -/
noncomputable def moves8Part2953 : MoveTable := (.node moves8Part2949 moves8Part2952)
/-- Generated certificate helper. -/
noncomputable def moves8Part2954 : MoveTable := (.node moves8Part2946 moves8Part2953)
/-- Generated certificate helper. -/
noncomputable def moves8Part2955 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -18, -6), (-6, 3,
    -22), (18, 14, -3)),
    0x27, 0x282a3, 0, 0x302e8d6d3c0acaccd7750087c88ad643b4da3c⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2956 : MoveTable := (.leaf (⟨5, 15, (16, 0, 0),
    ((13, -6, 18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2957 : MoveTable := (.node moves8Part2955 moves8Part2956)
/-- Generated certificate helper. -/
noncomputable def moves8Part2958 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, -6, 18),
    (-6, 22, 3), (-18, -3, -14)), 0x1b, 0x23a42, 0, 0x2c29b812e2ca9ce9a6d8d1025d958855479fb8⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2959 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558, 0,
    0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2960 : MoveTable := (.node moves8Part2958 moves8Part2959)
/-- Generated certificate helper. -/
noncomputable def moves8Part2961 : MoveTable := (.node moves8Part2957 moves8Part2960)
/-- Generated certificate helper. -/
noncomputable def moves8Part2962 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13,
    6, 18), (18, 3, -14), (-6, 22, -3)), 0xd8, 0xca83, 0,
    0x756c1c247149b68b10e184d9f2f04ae69f574⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2963 : MoveTable := (.leaf (⟨5, 8, (16, 0, 0), ((13, 18, -6), (-18,
    14,
    3), (-6, -3, -22)), 0x1b, 0xd423, 0, 0x1b340933bba20ae58552cf1df3542591e69a5⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2964 : MoveTable := (.node moves8Part2962 moves8Part2963)
/-- Generated certificate helper. -/
noncomputable def moves8Part2965 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0,
    0x56072657264b6ef28d40c36448abd2a13bf1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2966 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2967 : MoveTable := (.node moves8Part2965 moves8Part2966)
/-- Generated certificate helper. -/
noncomputable def moves8Part2968 : MoveTable := (.node moves8Part2964 moves8Part2967)
/-- Generated certificate helper. -/
noncomputable def moves8Part2969 : MoveTable := (.node moves8Part2961 moves8Part2968)
/-- Generated certificate helper. -/
noncomputable def moves8Part2970 : MoveTable := (.node moves8Part2954 moves8Part2969)
/-- Generated certificate helper. -/
noncomputable def moves8Part2971 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b,
    0x2205d, 0, 0x6f84da9d0abda00b6c4b9945d8e59b71510e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2972 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, -22,
    6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0,
    0x1f9a9db1921d79e2c957494094da58c0ce0b70⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2973 : MoveTable := (.node moves8Part2971 moves8Part2972)
/-- Generated certificate helper. -/
noncomputable def moves8Part2974 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -6, -22),
    (18, 13, -6), (14, -18, 3)), 0xc6, 0x22ac8, 0, 0x1f98a0f7ab9b24f714992cad0cac080cbdf202⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2975 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151, 0,
    0x33b472cec06aa2797d09d543f0496cad380cb⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2976 : MoveTable := (.node moves8Part2974 moves8Part2975)
/-- Generated certificate helper. -/
noncomputable def moves8Part2977 : MoveTable := (.node moves8Part2973 moves8Part2976)
/-- Generated certificate helper. -/
noncomputable def moves8Part2978 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3,
    -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0,
    0x5258e3c6e217a3c3bb7515613532e5c951c06⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2979 : MoveTable := (.leaf (⟨7, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14, 18, -3)), 0x93, 0x2205d, 0, 0x1f9935d5b9d1155893a63a9598016147a1439b⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2980 : MoveTable := (.node moves8Part2978 moves8Part2979)
/-- Generated certificate helper. -/
noncomputable def moves8Part2981 : MoveTable := (.leaf (⟨1, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503, 0,
    0x1d8b3d33830d4a978b45f326806ad9c828e83d⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2982 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (-22, 3, -6)), 0x78, 0x20a99, 0, 0x4ced8192b9f3af23bd18386dd479428b19109⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2983 : MoveTable := (.node moves8Part2981 moves8Part2982)
/-- Generated certificate helper. -/
noncomputable def moves8Part2984 : MoveTable := (.node moves8Part2980 moves8Part2983)
/-- Generated certificate helper. -/
noncomputable def moves8Part2985 : MoveTable := (.node moves8Part2977 moves8Part2984)
/-- Generated certificate helper. -/
noncomputable def moves8Part2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2988 : MoveTable := (.node moves8Part2986 moves8Part2987)
/-- Generated certificate helper. -/
noncomputable def moves8Part2989 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2991 : MoveTable := (.node moves8Part2989 moves8Part2990)
/-- Generated certificate helper. -/
noncomputable def moves8Part2992 : MoveTable := (.node moves8Part2988 moves8Part2991)
/-- Generated certificate helper. -/
noncomputable def moves8Part2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2995 : MoveTable := (.node moves8Part2993 moves8Part2994)
/-- Generated certificate helper. -/
noncomputable def moves8Part2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part2998 : MoveTable := (.node moves8Part2996 moves8Part2997)
/-- Generated certificate helper. -/
noncomputable def moves8Part2999 : MoveTable := (.node moves8Part2995 moves8Part2998)
/-- Generated certificate helper. -/
noncomputable def moves8Part3000 : MoveTable := (.node moves8Part2992 moves8Part2999)
/-- Generated certificate helper. -/
noncomputable def moves8Part3001 : MoveTable := (.node moves8Part2985 moves8Part3000)
/-- Generated certificate helper. -/
noncomputable def moves8Part3002 : MoveTable := (.node moves8Part2970 moves8Part3001)
/-- Generated certificate helper. -/
noncomputable def moves8Part3003 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3004 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0),
    ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x75d75129e63c813244b60a06d65209,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3005 : MoveTable := (.node moves8Part3003 moves8Part3004)
/-- Generated certificate helper. -/
noncomputable def moves8Part3006 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21, 0, 20), (0, 29,
    0), (-20, 0, -21)), 0x39,
    0x2c688, 0x13901b2a8cb8e2491aa05ce0d79d25, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3007 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (-20, -21, 0)), 0x2d, 0x254c1, 0x3b4b34adf001ab220e375058ea0ac8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3008 : MoveTable := (.node moves8Part3006 moves8Part3007)
/-- Generated certificate helper. -/
noncomputable def moves8Part3009 : MoveTable := (.node moves8Part3005 moves8Part3008)
/-- Generated certificate helper. -/
noncomputable def moves8Part3010 : MoveTable := (.leaf (⟨5, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0xb80b36069250e08309cd7c6c4aa567, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3011 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3012 : MoveTable := (.node moves8Part3010 moves8Part3011)
/-- Generated certificate helper. -/
noncomputable def moves8Part3013 : MoveTable := (.leaf (⟨5,
    5, (10, 0, 0), ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2,
    0x6da43620044dd547c4ae984f530970, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3014 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (24, 12, 11)), 0xe1, 0xbb10, 0x4d0a61c6020bdb25dd1321dcab0195, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3015 : MoveTable := (.node moves8Part3013 moves8Part3014)
/-- Generated certificate helper. -/
noncomputable def moves8Part3016 : MoveTable := (.node moves8Part3012 moves8Part3015)
/-- Generated certificate helper. -/
noncomputable def moves8Part3017 : MoveTable := (.node moves8Part3009 moves8Part3016)
/-- Generated certificate helper. -/
noncomputable def moves8Part3018 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0xb9471a40cd3a5130bc4c02ea472a56, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3019 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12,
    11), (-16, -21, 12)), 0x87, 0x13305, 0x19d6f2562e9a60a68accba0a1900d4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3020 : MoveTable := (.node moves8Part3018 moves8Part3019)
/-- Generated certificate helper. -/
noncomputable def moves8Part3021 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, -24, 16), (16,
    -12, -21), (24, 11, 12)), 0xc9, 0x19942,
    0x2aa7612ce9dd0b93da18985482465, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3022 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 24, 16), (24,
    11,
    -12), (-16, 12, -21)), 0x93, 0x1a868, 0x68835e4560acd52613abdc788c8b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3023 : MoveTable := (.node moves8Part3021 moves8Part3022)
/-- Generated certificate helper. -/
noncomputable def moves8Part3024 : MoveTable := (.node moves8Part3020 moves8Part3023)
/-- Generated certificate helper. -/
noncomputable def moves8Part3025 : MoveTable := (.leaf (⟨11, 14, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (-24, -3, -16)), 0xe4, 0x56a1,
    0x642e132ca3b4dc7126b27c488a014d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3026 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, 24, -12), (-24,
    -3,
    16), (12, 16, 21)), 0xd8, 0x29503, 0x5b2e43a9b28d8c878eb0080a9989d4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3027 : MoveTable := (.node moves8Part3025 moves8Part3026)
/-- Generated certificate helper. -/
noncomputable def moves8Part3028 : MoveTable := (.leaf (⟨11,
    12, (8, 0, 0), ((11, -12, -24), (-24, -16, -3), (-12, 21, -16)), 0xe4, 0x21685,
    0xabd23720d63b4179054464e2582e82, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3029 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, -12, 24), (-12,
    21,
    16), (-24, -16, 3)), 0x72, 0x545c, 0x35cac1c161758f3a8a49a114f6c408, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3030 : MoveTable := (.node moves8Part3028 moves8Part3029)
/-- Generated certificate helper. -/
noncomputable def moves8Part3031 : MoveTable := (.node moves8Part3027 moves8Part3030)
/-- Generated certificate helper. -/
noncomputable def moves8Part3032 : MoveTable := (.node moves8Part3024 moves8Part3031)
/-- Generated certificate helper. -/
noncomputable def moves8Part3033 : MoveTable := (.node moves8Part3017 moves8Part3032)
/-- Generated certificate helper. -/
noncomputable def moves8Part3034 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (12, 21, 16)), 0xe4,
    0xd898, 0x126807066580eaf458d15124c6acf7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3035 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -12, -24),
    (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x8856d2299281dc01a4d52cd1715a8f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3036 : MoveTable := (.node moves8Part3034 moves8Part3035)
/-- Generated certificate helper. -/
noncomputable def moves8Part3037 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, 24, -12), (-12,
    16, 21), (-24, 3, -16)), 0x4e, 0x282a3,
    0x8bd04051aa48a559d8ee8303759865, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3038 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3,
    16), (-12, 16, -21)), 0xd8, 0x14741, 0xb5df3a1448aa4c301dd0536416448b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3039 : MoveTable := (.node moves8Part3037 moves8Part3038)
/-- Generated certificate helper. -/
noncomputable def moves8Part3040 : MoveTable := (.node moves8Part3036 moves8Part3039)
/-- Generated certificate helper. -/
noncomputable def moves8Part3041 : MoveTable := (.leaf (⟨6, 25, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (16, 3, 24)), 0x87, 0x232a8,
    0x706039466fab6f6124b45914041d86, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3042 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (16, 3, -24)), 0x78, 0x1d508, 0x541d1659b298a8f0806b2a48735517, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3043 : MoveTable := (.node moves8Part3041 moves8Part3042)
/-- Generated certificate helper. -/
noncomputable def moves8Part3044 : MoveTable := (.leaf (⟨6,
    25, (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3045 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (12, -11, -24)), 0x36, 0x2205d, 0xb520f68a409c6ac09ae852dc929c64, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3046 : MoveTable := (.node moves8Part3044 moves8Part3045)
/-- Generated certificate helper. -/
noncomputable def moves8Part3047 : MoveTable := (.node moves8Part3043 moves8Part3046)
/-- Generated certificate helper. -/
noncomputable def moves8Part3048 : MoveTable := (.node moves8Part3040 moves8Part3047)
/-- Generated certificate helper. -/
noncomputable def moves8Part3049 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, -12, 16), (-12,
    -11, -24), (16, -24, 3)), 0x6c,
    0x2b881, 0xa9ee9414c45806178a93b46506a98e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3050 : MoveTable := (.leaf (⟨11, 27, (18, 0, 0), ((21, 12, 16),
    (16, -24, -3), (12, 11, -24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3051 : MoveTable := (.node moves8Part3049 moves8Part3050)
/-- Generated certificate helper. -/
noncomputable def moves8Part3052 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, 16, -12), (-16,
    3, -24), (12, -24, -11)), 0x1e, 0x1422b,
    0x3a48b1a8ae41ae1646b313c14959b0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3053 : MoveTable := (.leaf (⟨11, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24,
    11), (16, -3, -24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3054 : MoveTable := (.node moves8Part3052 moves8Part3053)
/-- Generated certificate helper. -/
noncomputable def moves8Part3055 : MoveTable := (.node moves8Part3051 moves8Part3054)
/-- Generated certificate helper. -/
noncomputable def moves8Part3056 : MoveTable := (.leaf (⟨10, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)), 0x4e, 0x2521a,
    0x3b98323da095a3531441bad53a2510, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3057 : MoveTable := (.leaf (⟨10, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20),
    (0, 20, 21)), 0x72, 0x2c053, 0x4ce0b45e8a09446ada3278c0e69c8c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3058 : MoveTable := (.node moves8Part3056 moves8Part3057)
/-- Generated certificate helper. -/
noncomputable def moves8Part3059 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3061 : MoveTable := (.node moves8Part3059 moves8Part3060)
/-- Generated certificate helper. -/
noncomputable def moves8Part3062 : MoveTable := (.node moves8Part3058 moves8Part3061)
/-- Generated certificate helper. -/
noncomputable def moves8Part3063 : MoveTable := (.node moves8Part3055 moves8Part3062)
/-- Generated certificate helper. -/
noncomputable def moves8Part3064 : MoveTable := (.node moves8Part3048 moves8Part3063)
/-- Generated certificate helper. -/
noncomputable def moves8Part3065 : MoveTable := (.node moves8Part3033 moves8Part3064)
/-- Generated certificate helper. -/
noncomputable def moves8Part3066 : MoveTable := (.node moves8Part3002 moves8Part3065)
/-- Generated certificate helper. -/
noncomputable def moves8Part3067 : MoveTable := (.node moves8Part2939 moves8Part3066)
/-- Generated certificate helper. -/
noncomputable def moves8Part3068 : MoveTable := (.node moves8Part2812 moves8Part3067)
/-- Generated certificate helper. -/
noncomputable def moves8Part3069 : MoveTable := (.node moves8Part2557 moves8Part3068)
/-- Generated certificate helper. -/
noncomputable def moves8Part3070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3072 : MoveTable := (.node moves8Part3070 moves8Part3071)
/-- Generated certificate helper. -/
noncomputable def moves8Part3073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3075 : MoveTable := (.node moves8Part3073 moves8Part3074)
/-- Generated certificate helper. -/
noncomputable def moves8Part3076 : MoveTable := (.node moves8Part3072 moves8Part3075)
/-- Generated certificate helper. -/
noncomputable def moves8Part3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3079 : MoveTable := (.node moves8Part3077 moves8Part3078)
/-- Generated certificate helper. -/
noncomputable def moves8Part3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3082 : MoveTable := (.node moves8Part3080 moves8Part3081)
/-- Generated certificate helper. -/
noncomputable def moves8Part3083 : MoveTable := (.node moves8Part3079 moves8Part3082)
/-- Generated certificate helper. -/
noncomputable def moves8Part3084 : MoveTable := (.node moves8Part3076 moves8Part3083)
/-- Generated certificate helper. -/
noncomputable def moves8Part3085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3087 : MoveTable := (.node moves8Part3085 moves8Part3086)
/-- Generated certificate helper. -/
noncomputable def moves8Part3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3090 : MoveTable := (.node moves8Part3088 moves8Part3089)
/-- Generated certificate helper. -/
noncomputable def moves8Part3091 : MoveTable := (.node moves8Part3087 moves8Part3090)
/-- Generated certificate helper. -/
noncomputable def moves8Part3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3094 : MoveTable := (.node moves8Part3092 moves8Part3093)
/-- Generated certificate helper. -/
noncomputable def moves8Part3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3097 : MoveTable := (.node moves8Part3095 moves8Part3096)
/-- Generated certificate helper. -/
noncomputable def moves8Part3098 : MoveTable := (.node moves8Part3094 moves8Part3097)
/-- Generated certificate helper. -/
noncomputable def moves8Part3099 : MoveTable := (.node moves8Part3091 moves8Part3098)
/-- Generated certificate helper. -/
noncomputable def moves8Part3100 : MoveTable := (.node moves8Part3084 moves8Part3099)
/-- Generated certificate helper. -/
noncomputable def moves8Part3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3103 : MoveTable := (.node moves8Part3101 moves8Part3102)
/-- Generated certificate helper. -/
noncomputable def moves8Part3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3106 : MoveTable := (.node moves8Part3104 moves8Part3105)
/-- Generated certificate helper. -/
noncomputable def moves8Part3107 : MoveTable := (.node moves8Part3103 moves8Part3106)
/-- Generated certificate helper. -/
noncomputable def moves8Part3108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3110 : MoveTable := (.node moves8Part3108 moves8Part3109)
/-- Generated certificate helper. -/
noncomputable def moves8Part3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3113 : MoveTable := (.node moves8Part3111 moves8Part3112)
/-- Generated certificate helper. -/
noncomputable def moves8Part3114 : MoveTable := (.node moves8Part3110 moves8Part3113)
/-- Generated certificate helper. -/
noncomputable def moves8Part3115 : MoveTable := (.node moves8Part3107 moves8Part3114)
/-- Generated certificate helper. -/
noncomputable def moves8Part3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3118 : MoveTable := (.node moves8Part3116 moves8Part3117)
/-- Generated certificate helper. -/
noncomputable def moves8Part3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3120 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3121 : MoveTable := (.node moves8Part3119 moves8Part3120)
/-- Generated certificate helper. -/
noncomputable def moves8Part3122 : MoveTable := (.node moves8Part3118 moves8Part3121)
/-- Generated certificate helper. -/
noncomputable def moves8Part3123 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3125 : MoveTable := (.node moves8Part3123 moves8Part3124)
/-- Generated certificate helper. -/
noncomputable def moves8Part3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3128 : MoveTable := (.node moves8Part3126 moves8Part3127)
/-- Generated certificate helper. -/
noncomputable def moves8Part3129 : MoveTable := (.node moves8Part3125 moves8Part3128)
/-- Generated certificate helper. -/
noncomputable def moves8Part3130 : MoveTable := (.node moves8Part3122 moves8Part3129)
/-- Generated certificate helper. -/
noncomputable def moves8Part3131 : MoveTable := (.node moves8Part3115 moves8Part3130)
/-- Generated certificate helper. -/
noncomputable def moves8Part3132 : MoveTable := (.node moves8Part3100 moves8Part3131)
/-- Generated certificate helper. -/
noncomputable def moves8Part3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3135 : MoveTable := (.node moves8Part3133 moves8Part3134)
/-- Generated certificate helper. -/
noncomputable def moves8Part3136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3138 : MoveTable := (.node moves8Part3136 moves8Part3137)
/-- Generated certificate helper. -/
noncomputable def moves8Part3139 : MoveTable := (.node moves8Part3135 moves8Part3138)
/-- Generated certificate helper. -/
noncomputable def moves8Part3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3141 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3142 : MoveTable := (.node moves8Part3140 moves8Part3141)
/-- Generated certificate helper. -/
noncomputable def moves8Part3143 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3145 : MoveTable := (.node moves8Part3143 moves8Part3144)
/-- Generated certificate helper. -/
noncomputable def moves8Part3146 : MoveTable := (.node moves8Part3142 moves8Part3145)
/-- Generated certificate helper. -/
noncomputable def moves8Part3147 : MoveTable := (.node moves8Part3139 moves8Part3146)
/-- Generated certificate helper. -/
noncomputable def moves8Part3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3150 : MoveTable := (.node moves8Part3148 moves8Part3149)
/-- Generated certificate helper. -/
noncomputable def moves8Part3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3153 : MoveTable := (.node moves8Part3151 moves8Part3152)
/-- Generated certificate helper. -/
noncomputable def moves8Part3154 : MoveTable := (.node moves8Part3150 moves8Part3153)
/-- Generated certificate helper. -/
noncomputable def moves8Part3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3156 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3157 : MoveTable := (.node moves8Part3155 moves8Part3156)
/-- Generated certificate helper. -/
noncomputable def moves8Part3158 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3160 : MoveTable := (.node moves8Part3158 moves8Part3159)
/-- Generated certificate helper. -/
noncomputable def moves8Part3161 : MoveTable := (.node moves8Part3157 moves8Part3160)
/-- Generated certificate helper. -/
noncomputable def moves8Part3162 : MoveTable := (.node moves8Part3154 moves8Part3161)
/-- Generated certificate helper. -/
noncomputable def moves8Part3163 : MoveTable := (.node moves8Part3147 moves8Part3162)
/-- Generated certificate helper. -/
noncomputable def moves8Part3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3166 : MoveTable := (.node moves8Part3164 moves8Part3165)
/-- Generated certificate helper. -/
noncomputable def moves8Part3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3169 : MoveTable := (.node moves8Part3167 moves8Part3168)
/-- Generated certificate helper. -/
noncomputable def moves8Part3170 : MoveTable := (.node moves8Part3166 moves8Part3169)
/-- Generated certificate helper. -/
noncomputable def moves8Part3171 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3173 : MoveTable := (.node moves8Part3171 moves8Part3172)
/-- Generated certificate helper. -/
noncomputable def moves8Part3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3176 : MoveTable := (.node moves8Part3174 moves8Part3175)
/-- Generated certificate helper. -/
noncomputable def moves8Part3177 : MoveTable := (.node moves8Part3173 moves8Part3176)
/-- Generated certificate helper. -/
noncomputable def moves8Part3178 : MoveTable := (.node moves8Part3170 moves8Part3177)
/-- Generated certificate helper. -/
noncomputable def moves8Part3179 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3181 : MoveTable := (.node moves8Part3179 moves8Part3180)
/-- Generated certificate helper. -/
noncomputable def moves8Part3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3184 : MoveTable := (.node moves8Part3182 moves8Part3183)
/-- Generated certificate helper. -/
noncomputable def moves8Part3185 : MoveTable := (.node moves8Part3181 moves8Part3184)
/-- Generated certificate helper. -/
noncomputable def moves8Part3186 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3188 : MoveTable := (.node moves8Part3186 moves8Part3187)
/-- Generated certificate helper. -/
noncomputable def moves8Part3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3191 : MoveTable := (.node moves8Part3189 moves8Part3190)
/-- Generated certificate helper. -/
noncomputable def moves8Part3192 : MoveTable := (.node moves8Part3188 moves8Part3191)
/-- Generated certificate helper. -/
noncomputable def moves8Part3193 : MoveTable := (.node moves8Part3185 moves8Part3192)
/-- Generated certificate helper. -/
noncomputable def moves8Part3194 : MoveTable := (.node moves8Part3178 moves8Part3193)
/-- Generated certificate helper. -/
noncomputable def moves8Part3195 : MoveTable := (.node moves8Part3163 moves8Part3194)
/-- Generated certificate helper. -/
noncomputable def moves8Part3196 : MoveTable := (.node moves8Part3132 moves8Part3195)
/-- Generated certificate helper. -/
noncomputable def moves8Part3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3198 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3199 : MoveTable := (.node moves8Part3197 moves8Part3198)
/-- Generated certificate helper. -/
noncomputable def moves8Part3200 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3202 : MoveTable := (.node moves8Part3200 moves8Part3201)
/-- Generated certificate helper. -/
noncomputable def moves8Part3203 : MoveTable := (.node moves8Part3199 moves8Part3202)
/-- Generated certificate helper. -/
noncomputable def moves8Part3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3205 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3206 : MoveTable := (.node moves8Part3204 moves8Part3205)
/-- Generated certificate helper. -/
noncomputable def moves8Part3207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3209 : MoveTable := (.node moves8Part3207 moves8Part3208)
/-- Generated certificate helper. -/
noncomputable def moves8Part3210 : MoveTable := (.node moves8Part3206 moves8Part3209)
/-- Generated certificate helper. -/
noncomputable def moves8Part3211 : MoveTable := (.node moves8Part3203 moves8Part3210)
/-- Generated certificate helper. -/
noncomputable def moves8Part3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3213 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3214 : MoveTable := (.node moves8Part3212 moves8Part3213)
/-- Generated certificate helper. -/
noncomputable def moves8Part3215 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3217 : MoveTable := (.node moves8Part3215 moves8Part3216)
/-- Generated certificate helper. -/
noncomputable def moves8Part3218 : MoveTable := (.node moves8Part3214 moves8Part3217)
/-- Generated certificate helper. -/
noncomputable def moves8Part3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3221 : MoveTable := (.node moves8Part3219 moves8Part3220)
/-- Generated certificate helper. -/
noncomputable def moves8Part3222 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3224 : MoveTable := (.node moves8Part3222 moves8Part3223)
/-- Generated certificate helper. -/
noncomputable def moves8Part3225 : MoveTable := (.node moves8Part3221 moves8Part3224)
/-- Generated certificate helper. -/
noncomputable def moves8Part3226 : MoveTable := (.node moves8Part3218 moves8Part3225)
/-- Generated certificate helper. -/
noncomputable def moves8Part3227 : MoveTable := (.node moves8Part3211 moves8Part3226)
/-- Generated certificate helper. -/
noncomputable def moves8Part3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3230 : MoveTable := (.node moves8Part3228 moves8Part3229)
/-- Generated certificate helper. -/
noncomputable def moves8Part3231 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3233 : MoveTable := (.node moves8Part3231 moves8Part3232)
/-- Generated certificate helper. -/
noncomputable def moves8Part3234 : MoveTable := (.node moves8Part3230 moves8Part3233)
/-- Generated certificate helper. -/
noncomputable def moves8Part3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3237 : MoveTable := (.node moves8Part3235 moves8Part3236)
/-- Generated certificate helper. -/
noncomputable def moves8Part3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3240 : MoveTable := (.node moves8Part3238 moves8Part3239)
/-- Generated certificate helper. -/
noncomputable def moves8Part3241 : MoveTable := (.node moves8Part3237 moves8Part3240)
/-- Generated certificate helper. -/
noncomputable def moves8Part3242 : MoveTable := (.node moves8Part3234 moves8Part3241)
/-- Generated certificate helper. -/
noncomputable def moves8Part3243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3245 : MoveTable := (.node moves8Part3243 moves8Part3244)
/-- Generated certificate helper. -/
noncomputable def moves8Part3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3248 : MoveTable := (.node moves8Part3246 moves8Part3247)
/-- Generated certificate helper. -/
noncomputable def moves8Part3249 : MoveTable := (.node moves8Part3245 moves8Part3248)
/-- Generated certificate helper. -/
noncomputable def moves8Part3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3252 : MoveTable := (.node moves8Part3250 moves8Part3251)
/-- Generated certificate helper. -/
noncomputable def moves8Part3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3255 : MoveTable := (.node moves8Part3253 moves8Part3254)
/-- Generated certificate helper. -/
noncomputable def moves8Part3256 : MoveTable := (.node moves8Part3252 moves8Part3255)
/-- Generated certificate helper. -/
noncomputable def moves8Part3257 : MoveTable := (.node moves8Part3249 moves8Part3256)
/-- Generated certificate helper. -/
noncomputable def moves8Part3258 : MoveTable := (.node moves8Part3242 moves8Part3257)
/-- Generated certificate helper. -/
noncomputable def moves8Part3259 : MoveTable := (.node moves8Part3227 moves8Part3258)
/-- Generated certificate helper. -/
noncomputable def moves8Part3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3261 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3262 : MoveTable := (.node moves8Part3260 moves8Part3261)
/-- Generated certificate helper. -/
noncomputable def moves8Part3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3265 : MoveTable := (.node moves8Part3263 moves8Part3264)
/-- Generated certificate helper. -/
noncomputable def moves8Part3266 : MoveTable := (.node moves8Part3262 moves8Part3265)
/-- Generated certificate helper. -/
noncomputable def moves8Part3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3268 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3269 : MoveTable := (.node moves8Part3267 moves8Part3268)
/-- Generated certificate helper. -/
noncomputable def moves8Part3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3272 : MoveTable := (.node moves8Part3270 moves8Part3271)
/-- Generated certificate helper. -/
noncomputable def moves8Part3273 : MoveTable := (.node moves8Part3269 moves8Part3272)
/-- Generated certificate helper. -/
noncomputable def moves8Part3274 : MoveTable := (.node moves8Part3266 moves8Part3273)
/-- Generated certificate helper. -/
noncomputable def moves8Part3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3277 : MoveTable := (.node moves8Part3275 moves8Part3276)
/-- Generated certificate helper. -/
noncomputable def moves8Part3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3280 : MoveTable := (.node moves8Part3278 moves8Part3279)
/-- Generated certificate helper. -/
noncomputable def moves8Part3281 : MoveTable := (.node moves8Part3277 moves8Part3280)
/-- Generated certificate helper. -/
noncomputable def moves8Part3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3283 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3284 : MoveTable := (.node moves8Part3282 moves8Part3283)
/-- Generated certificate helper. -/
noncomputable def moves8Part3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3287 : MoveTable := (.node moves8Part3285 moves8Part3286)
/-- Generated certificate helper. -/
noncomputable def moves8Part3288 : MoveTable := (.node moves8Part3284 moves8Part3287)
/-- Generated certificate helper. -/
noncomputable def moves8Part3289 : MoveTable := (.node moves8Part3281 moves8Part3288)
/-- Generated certificate helper. -/
noncomputable def moves8Part3290 : MoveTable := (.node moves8Part3274 moves8Part3289)
/-- Generated certificate helper. -/
noncomputable def moves8Part3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3292 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3293 : MoveTable := (.node moves8Part3291 moves8Part3292)
/-- Generated certificate helper. -/
noncomputable def moves8Part3294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3296 : MoveTable := (.node moves8Part3294 moves8Part3295)
/-- Generated certificate helper. -/
noncomputable def moves8Part3297 : MoveTable := (.node moves8Part3293 moves8Part3296)
/-- Generated certificate helper. -/
noncomputable def moves8Part3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3299 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3300 : MoveTable := (.node moves8Part3298 moves8Part3299)
/-- Generated certificate helper. -/
noncomputable def moves8Part3301 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3303 : MoveTable := (.node moves8Part3301 moves8Part3302)
/-- Generated certificate helper. -/
noncomputable def moves8Part3304 : MoveTable := (.node moves8Part3300 moves8Part3303)
/-- Generated certificate helper. -/
noncomputable def moves8Part3305 : MoveTable := (.node moves8Part3297 moves8Part3304)
/-- Generated certificate helper. -/
noncomputable def moves8Part3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3307 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3308 : MoveTable := (.node moves8Part3306 moves8Part3307)
/-- Generated certificate helper. -/
noncomputable def moves8Part3309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3311 : MoveTable := (.node moves8Part3309 moves8Part3310)
/-- Generated certificate helper. -/
noncomputable def moves8Part3312 : MoveTable := (.node moves8Part3308 moves8Part3311)
/-- Generated certificate helper. -/
noncomputable def moves8Part3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3314 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3315 : MoveTable := (.node moves8Part3313 moves8Part3314)
/-- Generated certificate helper. -/
noncomputable def moves8Part3316 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3318 : MoveTable := (.node moves8Part3316 moves8Part3317)
/-- Generated certificate helper. -/
noncomputable def moves8Part3319 : MoveTable := (.node moves8Part3315 moves8Part3318)
/-- Generated certificate helper. -/
noncomputable def moves8Part3320 : MoveTable := (.node moves8Part3312 moves8Part3319)
/-- Generated certificate helper. -/
noncomputable def moves8Part3321 : MoveTable := (.node moves8Part3305 moves8Part3320)
/-- Generated certificate helper. -/
noncomputable def moves8Part3322 : MoveTable := (.node moves8Part3290 moves8Part3321)
/-- Generated certificate helper. -/
noncomputable def moves8Part3323 : MoveTable := (.node moves8Part3259 moves8Part3322)
/-- Generated certificate helper. -/
noncomputable def moves8Part3324 : MoveTable := (.node moves8Part3196 moves8Part3323)
/-- Generated certificate helper. -/
noncomputable def moves8Part3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3326 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3327 : MoveTable := (.node moves8Part3325 moves8Part3326)
/-- Generated certificate helper. -/
noncomputable def moves8Part3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3330 : MoveTable := (.node moves8Part3328 moves8Part3329)
/-- Generated certificate helper. -/
noncomputable def moves8Part3331 : MoveTable := (.node moves8Part3327 moves8Part3330)
/-- Generated certificate helper. -/
noncomputable def moves8Part3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3334 : MoveTable := (.node moves8Part3332 moves8Part3333)
/-- Generated certificate helper. -/
noncomputable def moves8Part3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3337 : MoveTable := (.node moves8Part3335 moves8Part3336)
/-- Generated certificate helper. -/
noncomputable def moves8Part3338 : MoveTable := (.node moves8Part3334 moves8Part3337)
/-- Generated certificate helper. -/
noncomputable def moves8Part3339 : MoveTable := (.node moves8Part3331 moves8Part3338)
/-- Generated certificate helper. -/
noncomputable def moves8Part3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3341 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3342 : MoveTable := (.node moves8Part3340 moves8Part3341)
/-- Generated certificate helper. -/
noncomputable def moves8Part3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3345 : MoveTable := (.node moves8Part3343 moves8Part3344)
/-- Generated certificate helper. -/
noncomputable def moves8Part3346 : MoveTable := (.node moves8Part3342 moves8Part3345)
/-- Generated certificate helper. -/
noncomputable def moves8Part3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3349 : MoveTable := (.node moves8Part3347 moves8Part3348)
/-- Generated certificate helper. -/
noncomputable def moves8Part3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3352 : MoveTable := (.node moves8Part3350 moves8Part3351)
/-- Generated certificate helper. -/
noncomputable def moves8Part3353 : MoveTable := (.node moves8Part3349 moves8Part3352)
/-- Generated certificate helper. -/
noncomputable def moves8Part3354 : MoveTable := (.node moves8Part3346 moves8Part3353)
/-- Generated certificate helper. -/
noncomputable def moves8Part3355 : MoveTable := (.node moves8Part3339 moves8Part3354)
/-- Generated certificate helper. -/
noncomputable def moves8Part3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3357 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3358 : MoveTable := (.node moves8Part3356 moves8Part3357)
/-- Generated certificate helper. -/
noncomputable def moves8Part3359 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3361 : MoveTable := (.node moves8Part3359 moves8Part3360)
/-- Generated certificate helper. -/
noncomputable def moves8Part3362 : MoveTable := (.node moves8Part3358 moves8Part3361)
/-- Generated certificate helper. -/
noncomputable def moves8Part3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3365 : MoveTable := (.node moves8Part3363 moves8Part3364)
/-- Generated certificate helper. -/
noncomputable def moves8Part3366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3368 : MoveTable := (.node moves8Part3366 moves8Part3367)
/-- Generated certificate helper. -/
noncomputable def moves8Part3369 : MoveTable := (.node moves8Part3365 moves8Part3368)
/-- Generated certificate helper. -/
noncomputable def moves8Part3370 : MoveTable := (.node moves8Part3362 moves8Part3369)
/-- Generated certificate helper. -/
noncomputable def moves8Part3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3372 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3373 : MoveTable := (.node moves8Part3371 moves8Part3372)
/-- Generated certificate helper. -/
noncomputable def moves8Part3374 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3376 : MoveTable := (.node moves8Part3374 moves8Part3375)
/-- Generated certificate helper. -/
noncomputable def moves8Part3377 : MoveTable := (.node moves8Part3373 moves8Part3376)
/-- Generated certificate helper. -/
noncomputable def moves8Part3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3380 : MoveTable := (.node moves8Part3378 moves8Part3379)
/-- Generated certificate helper. -/
noncomputable def moves8Part3381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3383 : MoveTable := (.node moves8Part3381 moves8Part3382)
/-- Generated certificate helper. -/
noncomputable def moves8Part3384 : MoveTable := (.node moves8Part3380 moves8Part3383)
/-- Generated certificate helper. -/
noncomputable def moves8Part3385 : MoveTable := (.node moves8Part3377 moves8Part3384)
/-- Generated certificate helper. -/
noncomputable def moves8Part3386 : MoveTable := (.node moves8Part3370 moves8Part3385)
/-- Generated certificate helper. -/
noncomputable def moves8Part3387 : MoveTable := (.node moves8Part3355 moves8Part3386)
/-- Generated certificate helper. -/
noncomputable def moves8Part3388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3390 : MoveTable := (.node moves8Part3388 moves8Part3389)
/-- Generated certificate helper. -/
noncomputable def moves8Part3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3393 : MoveTable := (.node moves8Part3391 moves8Part3392)
/-- Generated certificate helper. -/
noncomputable def moves8Part3394 : MoveTable := (.node moves8Part3390 moves8Part3393)
/-- Generated certificate helper. -/
noncomputable def moves8Part3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3397 : MoveTable := (.node moves8Part3395 moves8Part3396)
/-- Generated certificate helper. -/
noncomputable def moves8Part3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3400 : MoveTable := (.node moves8Part3398 moves8Part3399)
/-- Generated certificate helper. -/
noncomputable def moves8Part3401 : MoveTable := (.node moves8Part3397 moves8Part3400)
/-- Generated certificate helper. -/
noncomputable def moves8Part3402 : MoveTable := (.node moves8Part3394 moves8Part3401)
/-- Generated certificate helper. -/
noncomputable def moves8Part3403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3405 : MoveTable := (.node moves8Part3403 moves8Part3404)
/-- Generated certificate helper. -/
noncomputable def moves8Part3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3407 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3408 : MoveTable := (.node moves8Part3406 moves8Part3407)
/-- Generated certificate helper. -/
noncomputable def moves8Part3409 : MoveTable := (.node moves8Part3405 moves8Part3408)
/-- Generated certificate helper. -/
noncomputable def moves8Part3410 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3412 : MoveTable := (.node moves8Part3410 moves8Part3411)
/-- Generated certificate helper. -/
noncomputable def moves8Part3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3415 : MoveTable := (.node moves8Part3413 moves8Part3414)
/-- Generated certificate helper. -/
noncomputable def moves8Part3416 : MoveTable := (.node moves8Part3412 moves8Part3415)
/-- Generated certificate helper. -/
noncomputable def moves8Part3417 : MoveTable := (.node moves8Part3409 moves8Part3416)
/-- Generated certificate helper. -/
noncomputable def moves8Part3418 : MoveTable := (.node moves8Part3402 moves8Part3417)
/-- Generated certificate helper. -/
noncomputable def moves8Part3419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3421 : MoveTable := (.node moves8Part3419 moves8Part3420)
/-- Generated certificate helper. -/
noncomputable def moves8Part3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3423 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3424 : MoveTable := (.node moves8Part3422 moves8Part3423)
/-- Generated certificate helper. -/
noncomputable def moves8Part3425 : MoveTable := (.node moves8Part3421 moves8Part3424)
/-- Generated certificate helper. -/
noncomputable def moves8Part3426 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3428 : MoveTable := (.node moves8Part3426 moves8Part3427)
/-- Generated certificate helper. -/
noncomputable def moves8Part3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3430 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3431 : MoveTable := (.node moves8Part3429 moves8Part3430)
/-- Generated certificate helper. -/
noncomputable def moves8Part3432 : MoveTable := (.node moves8Part3428 moves8Part3431)
/-- Generated certificate helper. -/
noncomputable def moves8Part3433 : MoveTable := (.node moves8Part3425 moves8Part3432)
/-- Generated certificate helper. -/
noncomputable def moves8Part3434 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3436 : MoveTable := (.node moves8Part3434 moves8Part3435)
/-- Generated certificate helper. -/
noncomputable def moves8Part3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3438 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3439 : MoveTable := (.node moves8Part3437 moves8Part3438)
/-- Generated certificate helper. -/
noncomputable def moves8Part3440 : MoveTable := (.node moves8Part3436 moves8Part3439)
/-- Generated certificate helper. -/
noncomputable def moves8Part3441 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3443 : MoveTable := (.node moves8Part3441 moves8Part3442)
/-- Generated certificate helper. -/
noncomputable def moves8Part3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3445 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3446 : MoveTable := (.node moves8Part3444 moves8Part3445)
/-- Generated certificate helper. -/
noncomputable def moves8Part3447 : MoveTable := (.node moves8Part3443 moves8Part3446)
/-- Generated certificate helper. -/
noncomputable def moves8Part3448 : MoveTable := (.node moves8Part3440 moves8Part3447)
/-- Generated certificate helper. -/
noncomputable def moves8Part3449 : MoveTable := (.node moves8Part3433 moves8Part3448)
/-- Generated certificate helper. -/
noncomputable def moves8Part3450 : MoveTable := (.node moves8Part3418 moves8Part3449)
/-- Generated certificate helper. -/
noncomputable def moves8Part3451 : MoveTable := (.node moves8Part3387 moves8Part3450)
/-- Generated certificate helper. -/
noncomputable def moves8Part3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3454 : MoveTable := (.node moves8Part3452 moves8Part3453)
/-- Generated certificate helper. -/
noncomputable def moves8Part3455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3457 : MoveTable := (.node moves8Part3455 moves8Part3456)
/-- Generated certificate helper. -/
noncomputable def moves8Part3458 : MoveTable := (.node moves8Part3454 moves8Part3457)
/-- Generated certificate helper. -/
noncomputable def moves8Part3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3460 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3461 : MoveTable := (.node moves8Part3459 moves8Part3460)
/-- Generated certificate helper. -/
noncomputable def moves8Part3462 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3464 : MoveTable := (.node moves8Part3462 moves8Part3463)
/-- Generated certificate helper. -/
noncomputable def moves8Part3465 : MoveTable := (.node moves8Part3461 moves8Part3464)
/-- Generated certificate helper. -/
noncomputable def moves8Part3466 : MoveTable := (.node moves8Part3458 moves8Part3465)
/-- Generated certificate helper. -/
noncomputable def moves8Part3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3469 : MoveTable := (.node moves8Part3467 moves8Part3468)
/-- Generated certificate helper. -/
noncomputable def moves8Part3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3472 : MoveTable := (.node moves8Part3470 moves8Part3471)
/-- Generated certificate helper. -/
noncomputable def moves8Part3473 : MoveTable := (.node moves8Part3469 moves8Part3472)
/-- Generated certificate helper. -/
noncomputable def moves8Part3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3475 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3476 : MoveTable := (.node moves8Part3474 moves8Part3475)
/-- Generated certificate helper. -/
noncomputable def moves8Part3477 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3479 : MoveTable := (.node moves8Part3477 moves8Part3478)
/-- Generated certificate helper. -/
noncomputable def moves8Part3480 : MoveTable := (.node moves8Part3476 moves8Part3479)
/-- Generated certificate helper. -/
noncomputable def moves8Part3481 : MoveTable := (.node moves8Part3473 moves8Part3480)
/-- Generated certificate helper. -/
noncomputable def moves8Part3482 : MoveTable := (.node moves8Part3466 moves8Part3481)
/-- Generated certificate helper. -/
noncomputable def moves8Part3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3485 : MoveTable := (.node moves8Part3483 moves8Part3484)
/-- Generated certificate helper. -/
noncomputable def moves8Part3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3488 : MoveTable := (.node moves8Part3486 moves8Part3487)
/-- Generated certificate helper. -/
noncomputable def moves8Part3489 : MoveTable := (.node moves8Part3485 moves8Part3488)
/-- Generated certificate helper. -/
noncomputable def moves8Part3490 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3492 : MoveTable := (.node moves8Part3490 moves8Part3491)
/-- Generated certificate helper. -/
noncomputable def moves8Part3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3495 : MoveTable := (.node moves8Part3493 moves8Part3494)
/-- Generated certificate helper. -/
noncomputable def moves8Part3496 : MoveTable := (.node moves8Part3492 moves8Part3495)
/-- Generated certificate helper. -/
noncomputable def moves8Part3497 : MoveTable := (.node moves8Part3489 moves8Part3496)
/-- Generated certificate helper. -/
noncomputable def moves8Part3498 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3500 : MoveTable := (.node moves8Part3498 moves8Part3499)
/-- Generated certificate helper. -/
noncomputable def moves8Part3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3503 : MoveTable := (.node moves8Part3501 moves8Part3502)
/-- Generated certificate helper. -/
noncomputable def moves8Part3504 : MoveTable := (.node moves8Part3500 moves8Part3503)
/-- Generated certificate helper. -/
noncomputable def moves8Part3505 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3507 : MoveTable := (.node moves8Part3505 moves8Part3506)
/-- Generated certificate helper. -/
noncomputable def moves8Part3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3510 : MoveTable := (.node moves8Part3508 moves8Part3509)
/-- Generated certificate helper. -/
noncomputable def moves8Part3511 : MoveTable := (.node moves8Part3507 moves8Part3510)
/-- Generated certificate helper. -/
noncomputable def moves8Part3512 : MoveTable := (.node moves8Part3504 moves8Part3511)
/-- Generated certificate helper. -/
noncomputable def moves8Part3513 : MoveTable := (.node moves8Part3497 moves8Part3512)
/-- Generated certificate helper. -/
noncomputable def moves8Part3514 : MoveTable := (.node moves8Part3482 moves8Part3513)
/-- Generated certificate helper. -/
noncomputable def moves8Part3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3516 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3517 : MoveTable := (.node moves8Part3515 moves8Part3516)
/-- Generated certificate helper. -/
noncomputable def moves8Part3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3520 : MoveTable := (.node moves8Part3518 moves8Part3519)
/-- Generated certificate helper. -/
noncomputable def moves8Part3521 : MoveTable := (.node moves8Part3517 moves8Part3520)
/-- Generated certificate helper. -/
noncomputable def moves8Part3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3523 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3524 : MoveTable := (.node moves8Part3522 moves8Part3523)
/-- Generated certificate helper. -/
noncomputable def moves8Part3525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3527 : MoveTable := (.node moves8Part3525 moves8Part3526)
/-- Generated certificate helper. -/
noncomputable def moves8Part3528 : MoveTable := (.node moves8Part3524 moves8Part3527)
/-- Generated certificate helper. -/
noncomputable def moves8Part3529 : MoveTable := (.node moves8Part3521 moves8Part3528)
/-- Generated certificate helper. -/
noncomputable def moves8Part3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3531 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3532 : MoveTable := (.node moves8Part3530 moves8Part3531)
/-- Generated certificate helper. -/
noncomputable def moves8Part3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3535 : MoveTable := (.node moves8Part3533 moves8Part3534)
/-- Generated certificate helper. -/
noncomputable def moves8Part3536 : MoveTable := (.node moves8Part3532 moves8Part3535)
/-- Generated certificate helper. -/
noncomputable def moves8Part3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3539 : MoveTable := (.node moves8Part3537 moves8Part3538)
/-- Generated certificate helper. -/
noncomputable def moves8Part3540 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3542 : MoveTable := (.node moves8Part3540 moves8Part3541)
/-- Generated certificate helper. -/
noncomputable def moves8Part3543 : MoveTable := (.node moves8Part3539 moves8Part3542)
/-- Generated certificate helper. -/
noncomputable def moves8Part3544 : MoveTable := (.node moves8Part3536 moves8Part3543)
/-- Generated certificate helper. -/
noncomputable def moves8Part3545 : MoveTable := (.node moves8Part3529 moves8Part3544)
/-- Generated certificate helper. -/
noncomputable def moves8Part3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3547 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3548 : MoveTable := (.node moves8Part3546 moves8Part3547)
/-- Generated certificate helper. -/
noncomputable def moves8Part3549 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3551 : MoveTable := (.node moves8Part3549 moves8Part3550)
/-- Generated certificate helper. -/
noncomputable def moves8Part3552 : MoveTable := (.node moves8Part3548 moves8Part3551)
/-- Generated certificate helper. -/
noncomputable def moves8Part3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3555 : MoveTable := (.node moves8Part3553 moves8Part3554)
/-- Generated certificate helper. -/
noncomputable def moves8Part3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3558 : MoveTable := (.node moves8Part3556 moves8Part3557)
/-- Generated certificate helper. -/
noncomputable def moves8Part3559 : MoveTable := (.node moves8Part3555 moves8Part3558)
/-- Generated certificate helper. -/
noncomputable def moves8Part3560 : MoveTable := (.node moves8Part3552 moves8Part3559)
/-- Generated certificate helper. -/
noncomputable def moves8Part3561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3562 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3563 : MoveTable := (.node moves8Part3561 moves8Part3562)
/-- Generated certificate helper. -/
noncomputable def moves8Part3564 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3566 : MoveTable := (.node moves8Part3564 moves8Part3565)
/-- Generated certificate helper. -/
noncomputable def moves8Part3567 : MoveTable := (.node moves8Part3563 moves8Part3566)
/-- Generated certificate helper. -/
noncomputable def moves8Part3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3570 : MoveTable := (.node moves8Part3568 moves8Part3569)
/-- Generated certificate helper. -/
noncomputable def moves8Part3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3573 : MoveTable := (.node moves8Part3571 moves8Part3572)
/-- Generated certificate helper. -/
noncomputable def moves8Part3574 : MoveTable := (.node moves8Part3570 moves8Part3573)
/-- Generated certificate helper. -/
noncomputable def moves8Part3575 : MoveTable := (.node moves8Part3567 moves8Part3574)
/-- Generated certificate helper. -/
noncomputable def moves8Part3576 : MoveTable := (.node moves8Part3560 moves8Part3575)
/-- Generated certificate helper. -/
noncomputable def moves8Part3577 : MoveTable := (.node moves8Part3545 moves8Part3576)
/-- Generated certificate helper. -/
noncomputable def moves8Part3578 : MoveTable := (.node moves8Part3514 moves8Part3577)
/-- Generated certificate helper. -/
noncomputable def moves8Part3579 : MoveTable := (.node moves8Part3451 moves8Part3578)
/-- Generated certificate helper. -/
noncomputable def moves8Part3580 : MoveTable := (.node moves8Part3324 moves8Part3579)
/-- Generated certificate helper. -/
noncomputable def moves8Part3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3583 : MoveTable := (.node moves8Part3581 moves8Part3582)
/-- Generated certificate helper. -/
noncomputable def moves8Part3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3586 : MoveTable := (.node moves8Part3584 moves8Part3585)
/-- Generated certificate helper. -/
noncomputable def moves8Part3587 : MoveTable := (.node moves8Part3583 moves8Part3586)
/-- Generated certificate helper. -/
noncomputable def moves8Part3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3589 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3590 : MoveTable := (.node moves8Part3588 moves8Part3589)
/-- Generated certificate helper. -/
noncomputable def moves8Part3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3593 : MoveTable := (.node moves8Part3591 moves8Part3592)
/-- Generated certificate helper. -/
noncomputable def moves8Part3594 : MoveTable := (.node moves8Part3590 moves8Part3593)
/-- Generated certificate helper. -/
noncomputable def moves8Part3595 : MoveTable := (.node moves8Part3587 moves8Part3594)
/-- Generated certificate helper. -/
noncomputable def moves8Part3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3598 : MoveTable := (.node moves8Part3596 moves8Part3597)
/-- Generated certificate helper. -/
noncomputable def moves8Part3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3601 : MoveTable := (.node moves8Part3599 moves8Part3600)
/-- Generated certificate helper. -/
noncomputable def moves8Part3602 : MoveTable := (.node moves8Part3598 moves8Part3601)
/-- Generated certificate helper. -/
noncomputable def moves8Part3603 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3604 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3605 : MoveTable := (.node moves8Part3603 moves8Part3604)
/-- Generated certificate helper. -/
noncomputable def moves8Part3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3608 : MoveTable := (.node moves8Part3606 moves8Part3607)
/-- Generated certificate helper. -/
noncomputable def moves8Part3609 : MoveTable := (.node moves8Part3605 moves8Part3608)
/-- Generated certificate helper. -/
noncomputable def moves8Part3610 : MoveTable := (.node moves8Part3602 moves8Part3609)
/-- Generated certificate helper. -/
noncomputable def moves8Part3611 : MoveTable := (.node moves8Part3595 moves8Part3610)
/-- Generated certificate helper. -/
noncomputable def moves8Part3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3614 : MoveTable := (.node moves8Part3612 moves8Part3613)
/-- Generated certificate helper. -/
noncomputable def moves8Part3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3617 : MoveTable := (.node moves8Part3615 moves8Part3616)
/-- Generated certificate helper. -/
noncomputable def moves8Part3618 : MoveTable := (.node moves8Part3614 moves8Part3617)
/-- Generated certificate helper. -/
noncomputable def moves8Part3619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3621 : MoveTable := (.node moves8Part3619 moves8Part3620)
/-- Generated certificate helper. -/
noncomputable def moves8Part3622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3624 : MoveTable := (.node moves8Part3622 moves8Part3623)
/-- Generated certificate helper. -/
noncomputable def moves8Part3625 : MoveTable := (.node moves8Part3621 moves8Part3624)
/-- Generated certificate helper. -/
noncomputable def moves8Part3626 : MoveTable := (.node moves8Part3618 moves8Part3625)
/-- Generated certificate helper. -/
noncomputable def moves8Part3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3629 : MoveTable := (.node moves8Part3627 moves8Part3628)
/-- Generated certificate helper. -/
noncomputable def moves8Part3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3632 : MoveTable := (.node moves8Part3630 moves8Part3631)
/-- Generated certificate helper. -/
noncomputable def moves8Part3633 : MoveTable := (.node moves8Part3629 moves8Part3632)
/-- Generated certificate helper. -/
noncomputable def moves8Part3634 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3635 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3636 : MoveTable := (.node moves8Part3634 moves8Part3635)
/-- Generated certificate helper. -/
noncomputable def moves8Part3637 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3639 : MoveTable := (.node moves8Part3637 moves8Part3638)
/-- Generated certificate helper. -/
noncomputable def moves8Part3640 : MoveTable := (.node moves8Part3636 moves8Part3639)
/-- Generated certificate helper. -/
noncomputable def moves8Part3641 : MoveTable := (.node moves8Part3633 moves8Part3640)
/-- Generated certificate helper. -/
noncomputable def moves8Part3642 : MoveTable := (.node moves8Part3626 moves8Part3641)
/-- Generated certificate helper. -/
noncomputable def moves8Part3643 : MoveTable := (.node moves8Part3611 moves8Part3642)
/-- Generated certificate helper. -/
noncomputable def moves8Part3644 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3646 : MoveTable := (.node moves8Part3644 moves8Part3645)
/-- Generated certificate helper. -/
noncomputable def moves8Part3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3649 : MoveTable := (.node moves8Part3647 moves8Part3648)
/-- Generated certificate helper. -/
noncomputable def moves8Part3650 : MoveTable := (.node moves8Part3646 moves8Part3649)
/-- Generated certificate helper. -/
noncomputable def moves8Part3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3653 : MoveTable := (.node moves8Part3651 moves8Part3652)
/-- Generated certificate helper. -/
noncomputable def moves8Part3654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3656 : MoveTable := (.node moves8Part3654 moves8Part3655)
/-- Generated certificate helper. -/
noncomputable def moves8Part3657 : MoveTable := (.node moves8Part3653 moves8Part3656)
/-- Generated certificate helper. -/
noncomputable def moves8Part3658 : MoveTable := (.node moves8Part3650 moves8Part3657)
/-- Generated certificate helper. -/
noncomputable def moves8Part3659 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3661 : MoveTable := (.node moves8Part3659 moves8Part3660)
/-- Generated certificate helper. -/
noncomputable def moves8Part3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3664 : MoveTable := (.node moves8Part3662 moves8Part3663)
/-- Generated certificate helper. -/
noncomputable def moves8Part3665 : MoveTable := (.node moves8Part3661 moves8Part3664)
/-- Generated certificate helper. -/
noncomputable def moves8Part3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3668 : MoveTable := (.node moves8Part3666 moves8Part3667)
/-- Generated certificate helper. -/
noncomputable def moves8Part3669 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3671 : MoveTable := (.node moves8Part3669 moves8Part3670)
/-- Generated certificate helper. -/
noncomputable def moves8Part3672 : MoveTable := (.node moves8Part3668 moves8Part3671)
/-- Generated certificate helper. -/
noncomputable def moves8Part3673 : MoveTable := (.node moves8Part3665 moves8Part3672)
/-- Generated certificate helper. -/
noncomputable def moves8Part3674 : MoveTable := (.node moves8Part3658 moves8Part3673)
/-- Generated certificate helper. -/
noncomputable def moves8Part3675 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3677 : MoveTable := (.node moves8Part3675 moves8Part3676)
/-- Generated certificate helper. -/
noncomputable def moves8Part3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3680 : MoveTable := (.node moves8Part3678 moves8Part3679)
/-- Generated certificate helper. -/
noncomputable def moves8Part3681 : MoveTable := (.node moves8Part3677 moves8Part3680)
/-- Generated certificate helper. -/
noncomputable def moves8Part3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3684 : MoveTable := (.node moves8Part3682 moves8Part3683)
/-- Generated certificate helper. -/
noncomputable def moves8Part3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3686 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3687 : MoveTable := (.node moves8Part3685 moves8Part3686)
/-- Generated certificate helper. -/
noncomputable def moves8Part3688 : MoveTable := (.node moves8Part3684 moves8Part3687)
/-- Generated certificate helper. -/
noncomputable def moves8Part3689 : MoveTable := (.node moves8Part3681 moves8Part3688)
/-- Generated certificate helper. -/
noncomputable def moves8Part3690 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3692 : MoveTable := (.node moves8Part3690 moves8Part3691)
/-- Generated certificate helper. -/
noncomputable def moves8Part3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3695 : MoveTable := (.node moves8Part3693 moves8Part3694)
/-- Generated certificate helper. -/
noncomputable def moves8Part3696 : MoveTable := (.node moves8Part3692 moves8Part3695)
/-- Generated certificate helper. -/
noncomputable def moves8Part3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3699 : MoveTable := (.node moves8Part3697 moves8Part3698)
/-- Generated certificate helper. -/
noncomputable def moves8Part3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3701 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3702 : MoveTable := (.node moves8Part3700 moves8Part3701)
/-- Generated certificate helper. -/
noncomputable def moves8Part3703 : MoveTable := (.node moves8Part3699 moves8Part3702)
/-- Generated certificate helper. -/
noncomputable def moves8Part3704 : MoveTable := (.node moves8Part3696 moves8Part3703)
/-- Generated certificate helper. -/
noncomputable def moves8Part3705 : MoveTable := (.node moves8Part3689 moves8Part3704)
/-- Generated certificate helper. -/
noncomputable def moves8Part3706 : MoveTable := (.node moves8Part3674 moves8Part3705)
/-- Generated certificate helper. -/
noncomputable def moves8Part3707 : MoveTable := (.node moves8Part3643 moves8Part3706)
/-- Generated certificate helper. -/
noncomputable def moves8Part3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3709 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3710 : MoveTable := (.node moves8Part3708 moves8Part3709)
/-- Generated certificate helper. -/
noncomputable def moves8Part3711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3713 : MoveTable := (.node moves8Part3711 moves8Part3712)
/-- Generated certificate helper. -/
noncomputable def moves8Part3714 : MoveTable := (.node moves8Part3710 moves8Part3713)
/-- Generated certificate helper. -/
noncomputable def moves8Part3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3717 : MoveTable := (.node moves8Part3715 moves8Part3716)
/-- Generated certificate helper. -/
noncomputable def moves8Part3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3720 : MoveTable := (.node moves8Part3718 moves8Part3719)
/-- Generated certificate helper. -/
noncomputable def moves8Part3721 : MoveTable := (.node moves8Part3717 moves8Part3720)
/-- Generated certificate helper. -/
noncomputable def moves8Part3722 : MoveTable := (.node moves8Part3714 moves8Part3721)
/-- Generated certificate helper. -/
noncomputable def moves8Part3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3725 : MoveTable := (.node moves8Part3723 moves8Part3724)
/-- Generated certificate helper. -/
noncomputable def moves8Part3726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3728 : MoveTable := (.node moves8Part3726 moves8Part3727)
/-- Generated certificate helper. -/
noncomputable def moves8Part3729 : MoveTable := (.node moves8Part3725 moves8Part3728)
/-- Generated certificate helper. -/
noncomputable def moves8Part3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3732 : MoveTable := (.node moves8Part3730 moves8Part3731)
/-- Generated certificate helper. -/
noncomputable def moves8Part3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3735 : MoveTable := (.node moves8Part3733 moves8Part3734)
/-- Generated certificate helper. -/
noncomputable def moves8Part3736 : MoveTable := (.node moves8Part3732 moves8Part3735)
/-- Generated certificate helper. -/
noncomputable def moves8Part3737 : MoveTable := (.node moves8Part3729 moves8Part3736)
/-- Generated certificate helper. -/
noncomputable def moves8Part3738 : MoveTable := (.node moves8Part3722 moves8Part3737)
/-- Generated certificate helper. -/
noncomputable def moves8Part3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3741 : MoveTable := (.node moves8Part3739 moves8Part3740)
/-- Generated certificate helper. -/
noncomputable def moves8Part3742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3743 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3744 : MoveTable := (.node moves8Part3742 moves8Part3743)
/-- Generated certificate helper. -/
noncomputable def moves8Part3745 : MoveTable := (.node moves8Part3741 moves8Part3744)
/-- Generated certificate helper. -/
noncomputable def moves8Part3746 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3748 : MoveTable := (.node moves8Part3746 moves8Part3747)
/-- Generated certificate helper. -/
noncomputable def moves8Part3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3751 : MoveTable := (.node moves8Part3749 moves8Part3750)
/-- Generated certificate helper. -/
noncomputable def moves8Part3752 : MoveTable := (.node moves8Part3748 moves8Part3751)
/-- Generated certificate helper. -/
noncomputable def moves8Part3753 : MoveTable := (.node moves8Part3745 moves8Part3752)
/-- Generated certificate helper. -/
noncomputable def moves8Part3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3756 : MoveTable := (.node moves8Part3754 moves8Part3755)
/-- Generated certificate helper. -/
noncomputable def moves8Part3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3758 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3759 : MoveTable := (.node moves8Part3757 moves8Part3758)
/-- Generated certificate helper. -/
noncomputable def moves8Part3760 : MoveTable := (.node moves8Part3756 moves8Part3759)
/-- Generated certificate helper. -/
noncomputable def moves8Part3761 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3763 : MoveTable := (.node moves8Part3761 moves8Part3762)
/-- Generated certificate helper. -/
noncomputable def moves8Part3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3766 : MoveTable := (.node moves8Part3764 moves8Part3765)
/-- Generated certificate helper. -/
noncomputable def moves8Part3767 : MoveTable := (.node moves8Part3763 moves8Part3766)
/-- Generated certificate helper. -/
noncomputable def moves8Part3768 : MoveTable := (.node moves8Part3760 moves8Part3767)
/-- Generated certificate helper. -/
noncomputable def moves8Part3769 : MoveTable := (.node moves8Part3753 moves8Part3768)
/-- Generated certificate helper. -/
noncomputable def moves8Part3770 : MoveTable := (.node moves8Part3738 moves8Part3769)
/-- Generated certificate helper. -/
noncomputable def moves8Part3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3773 : MoveTable := (.node moves8Part3771 moves8Part3772)
/-- Generated certificate helper. -/
noncomputable def moves8Part3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3776 : MoveTable := (.node moves8Part3774 moves8Part3775)
/-- Generated certificate helper. -/
noncomputable def moves8Part3777 : MoveTable := (.node moves8Part3773 moves8Part3776)
/-- Generated certificate helper. -/
noncomputable def moves8Part3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3779 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3780 : MoveTable := (.node moves8Part3778 moves8Part3779)
/-- Generated certificate helper. -/
noncomputable def moves8Part3781 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3783 : MoveTable := (.node moves8Part3781 moves8Part3782)
/-- Generated certificate helper. -/
noncomputable def moves8Part3784 : MoveTable := (.node moves8Part3780 moves8Part3783)
/-- Generated certificate helper. -/
noncomputable def moves8Part3785 : MoveTable := (.node moves8Part3777 moves8Part3784)
/-- Generated certificate helper. -/
noncomputable def moves8Part3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3788 : MoveTable := (.node moves8Part3786 moves8Part3787)
/-- Generated certificate helper. -/
noncomputable def moves8Part3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3791 : MoveTable := (.node moves8Part3789 moves8Part3790)
/-- Generated certificate helper. -/
noncomputable def moves8Part3792 : MoveTable := (.node moves8Part3788 moves8Part3791)
/-- Generated certificate helper. -/
noncomputable def moves8Part3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3794 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3795 : MoveTable := (.node moves8Part3793 moves8Part3794)
/-- Generated certificate helper. -/
noncomputable def moves8Part3796 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3798 : MoveTable := (.node moves8Part3796 moves8Part3797)
/-- Generated certificate helper. -/
noncomputable def moves8Part3799 : MoveTable := (.node moves8Part3795 moves8Part3798)
/-- Generated certificate helper. -/
noncomputable def moves8Part3800 : MoveTable := (.node moves8Part3792 moves8Part3799)
/-- Generated certificate helper. -/
noncomputable def moves8Part3801 : MoveTable := (.node moves8Part3785 moves8Part3800)
/-- Generated certificate helper. -/
noncomputable def moves8Part3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3804 : MoveTable := (.node moves8Part3802 moves8Part3803)
/-- Generated certificate helper. -/
noncomputable def moves8Part3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3807 : MoveTable := (.node moves8Part3805 moves8Part3806)
/-- Generated certificate helper. -/
noncomputable def moves8Part3808 : MoveTable := (.node moves8Part3804 moves8Part3807)
/-- Generated certificate helper. -/
noncomputable def moves8Part3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3810 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3811 : MoveTable := (.node moves8Part3809 moves8Part3810)
/-- Generated certificate helper. -/
noncomputable def moves8Part3812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3814 : MoveTable := (.node moves8Part3812 moves8Part3813)
/-- Generated certificate helper. -/
noncomputable def moves8Part3815 : MoveTable := (.node moves8Part3811 moves8Part3814)
/-- Generated certificate helper. -/
noncomputable def moves8Part3816 : MoveTable := (.node moves8Part3808 moves8Part3815)
/-- Generated certificate helper. -/
noncomputable def moves8Part3817 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3819 : MoveTable := (.node moves8Part3817 moves8Part3818)
/-- Generated certificate helper. -/
noncomputable def moves8Part3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3822 : MoveTable := (.node moves8Part3820 moves8Part3821)
/-- Generated certificate helper. -/
noncomputable def moves8Part3823 : MoveTable := (.node moves8Part3819 moves8Part3822)
/-- Generated certificate helper. -/
noncomputable def moves8Part3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3825 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3826 : MoveTable := (.node moves8Part3824 moves8Part3825)
/-- Generated certificate helper. -/
noncomputable def moves8Part3827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3829 : MoveTable := (.node moves8Part3827 moves8Part3828)
/-- Generated certificate helper. -/
noncomputable def moves8Part3830 : MoveTable := (.node moves8Part3826 moves8Part3829)
/-- Generated certificate helper. -/
noncomputable def moves8Part3831 : MoveTable := (.node moves8Part3823 moves8Part3830)
/-- Generated certificate helper. -/
noncomputable def moves8Part3832 : MoveTable := (.node moves8Part3816 moves8Part3831)
/-- Generated certificate helper. -/
noncomputable def moves8Part3833 : MoveTable := (.node moves8Part3801 moves8Part3832)
/-- Generated certificate helper. -/
noncomputable def moves8Part3834 : MoveTable := (.node moves8Part3770 moves8Part3833)
/-- Generated certificate helper. -/
noncomputable def moves8Part3835 : MoveTable := (.node moves8Part3707 moves8Part3834)
/-- Generated certificate helper. -/
noncomputable def moves8Part3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3837 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3838 : MoveTable := (.node moves8Part3836 moves8Part3837)
/-- Generated certificate helper. -/
noncomputable def moves8Part3839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3841 : MoveTable := (.node moves8Part3839 moves8Part3840)
/-- Generated certificate helper. -/
noncomputable def moves8Part3842 : MoveTable := (.node moves8Part3838 moves8Part3841)
/-- Generated certificate helper. -/
noncomputable def moves8Part3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3845 : MoveTable := (.node moves8Part3843 moves8Part3844)
/-- Generated certificate helper. -/
noncomputable def moves8Part3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3848 : MoveTable := (.node moves8Part3846 moves8Part3847)
/-- Generated certificate helper. -/
noncomputable def moves8Part3849 : MoveTable := (.node moves8Part3845 moves8Part3848)
/-- Generated certificate helper. -/
noncomputable def moves8Part3850 : MoveTable := (.node moves8Part3842 moves8Part3849)
/-- Generated certificate helper. -/
noncomputable def moves8Part3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3853 : MoveTable := (.node moves8Part3851 moves8Part3852)
/-- Generated certificate helper. -/
noncomputable def moves8Part3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3856 : MoveTable := (.node moves8Part3854 moves8Part3855)
/-- Generated certificate helper. -/
noncomputable def moves8Part3857 : MoveTable := (.node moves8Part3853 moves8Part3856)
/-- Generated certificate helper. -/
noncomputable def moves8Part3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3860 : MoveTable := (.node moves8Part3858 moves8Part3859)
/-- Generated certificate helper. -/
noncomputable def moves8Part3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3863 : MoveTable := (.node moves8Part3861 moves8Part3862)
/-- Generated certificate helper. -/
noncomputable def moves8Part3864 : MoveTable := (.node moves8Part3860 moves8Part3863)
/-- Generated certificate helper. -/
noncomputable def moves8Part3865 : MoveTable := (.node moves8Part3857 moves8Part3864)
/-- Generated certificate helper. -/
noncomputable def moves8Part3866 : MoveTable := (.node moves8Part3850 moves8Part3865)
/-- Generated certificate helper. -/
noncomputable def moves8Part3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3869 : MoveTable := (.node moves8Part3867 moves8Part3868)
/-- Generated certificate helper. -/
noncomputable def moves8Part3870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3872 : MoveTable := (.node moves8Part3870 moves8Part3871)
/-- Generated certificate helper. -/
noncomputable def moves8Part3873 : MoveTable := (.node moves8Part3869 moves8Part3872)
/-- Generated certificate helper. -/
noncomputable def moves8Part3874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3876 : MoveTable := (.node moves8Part3874 moves8Part3875)
/-- Generated certificate helper. -/
noncomputable def moves8Part3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3879 : MoveTable := (.node moves8Part3877 moves8Part3878)
/-- Generated certificate helper. -/
noncomputable def moves8Part3880 : MoveTable := (.node moves8Part3876 moves8Part3879)
/-- Generated certificate helper. -/
noncomputable def moves8Part3881 : MoveTable := (.node moves8Part3873 moves8Part3880)
/-- Generated certificate helper. -/
noncomputable def moves8Part3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3884 : MoveTable := (.node moves8Part3882 moves8Part3883)
/-- Generated certificate helper. -/
noncomputable def moves8Part3885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3886 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3887 : MoveTable := (.node moves8Part3885 moves8Part3886)
/-- Generated certificate helper. -/
noncomputable def moves8Part3888 : MoveTable := (.node moves8Part3884 moves8Part3887)
/-- Generated certificate helper. -/
noncomputable def moves8Part3889 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3891 : MoveTable := (.node moves8Part3889 moves8Part3890)
/-- Generated certificate helper. -/
noncomputable def moves8Part3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3894 : MoveTable := (.node moves8Part3892 moves8Part3893)
/-- Generated certificate helper. -/
noncomputable def moves8Part3895 : MoveTable := (.node moves8Part3891 moves8Part3894)
/-- Generated certificate helper. -/
noncomputable def moves8Part3896 : MoveTable := (.node moves8Part3888 moves8Part3895)
/-- Generated certificate helper. -/
noncomputable def moves8Part3897 : MoveTable := (.node moves8Part3881 moves8Part3896)
/-- Generated certificate helper. -/
noncomputable def moves8Part3898 : MoveTable := (.node moves8Part3866 moves8Part3897)
/-- Generated certificate helper. -/
noncomputable def moves8Part3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3901 : MoveTable := (.node moves8Part3899 moves8Part3900)
/-- Generated certificate helper. -/
noncomputable def moves8Part3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3904 : MoveTable := (.node moves8Part3902 moves8Part3903)
/-- Generated certificate helper. -/
noncomputable def moves8Part3905 : MoveTable := (.node moves8Part3901 moves8Part3904)
/-- Generated certificate helper. -/
noncomputable def moves8Part3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3908 : MoveTable := (.node moves8Part3906 moves8Part3907)
/-- Generated certificate helper. -/
noncomputable def moves8Part3909 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3911 : MoveTable := (.node moves8Part3909 moves8Part3910)
/-- Generated certificate helper. -/
noncomputable def moves8Part3912 : MoveTable := (.node moves8Part3908 moves8Part3911)
/-- Generated certificate helper. -/
noncomputable def moves8Part3913 : MoveTable := (.node moves8Part3905 moves8Part3912)
/-- Generated certificate helper. -/
noncomputable def moves8Part3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3916 : MoveTable := (.node moves8Part3914 moves8Part3915)
/-- Generated certificate helper. -/
noncomputable def moves8Part3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3919 : MoveTable := (.node moves8Part3917 moves8Part3918)
/-- Generated certificate helper. -/
noncomputable def moves8Part3920 : MoveTable := (.node moves8Part3916 moves8Part3919)
/-- Generated certificate helper. -/
noncomputable def moves8Part3921 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3922 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3923 : MoveTable := (.node moves8Part3921 moves8Part3922)
/-- Generated certificate helper. -/
noncomputable def moves8Part3924 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3926 : MoveTable := (.node moves8Part3924 moves8Part3925)
/-- Generated certificate helper. -/
noncomputable def moves8Part3927 : MoveTable := (.node moves8Part3923 moves8Part3926)
/-- Generated certificate helper. -/
noncomputable def moves8Part3928 : MoveTable := (.node moves8Part3920 moves8Part3927)
/-- Generated certificate helper. -/
noncomputable def moves8Part3929 : MoveTable := (.node moves8Part3913 moves8Part3928)
/-- Generated certificate helper. -/
noncomputable def moves8Part3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3932 : MoveTable := (.node moves8Part3930 moves8Part3931)
/-- Generated certificate helper. -/
noncomputable def moves8Part3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3935 : MoveTable := (.node moves8Part3933 moves8Part3934)
/-- Generated certificate helper. -/
noncomputable def moves8Part3936 : MoveTable := (.node moves8Part3932 moves8Part3935)
/-- Generated certificate helper. -/
noncomputable def moves8Part3937 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3939 : MoveTable := (.node moves8Part3937 moves8Part3938)
/-- Generated certificate helper. -/
noncomputable def moves8Part3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3942 : MoveTable := (.node moves8Part3940 moves8Part3941)
/-- Generated certificate helper. -/
noncomputable def moves8Part3943 : MoveTable := (.node moves8Part3939 moves8Part3942)
/-- Generated certificate helper. -/
noncomputable def moves8Part3944 : MoveTable := (.node moves8Part3936 moves8Part3943)
/-- Generated certificate helper. -/
noncomputable def moves8Part3945 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3947 : MoveTable := (.node moves8Part3945 moves8Part3946)
/-- Generated certificate helper. -/
noncomputable def moves8Part3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3950 : MoveTable := (.node moves8Part3948 moves8Part3949)
/-- Generated certificate helper. -/
noncomputable def moves8Part3951 : MoveTable := (.node moves8Part3947 moves8Part3950)
/-- Generated certificate helper. -/
noncomputable def moves8Part3952 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3954 : MoveTable := (.node moves8Part3952 moves8Part3953)
/-- Generated certificate helper. -/
noncomputable def moves8Part3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3957 : MoveTable := (.node moves8Part3955 moves8Part3956)
/-- Generated certificate helper. -/
noncomputable def moves8Part3958 : MoveTable := (.node moves8Part3954 moves8Part3957)
/-- Generated certificate helper. -/
noncomputable def moves8Part3959 : MoveTable := (.node moves8Part3951 moves8Part3958)
/-- Generated certificate helper. -/
noncomputable def moves8Part3960 : MoveTable := (.node moves8Part3944 moves8Part3959)
/-- Generated certificate helper. -/
noncomputable def moves8Part3961 : MoveTable := (.node moves8Part3929 moves8Part3960)
/-- Generated certificate helper. -/
noncomputable def moves8Part3962 : MoveTable := (.node moves8Part3898 moves8Part3961)
/-- Generated certificate helper. -/
noncomputable def moves8Part3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3964 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3965 : MoveTable := (.node moves8Part3963 moves8Part3964)
/-- Generated certificate helper. -/
noncomputable def moves8Part3966 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3968 : MoveTable := (.node moves8Part3966 moves8Part3967)
/-- Generated certificate helper. -/
noncomputable def moves8Part3969 : MoveTable := (.node moves8Part3965 moves8Part3968)
/-- Generated certificate helper. -/
noncomputable def moves8Part3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3971 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3972 : MoveTable := (.node moves8Part3970 moves8Part3971)
/-- Generated certificate helper. -/
noncomputable def moves8Part3973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3975 : MoveTable := (.node moves8Part3973 moves8Part3974)
/-- Generated certificate helper. -/
noncomputable def moves8Part3976 : MoveTable := (.node moves8Part3972 moves8Part3975)
/-- Generated certificate helper. -/
noncomputable def moves8Part3977 : MoveTable := (.node moves8Part3969 moves8Part3976)
/-- Generated certificate helper. -/
noncomputable def moves8Part3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3979 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3980 : MoveTable := (.node moves8Part3978 moves8Part3979)
/-- Generated certificate helper. -/
noncomputable def moves8Part3981 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3983 : MoveTable := (.node moves8Part3981 moves8Part3982)
/-- Generated certificate helper. -/
noncomputable def moves8Part3984 : MoveTable := (.node moves8Part3980 moves8Part3983)
/-- Generated certificate helper. -/
noncomputable def moves8Part3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3987 : MoveTable := (.node moves8Part3985 moves8Part3986)
/-- Generated certificate helper. -/
noncomputable def moves8Part3988 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3990 : MoveTable := (.node moves8Part3988 moves8Part3989)
/-- Generated certificate helper. -/
noncomputable def moves8Part3991 : MoveTable := (.node moves8Part3987 moves8Part3990)
/-- Generated certificate helper. -/
noncomputable def moves8Part3992 : MoveTable := (.node moves8Part3984 moves8Part3991)
/-- Generated certificate helper. -/
noncomputable def moves8Part3993 : MoveTable := (.node moves8Part3977 moves8Part3992)
/-- Generated certificate helper. -/
noncomputable def moves8Part3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3996 : MoveTable := (.node moves8Part3994 moves8Part3995)
/-- Generated certificate helper. -/
noncomputable def moves8Part3997 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part3999 : MoveTable := (.node moves8Part3997 moves8Part3998)
/-- Generated certificate helper. -/
noncomputable def moves8Part4000 : MoveTable := (.node moves8Part3996 moves8Part3999)
/-- Generated certificate helper. -/
noncomputable def moves8Part4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4003 : MoveTable := (.node moves8Part4001 moves8Part4002)
/-- Generated certificate helper. -/
noncomputable def moves8Part4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4006 : MoveTable := (.node moves8Part4004 moves8Part4005)
/-- Generated certificate helper. -/
noncomputable def moves8Part4007 : MoveTable := (.node moves8Part4003 moves8Part4006)
/-- Generated certificate helper. -/
noncomputable def moves8Part4008 : MoveTable := (.node moves8Part4000 moves8Part4007)
/-- Generated certificate helper. -/
noncomputable def moves8Part4009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4011 : MoveTable := (.node moves8Part4009 moves8Part4010)
/-- Generated certificate helper. -/
noncomputable def moves8Part4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4014 : MoveTable := (.node moves8Part4012 moves8Part4013)
/-- Generated certificate helper. -/
noncomputable def moves8Part4015 : MoveTable := (.node moves8Part4011 moves8Part4014)
/-- Generated certificate helper. -/
noncomputable def moves8Part4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4018 : MoveTable := (.node moves8Part4016 moves8Part4017)
/-- Generated certificate helper. -/
noncomputable def moves8Part4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4021 : MoveTable := (.node moves8Part4019 moves8Part4020)
/-- Generated certificate helper. -/
noncomputable def moves8Part4022 : MoveTable := (.node moves8Part4018 moves8Part4021)
/-- Generated certificate helper. -/
noncomputable def moves8Part4023 : MoveTable := (.node moves8Part4015 moves8Part4022)
/-- Generated certificate helper. -/
noncomputable def moves8Part4024 : MoveTable := (.node moves8Part4008 moves8Part4023)
/-- Generated certificate helper. -/
noncomputable def moves8Part4025 : MoveTable := (.node moves8Part3993 moves8Part4024)
/-- Generated certificate helper. -/
noncomputable def moves8Part4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4027 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4028 : MoveTable := (.node moves8Part4026 moves8Part4027)
/-- Generated certificate helper. -/
noncomputable def moves8Part4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4031 : MoveTable := (.node moves8Part4029 moves8Part4030)
/-- Generated certificate helper. -/
noncomputable def moves8Part4032 : MoveTable := (.node moves8Part4028 moves8Part4031)
/-- Generated certificate helper. -/
noncomputable def moves8Part4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4034 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4035 : MoveTable := (.node moves8Part4033 moves8Part4034)
/-- Generated certificate helper. -/
noncomputable def moves8Part4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4038 : MoveTable := (.node moves8Part4036 moves8Part4037)
/-- Generated certificate helper. -/
noncomputable def moves8Part4039 : MoveTable := (.node moves8Part4035 moves8Part4038)
/-- Generated certificate helper. -/
noncomputable def moves8Part4040 : MoveTable := (.node moves8Part4032 moves8Part4039)
/-- Generated certificate helper. -/
noncomputable def moves8Part4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4043 : MoveTable := (.node moves8Part4041 moves8Part4042)
/-- Generated certificate helper. -/
noncomputable def moves8Part4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4046 : MoveTable := (.node moves8Part4044 moves8Part4045)
/-- Generated certificate helper. -/
noncomputable def moves8Part4047 : MoveTable := (.node moves8Part4043 moves8Part4046)
/-- Generated certificate helper. -/
noncomputable def moves8Part4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4049 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4050 : MoveTable := (.node moves8Part4048 moves8Part4049)
/-- Generated certificate helper. -/
noncomputable def moves8Part4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4053 : MoveTable := (.node moves8Part4051 moves8Part4052)
/-- Generated certificate helper. -/
noncomputable def moves8Part4054 : MoveTable := (.node moves8Part4050 moves8Part4053)
/-- Generated certificate helper. -/
noncomputable def moves8Part4055 : MoveTable := (.node moves8Part4047 moves8Part4054)
/-- Generated certificate helper. -/
noncomputable def moves8Part4056 : MoveTable := (.node moves8Part4040 moves8Part4055)
/-- Generated certificate helper. -/
noncomputable def moves8Part4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4059 : MoveTable := (.node moves8Part4057 moves8Part4058)
/-- Generated certificate helper. -/
noncomputable def moves8Part4060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4062 : MoveTable := (.node moves8Part4060 moves8Part4061)
/-- Generated certificate helper. -/
noncomputable def moves8Part4063 : MoveTable := (.node moves8Part4059 moves8Part4062)
/-- Generated certificate helper. -/
noncomputable def moves8Part4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4065 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4066 : MoveTable := (.node moves8Part4064 moves8Part4065)
/-- Generated certificate helper. -/
noncomputable def moves8Part4067 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4069 : MoveTable := (.node moves8Part4067 moves8Part4068)
/-- Generated certificate helper. -/
noncomputable def moves8Part4070 : MoveTable := (.node moves8Part4066 moves8Part4069)
/-- Generated certificate helper. -/
noncomputable def moves8Part4071 : MoveTable := (.node moves8Part4063 moves8Part4070)
/-- Generated certificate helper. -/
noncomputable def moves8Part4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4074 : MoveTable := (.node moves8Part4072 moves8Part4073)
/-- Generated certificate helper. -/
noncomputable def moves8Part4075 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4077 : MoveTable := (.node moves8Part4075 moves8Part4076)
/-- Generated certificate helper. -/
noncomputable def moves8Part4078 : MoveTable := (.node moves8Part4074 moves8Part4077)
/-- Generated certificate helper. -/
noncomputable def moves8Part4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4080 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4081 : MoveTable := (.node moves8Part4079 moves8Part4080)
/-- Generated certificate helper. -/
noncomputable def moves8Part4082 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves8Part4084 : MoveTable := (.node moves8Part4082 moves8Part4083)
/-- Generated certificate helper. -/
noncomputable def moves8Part4085 : MoveTable := (.node moves8Part4081 moves8Part4084)
/-- Generated certificate helper. -/
noncomputable def moves8Part4086 : MoveTable := (.node moves8Part4078 moves8Part4085)
/-- Generated certificate helper. -/
noncomputable def moves8Part4087 : MoveTable := (.node moves8Part4071 moves8Part4086)
/-- Generated certificate helper. -/
noncomputable def moves8Part4088 : MoveTable := (.node moves8Part4056 moves8Part4087)
/-- Generated certificate helper. -/
noncomputable def moves8Part4089 : MoveTable := (.node moves8Part4025 moves8Part4088)
/-- Generated certificate helper. -/
noncomputable def moves8Part4090 : MoveTable := (.node moves8Part3962 moves8Part4089)
/-- Generated certificate helper. -/
noncomputable def moves8Part4091 : MoveTable := (.node moves8Part3835 moves8Part4090)
/-- Generated certificate helper. -/
noncomputable def moves8Part4092 : MoveTable := (.node moves8Part3580 moves8Part4091)
/-- Generated certificate helper. -/
noncomputable def moves8Part4093 : MoveTable := (.node moves8Part3069 moves8Part4092)
/-- Generated certificate helper. -/
noncomputable def moves8Part4094 : MoveTable := (.node moves8Part2046 moves8Part4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves8Part4094
private theorem moves_x0 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 0 k l (moves.get 11 (0 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x1 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 1 k l (moves.get 11 (1 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x2 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 2 k l (moves.get 11 (2 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x3 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 3 k l (moves.get 11 (3 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x4 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 4 k l (moves.get 11 (4 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x5 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 5 k l (moves.get 11 (5 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x6 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 6 k l (moves.get 11 (6 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x7 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 7 k l (moves.get 11 (7 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x8 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 8 k l (moves.get 11 (8 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x9 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 9 k l (moves.get 11 (9 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x10 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 10 k l (moves.get 11 (10 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x11 : (List.range 4).all (fun k => (List.range (dirsOf dirs23 dirs29
  k).length).all (fun l => validMove 23 29 dirs23 dirs29 11 k l (moves.get 11 (11 * 128 + k * 32 +
  l)))) = true := by decide +kernel

theorem moves_ok : validMoveTable 23 29 dirs23 dirs29 moves = true := by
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

end Sun273568.Quad.Prune8
