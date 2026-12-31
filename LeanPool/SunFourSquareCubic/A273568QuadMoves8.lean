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
noncomputable def moves8_part_0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x8b4ab386e073ec6a208a9b2a910e50,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
noncomputable def moves8_part_0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x270d, 0x8cc27b2eed022099098ea0c8532aaf,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
noncomputable def moves8_part_0002 : MoveTable := (.node moves8_part_0000 moves8_part_0001)
noncomputable def moves8_part_0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x6dd76386714c100730527d54629074,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
noncomputable def moves8_part_0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2, -2), (2, 1,
    -2), (2, -2, 1)), 0, 0x1b1a, 0x5c27595b1359ee51114848624d593,
    0x31537090ebdb276999b8b63b26815940851e33⟩))
noncomputable def moves8_part_0005 : MoveTable := (.node moves8_part_0003 moves8_part_0004)
noncomputable def moves8_part_0006 : MoveTable := (.node moves8_part_0002 moves8_part_0005)
noncomputable def moves8_part_0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0009 : MoveTable := (.node moves8_part_0007 moves8_part_0008)
noncomputable def moves8_part_0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0012 : MoveTable := (.node moves8_part_0010 moves8_part_0011)
noncomputable def moves8_part_0013 : MoveTable := (.node moves8_part_0009 moves8_part_0012)
noncomputable def moves8_part_0014 : MoveTable := (.node moves8_part_0006 moves8_part_0013)
noncomputable def moves8_part_0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0017 : MoveTable := (.node moves8_part_0015 moves8_part_0016)
noncomputable def moves8_part_0018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0020 : MoveTable := (.node moves8_part_0018 moves8_part_0019)
noncomputable def moves8_part_0021 : MoveTable := (.node moves8_part_0017 moves8_part_0020)
noncomputable def moves8_part_0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0024 : MoveTable := (.node moves8_part_0022 moves8_part_0023)
noncomputable def moves8_part_0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_0027 : MoveTable := (.node moves8_part_0025 moves8_part_0026)
noncomputable def moves8_part_0028 : MoveTable := (.node moves8_part_0024 moves8_part_0027)
noncomputable def moves8_part_0029 : MoveTable := (.node moves8_part_0021 moves8_part_0028)
noncomputable def moves8_part_0030 : MoveTable := (.node moves8_part_0014 moves8_part_0029)
noncomputable def moves8_part_0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0033 : MoveTable := (.node moves8_part_0031 moves8_part_0032)
noncomputable def moves8_part_0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0035 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0036 : MoveTable := (.node moves8_part_0034 moves8_part_0035)
noncomputable def moves8_part_0037 : MoveTable := (.node moves8_part_0033 moves8_part_0036)
noncomputable def moves8_part_0038 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0040 : MoveTable := (.node moves8_part_0038 moves8_part_0039)
noncomputable def moves8_part_0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0043 : MoveTable := (.node moves8_part_0041 moves8_part_0042)
noncomputable def moves8_part_0044 : MoveTable := (.node moves8_part_0040 moves8_part_0043)
noncomputable def moves8_part_0045 : MoveTable := (.node moves8_part_0037 moves8_part_0044)
noncomputable def moves8_part_0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0048 : MoveTable := (.node moves8_part_0046 moves8_part_0047)
noncomputable def moves8_part_0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0050 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0051 : MoveTable := (.node moves8_part_0049 moves8_part_0050)
noncomputable def moves8_part_0052 : MoveTable := (.node moves8_part_0048 moves8_part_0051)
noncomputable def moves8_part_0053 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0055 : MoveTable := (.node moves8_part_0053 moves8_part_0054)
noncomputable def moves8_part_0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0058 : MoveTable := (.node moves8_part_0056 moves8_part_0057)
noncomputable def moves8_part_0059 : MoveTable := (.node moves8_part_0055 moves8_part_0058)
noncomputable def moves8_part_0060 : MoveTable := (.node moves8_part_0052 moves8_part_0059)
noncomputable def moves8_part_0061 : MoveTable := (.node moves8_part_0045 moves8_part_0060)
noncomputable def moves8_part_0062 : MoveTable := (.node moves8_part_0030 moves8_part_0061)
noncomputable def moves8_part_0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xa98ec1a28b141e0546612ba4db2497,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
noncomputable def moves8_part_0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x53a0d18a3535a893dd855bd019c880,
    0x127b2335bef06795a098e2b613bae524a70450⟩))
noncomputable def moves8_part_0065 : MoveTable := (.node moves8_part_0063 moves8_part_0064)
noncomputable def moves8_part_0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0,
    5, 0), (4, 0, 3)), 0x39, 0, 0xac4436c1ca4d2c62b2e7012530a1eb,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
noncomputable def moves8_part_0067 : MoveTable := (.leaf (⟨7, 2, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (4, 3, 0)), 0xd2, 0, 0x5d10361cd503e020ce2ab91366c9c5,
    0x106a6927be71600c8a74192dd4ab6cf9d0be22⟩))
noncomputable def moves8_part_0068 : MoveTable := (.node moves8_part_0066 moves8_part_0067)
noncomputable def moves8_part_0069 : MoveTable := (.node moves8_part_0065 moves8_part_0068)
noncomputable def moves8_part_0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0,
    0), (0, -4, 3), (0, 3, 4)), 0x4e, 0, 0x9a570ba154639afac6d231c8510c01,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
noncomputable def moves8_part_0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0xb5e9594e11010675a5486082e698af,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
noncomputable def moves8_part_0072 : MoveTable := (.node moves8_part_0070 moves8_part_0071)
noncomputable def moves8_part_0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_0075 : MoveTable := (.node moves8_part_0073 moves8_part_0074)
noncomputable def moves8_part_0076 : MoveTable := (.node moves8_part_0072 moves8_part_0075)
noncomputable def moves8_part_0077 : MoveTable := (.node moves8_part_0069 moves8_part_0076)
noncomputable def moves8_part_0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0080 : MoveTable := (.node moves8_part_0078 moves8_part_0079)
noncomputable def moves8_part_0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0083 : MoveTable := (.node moves8_part_0081 moves8_part_0082)
noncomputable def moves8_part_0084 : MoveTable := (.node moves8_part_0080 moves8_part_0083)
noncomputable def moves8_part_0085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0087 : MoveTable := (.node moves8_part_0085 moves8_part_0086)
noncomputable def moves8_part_0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0090 : MoveTable := (.node moves8_part_0088 moves8_part_0089)
noncomputable def moves8_part_0091 : MoveTable := (.node moves8_part_0087 moves8_part_0090)
noncomputable def moves8_part_0092 : MoveTable := (.node moves8_part_0084 moves8_part_0091)
noncomputable def moves8_part_0093 : MoveTable := (.node moves8_part_0077 moves8_part_0092)
noncomputable def moves8_part_0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_0096 : MoveTable := (.node moves8_part_0094 moves8_part_0095)
noncomputable def moves8_part_0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0099 : MoveTable := (.node moves8_part_0097 moves8_part_0098)
noncomputable def moves8_part_0100 : MoveTable := (.node moves8_part_0096 moves8_part_0099)
noncomputable def moves8_part_0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0102 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0103 : MoveTable := (.node moves8_part_0101 moves8_part_0102)
noncomputable def moves8_part_0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0106 : MoveTable := (.node moves8_part_0104 moves8_part_0105)
noncomputable def moves8_part_0107 : MoveTable := (.node moves8_part_0103 moves8_part_0106)
noncomputable def moves8_part_0108 : MoveTable := (.node moves8_part_0100 moves8_part_0107)
noncomputable def moves8_part_0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0111 : MoveTable := (.node moves8_part_0109 moves8_part_0110)
noncomputable def moves8_part_0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0114 : MoveTable := (.node moves8_part_0112 moves8_part_0113)
noncomputable def moves8_part_0115 : MoveTable := (.node moves8_part_0111 moves8_part_0114)
noncomputable def moves8_part_0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0117 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0118 : MoveTable := (.node moves8_part_0116 moves8_part_0117)
noncomputable def moves8_part_0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0121 : MoveTable := (.node moves8_part_0119 moves8_part_0120)
noncomputable def moves8_part_0122 : MoveTable := (.node moves8_part_0118 moves8_part_0121)
noncomputable def moves8_part_0123 : MoveTable := (.node moves8_part_0115 moves8_part_0122)
noncomputable def moves8_part_0124 : MoveTable := (.node moves8_part_0108 moves8_part_0123)
noncomputable def moves8_part_0125 : MoveTable := (.node moves8_part_0093 moves8_part_0124)
noncomputable def moves8_part_0126 : MoveTable := (.node moves8_part_0062 moves8_part_0125)
noncomputable def moves8_part_0127 : MoveTable := (.leaf (⟨8, 19, (8,
    0, 0), ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0,
    0x2f1865869bf695689cc1db61c8a04502b70abd⟩))
noncomputable def moves8_part_0128 : MoveTable := (.leaf (⟨9, 0, (15, 0, 0), ((-3, 14, -18), (22,
    -3, -6), (6, 18, 13)), 0x4b, 0xca83, 0, 0x200d76a1919ece5aed56763a38899c4f812d05⟩))
noncomputable def moves8_part_0129 : MoveTable := (.node moves8_part_0127 moves8_part_0128)
noncomputable def moves8_part_0130 : MoveTable := (.leaf (⟨11, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
noncomputable def moves8_part_0131 : MoveTable := (.leaf (⟨10, 5, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (14, 18, 3)), 0x93, 0xc615, 0, 0x2d093751461c7c958bbecdd4904354ea00f1f4⟩))
noncomputable def moves8_part_0132 : MoveTable := (.node moves8_part_0130 moves8_part_0131)
noncomputable def moves8_part_0133 : MoveTable := (.node moves8_part_0129 moves8_part_0132)
noncomputable def moves8_part_0134 : MoveTable := (.leaf (⟨10, 5, (15, 0, 0), ((-3, -6, 22), (-18,
    -13, -6), (-14, 18, 3)), 0xc6, 0xca83,
    0, 0x2d03bb088e9b2e9b775b0b90566a18889a3f81⟩))
noncomputable def moves8_part_0135 : MoveTable := (.leaf (⟨11, 7, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (6, 13, -18)), 0x63, 0x1422b, 0, 0x1e36ea159f5222e29c066d262d1bbc5c622827⟩))
noncomputable def moves8_part_0136 : MoveTable := (.node moves8_part_0134 moves8_part_0135)
noncomputable def moves8_part_0137 : MoveTable := (.leaf (⟨9, 0, (8, 0, 0), ((3, 14, -18), (-22, -3,
    -6), (-6, 18, 13)), 0xe1, 0xc615, 0,
    0x20063cd20d7ba1ef2a6dedcc1e33491d42a162⟩))
noncomputable def moves8_part_0138 : MoveTable := (.leaf (⟨8, 19, (15, 0, 0), ((-3, -22, -6), (-18,
    6, -13), (14, 3, -18)), 0x78, 0x15119, 0, 0x2f14edf333330b34f8e134a5868801643ed44e⟩))
noncomputable def moves8_part_0139 : MoveTable := (.node moves8_part_0137 moves8_part_0138)
noncomputable def moves8_part_0140 : MoveTable := (.node moves8_part_0136 moves8_part_0139)
noncomputable def moves8_part_0141 : MoveTable := (.node moves8_part_0133 moves8_part_0140)
noncomputable def moves8_part_0142 : MoveTable := (.leaf (⟨7, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
noncomputable def moves8_part_0143 : MoveTable := (.leaf (⟨9, 8, (16, 0, 0), ((13,
    -6, 18), (-18, 3, 14), (-6, -22, -3)), 0x27, 0x2909c, 0,
    0x36021cdd80a6e928365bf14ca06cbc6a9d70ad⟩))
noncomputable def moves8_part_0144 : MoveTable := (.node moves8_part_0142 moves8_part_0143)
noncomputable def moves8_part_0145 : MoveTable := (.leaf (⟨9, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
noncomputable def moves8_part_0146 : MoveTable := (.leaf (⟨7, 10, (16, 0, 0), ((13, 18, 6), (6, 3,
    -22), (-18, 14, -3)), 0x27, 0x2b10a, 0,
    0x2e19a9e89101d38f71c259aa0ad52adb0e3b26⟩))
noncomputable def moves8_part_0147 : MoveTable := (.node moves8_part_0145 moves8_part_0146)
noncomputable def moves8_part_0148 : MoveTable := (.node moves8_part_0144 moves8_part_0147)
noncomputable def moves8_part_0149 : MoveTable := (.leaf (⟨10, 9, (16, 0, 0), ((13,
    6, 18), (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0,
    0x58835832f4eba5d13055c6cab720bf448f136⟩))
noncomputable def moves8_part_0150 : MoveTable := (.leaf (⟨0, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
noncomputable def moves8_part_0151 : MoveTable := (.node moves8_part_0149 moves8_part_0150)
noncomputable def moves8_part_0152 : MoveTable := (.leaf (⟨0, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14, 3), (-6, 3, 22)), 0xb1, 0x14741, 0,
    0x1a0f1e69162775eabccd4283509a62c32337d⟩))
noncomputable def moves8_part_0153 : MoveTable := (.leaf (⟨10, 9, (7, 0, 0), ((-13, 6, 18), (6, 22,
    -3), (-18, 3, -14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
noncomputable def moves8_part_0154 : MoveTable := (.node moves8_part_0152 moves8_part_0153)
noncomputable def moves8_part_0155 : MoveTable := (.node moves8_part_0151 moves8_part_0154)
noncomputable def moves8_part_0156 : MoveTable := (.node moves8_part_0148 moves8_part_0155)
noncomputable def moves8_part_0157 : MoveTable := (.node moves8_part_0141 moves8_part_0156)
noncomputable def moves8_part_0158 : MoveTable := (.leaf (⟨4, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (-22, -3, 6)),
    0x78, 0x284cc, 0, 0x2d939e4c02fcc88fbd43b45563332ecc424a3⟩))
noncomputable def moves8_part_0159 : MoveTable := (.leaf (⟨9, 20, (8, 0, 0), ((3,
    22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
noncomputable def moves8_part_0160 : MoveTable := (.node moves8_part_0158 moves8_part_0159)
noncomputable def moves8_part_0161 : MoveTable := (.leaf (⟨10, 1, (15, 0, 0), ((-3, -6,
    -22), (14, -18, 3), (-18, -13, 6)), 0x9c, 0x23a42, 0,
    0x27a9117bcb62e5769781ea6b052f008a8c7183⟩))
noncomputable def moves8_part_0162 : MoveTable := (.leaf (⟨4, 3, (15, 0, 0), ((-3, -18, 14), (6, 13,
    18), (-22, 6, 3)), 0xc6, 0x2074a, 0, 0x4ccbad3ebc05d9b98a863a3c2eb6d15240d24⟩))
noncomputable def moves8_part_0163 : MoveTable := (.node moves8_part_0161 moves8_part_0162)
noncomputable def moves8_part_0164 : MoveTable := (.node moves8_part_0160 moves8_part_0163)
noncomputable def moves8_part_0165 : MoveTable := (.leaf (⟨4, 3, (8, 0, 0), ((3, -18, 14), (-6, 13,
    18), (22, 6, 3)), 0x93, 0x2046b, 0,
    0x4c281fd9d9d9d4435c70db92a8d5de0722468⟩))
noncomputable def moves8_part_0166 : MoveTable := (.leaf (⟨10, 1, (8, 0, 0), ((3, -6, -22), (-14,
    -18, 3), (18, -13, 6)), 0x36, 0x2340d, 0, 0x27a745b9dac92354f0bd3aa414407a4361b398⟩))
noncomputable def moves8_part_0167 : MoveTable := (.node moves8_part_0165 moves8_part_0166)
noncomputable def moves8_part_0168 : MoveTable := (.leaf (⟨9, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503, 0,
    0x1d8b3d33830d4a978b45f326806ad9c828e83d⟩))
noncomputable def moves8_part_0169 : MoveTable := (.leaf (⟨4, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0, 0x2de5c1823dd2a761ad9c59659669c6aa19528⟩))
noncomputable def moves8_part_0170 : MoveTable := (.node moves8_part_0168 moves8_part_0169)
noncomputable def moves8_part_0171 : MoveTable := (.node moves8_part_0167 moves8_part_0170)
noncomputable def moves8_part_0172 : MoveTable := (.node moves8_part_0164 moves8_part_0171)
noncomputable def moves8_part_0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0175 : MoveTable := (.node moves8_part_0173 moves8_part_0174)
noncomputable def moves8_part_0176 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0178 : MoveTable := (.node moves8_part_0176 moves8_part_0177)
noncomputable def moves8_part_0179 : MoveTable := (.node moves8_part_0175 moves8_part_0178)
noncomputable def moves8_part_0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0181 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0182 : MoveTable := (.node moves8_part_0180 moves8_part_0181)
noncomputable def moves8_part_0183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0185 : MoveTable := (.node moves8_part_0183 moves8_part_0184)
noncomputable def moves8_part_0186 : MoveTable := (.node moves8_part_0182 moves8_part_0185)
noncomputable def moves8_part_0187 : MoveTable := (.node moves8_part_0179 moves8_part_0186)
noncomputable def moves8_part_0188 : MoveTable := (.node moves8_part_0172 moves8_part_0187)
noncomputable def moves8_part_0189 : MoveTable := (.node moves8_part_0157 moves8_part_0188)
noncomputable def moves8_part_0190 : MoveTable := (.leaf (⟨11, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29),
    (-20, 21, 0)), 0xd2, 0x2c2c2, 0xa9cc15116192f13025569e655a60f, 0⟩))
noncomputable def moves8_part_0191 : MoveTable := (.leaf (⟨9, 2, (11, 0, 0),
    ((-21, 0, -20), (0, 29, 0), (20, 0, -21)), 0x93, 0x2c688, 0x7cd3132da51d8903c8351280c75e88,
    0⟩))
noncomputable def moves8_part_0192 : MoveTable := (.node moves8_part_0190 moves8_part_0191)
noncomputable def moves8_part_0193 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
noncomputable def moves8_part_0194 : MoveTable := (.leaf (⟨11, 1, (18, 0, 0), ((21, -20, 0), (0,
    0, 29), (20, 21, 0)), 0x87, 0x2c419, 0xb2282639418dc83ac8067c12b2cced, 0⟩))
noncomputable def moves8_part_0195 : MoveTable := (.node moves8_part_0193 moves8_part_0194)
noncomputable def moves8_part_0196 : MoveTable := (.node moves8_part_0192 moves8_part_0195)
noncomputable def moves8_part_0197 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0xb80b36069250e08309cd7c6c4aa567, 0⟩))
noncomputable def moves8_part_0198 : MoveTable := (.leaf (⟨10, 4, (19, 0, 0), ((-3, -24, 16), (-24,
    11,
    12), (-16, -12, -21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
noncomputable def moves8_part_0199 : MoveTable := (.node moves8_part_0197 moves8_part_0198)
noncomputable def moves8_part_0200 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63,
    0x7ca276a4605d110754ccb949610553, 0⟩))
noncomputable def moves8_part_0201 : MoveTable := (.leaf (⟨7, 11, (10, 0, 0), ((3, 16, -24), (-24,
    -12,
    -11), (-16, 21, 12)), 0x2d, 0x19942, 0x706f3b1050a2d40795868d52d1c907, 0⟩))
noncomputable def moves8_part_0202 : MoveTable := (.node moves8_part_0200 moves8_part_0201)
noncomputable def moves8_part_0203 : MoveTable := (.node moves8_part_0199 moves8_part_0202)
noncomputable def moves8_part_0204 : MoveTable := (.node moves8_part_0196 moves8_part_0203)
noncomputable def moves8_part_0205 : MoveTable := (.leaf (⟨7, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
noncomputable def moves8_part_0206 : MoveTable := (.leaf (⟨0, 6, (10, 0, 0), ((3, -16, -24),
    (16, 21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x3914e05aacbae687864da24c588c50, 0⟩))
noncomputable def moves8_part_0207 : MoveTable := (.node moves8_part_0205 moves8_part_0206)
noncomputable def moves8_part_0208 : MoveTable := (.leaf (⟨10, 4, (10, 0, 0), ((3, -24, 16), (24,
    11, 12), (16, -12, -21)), 0xc6, 0x10b0b,
    0xab8125d88a089ec3a1331d2e62b630, 0⟩))
noncomputable def moves8_part_0209 : MoveTable := (.leaf (⟨9, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
noncomputable def moves8_part_0210 : MoveTable := (.node moves8_part_0208 moves8_part_0209)
noncomputable def moves8_part_0211 : MoveTable := (.node moves8_part_0207 moves8_part_0210)
noncomputable def moves8_part_0212 : MoveTable := (.leaf (⟨9, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)), 0x72, 0xd423,
    0x752622a420ac1e3322366c8eab916c, 0⟩))
noncomputable def moves8_part_0213 : MoveTable := (.leaf (⟨7, 12, (21, 0, 0), ((-11, 24, -12), (24,
    3,
    -16), (12, 16, 21)), 0x72, 0x21558, 0x724d5b3d0301eed548818468c14d65, 0⟩))
noncomputable def moves8_part_0214 : MoveTable := (.node moves8_part_0212 moves8_part_0213)
noncomputable def moves8_part_0215 : MoveTable := (.leaf (⟨3,
    13, (21, 0, 0), ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
noncomputable def moves8_part_0216 : MoveTable := (.leaf (⟨9, 13, (21, 0, 0), ((-11, 12, -24), (24,
    16,
    -3), (-12, 21, 16)), 0xe4, 0x1560c, 0x150cd3cd4564897b062b8010e7d469, 0⟩))
noncomputable def moves8_part_0217 : MoveTable := (.node moves8_part_0215 moves8_part_0216)
noncomputable def moves8_part_0218 : MoveTable := (.node moves8_part_0214 moves8_part_0217)
noncomputable def moves8_part_0219 : MoveTable := (.node moves8_part_0211 moves8_part_0218)
noncomputable def moves8_part_0220 : MoveTable := (.node moves8_part_0204 moves8_part_0219)
noncomputable def moves8_part_0221 : MoveTable := (.leaf (⟨9, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b,
    0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
noncomputable def moves8_part_0222 : MoveTable := (.leaf (⟨3, 13, (8, 0, 0), ((11, 12, 24),
    (-24, 16, 3), (12, 21, -16)), 0x4e, 0x2a80b, 0x41c8abd230d971932e4a09a699caa, 0⟩))
noncomputable def moves8_part_0223 : MoveTable := (.node moves8_part_0221 moves8_part_0222)
noncomputable def moves8_part_0224 : MoveTable := (.leaf (⟨7, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d, 0x210ea,
    0x1a1f6a992e6dce00924a2ae6265230, 0⟩))
noncomputable def moves8_part_0225 : MoveTable := (.leaf (⟨9, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3,
    16), (12, -16, 21)), 0x8d, 0xd702, 0x52514e8e1be15b450662c9751e4d, 0⟩))
noncomputable def moves8_part_0226 : MoveTable := (.node moves8_part_0224 moves8_part_0225)
noncomputable def moves8_part_0227 : MoveTable := (.node moves8_part_0223 moves8_part_0226)
noncomputable def moves8_part_0228 : MoveTable := (.leaf (⟨5, 24, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (-16, -3, -24)), 0xd2, 0x2b460,
    0x45cd521ca91ac20a3e626c99674550, 0⟩))
noncomputable def moves8_part_0229 : MoveTable := (.leaf (⟨10, 26, (11, 0, 0), ((-21, 16, -12),
    (-16, -3,
    24), (12, 24, 11)), 0x4b, 0xc15a, 0x6892440d403402ba4acfbba3599d85, 0⟩))
noncomputable def moves8_part_0230 : MoveTable := (.node moves8_part_0228 moves8_part_0229)
noncomputable def moves8_part_0231 : MoveTable := (.leaf (⟨8,
    27, (18, 0, 0), ((21, -12, -16), (16, 24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x956965b1ee33617224401c5130a8e5, 0⟩))
noncomputable def moves8_part_0232 : MoveTable := (.leaf (⟨4, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (-12, 11, 24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
noncomputable def moves8_part_0233 : MoveTable := (.node moves8_part_0231 moves8_part_0232)
noncomputable def moves8_part_0234 : MoveTable := (.node moves8_part_0230 moves8_part_0233)
noncomputable def moves8_part_0235 : MoveTable := (.node moves8_part_0227 moves8_part_0234)
noncomputable def moves8_part_0236 : MoveTable := (.leaf (⟨4, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9,
    0x298d0, 0xb128b4984050ce570617956337a1ac, 0⟩))
noncomputable def moves8_part_0237 : MoveTable := (.leaf (⟨8, 27, (11, 0, 0), ((-21, -12, -16),
    (-16, 24, 3), (-12, -11, 24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
noncomputable def moves8_part_0238 : MoveTable := (.node moves8_part_0236 moves8_part_0237)
noncomputable def moves8_part_0239 : MoveTable := (.leaf (⟨10, 26, (18, 0, 0), ((21, 16, -12), (16,
    -3, 24), (-12, 24, 11)), 0xe1, 0xc4e8,
    0x28682244d586067da542b0f3ac5d7, 0⟩))
noncomputable def moves8_part_0240 : MoveTable := (.leaf (⟨5, 24, (11, 0, 0), ((-21, -16, -12),
    (-12, 24,
    -11), (16, -3, -24)), 0x87, 0x2b10a, 0x494e4a9ae80056314df482a2eb324d, 0⟩))
noncomputable def moves8_part_0241 : MoveTable := (.node moves8_part_0239 moves8_part_0240)
noncomputable def moves8_part_0242 : MoveTable := (.node moves8_part_0238 moves8_part_0241)
noncomputable def moves8_part_0243 : MoveTable := (.leaf (⟨0, 28, (0, 11, 0), ((-29, 0, 0), (0, -21,
    -20), (0, -20, 21)), 0xd8, 0x2508b,
    0x231a7039e38cab611825a291782d33, 0⟩))
noncomputable def moves8_part_0244 : MoveTable := (.leaf (⟨1, 28, (0, 16, 0), ((-29, 0, 0), (0, 20,
    21),
    (0, -21, 20)), 0x1b, 0x2c2c2, 0x4428954eeb104c58d6566808f60cee, 0⟩))
noncomputable def moves8_part_0245 : MoveTable := (.node moves8_part_0243 moves8_part_0244)
noncomputable def moves8_part_0246 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0248 : MoveTable := (.node moves8_part_0246 moves8_part_0247)
noncomputable def moves8_part_0249 : MoveTable := (.node moves8_part_0245 moves8_part_0248)
noncomputable def moves8_part_0250 : MoveTable := (.node moves8_part_0242 moves8_part_0249)
noncomputable def moves8_part_0251 : MoveTable := (.node moves8_part_0235 moves8_part_0250)
noncomputable def moves8_part_0252 : MoveTable := (.node moves8_part_0220 moves8_part_0251)
noncomputable def moves8_part_0253 : MoveTable := (.node moves8_part_0189 moves8_part_0252)
noncomputable def moves8_part_0254 : MoveTable := (.node moves8_part_0126 moves8_part_0253)
noncomputable def moves8_part_0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x22aefad0b24ac730b22d320ee85802, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
noncomputable def moves8_part_0256 : MoveTable := (.leaf (⟨1, 1,
    (2, 0, 0), ((-1, 2, -2), (2, 2, 1), (-2, 1, 2)), 0, 0x270d, 0x8cc27b2eed022099098ea0c8532aaf,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
noncomputable def moves8_part_0257 : MoveTable := (.node moves8_part_0255 moves8_part_0256)
noncomputable def moves8_part_0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x7411101a9655d676bcb56492110c93,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
noncomputable def moves8_part_0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x916957dd4498d696c581102d071d06,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_0260 : MoveTable := (.node moves8_part_0258 moves8_part_0259)
noncomputable def moves8_part_0261 : MoveTable := (.node moves8_part_0257 moves8_part_0260)
noncomputable def moves8_part_0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0264 : MoveTable := (.node moves8_part_0262 moves8_part_0263)
noncomputable def moves8_part_0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0267 : MoveTable := (.node moves8_part_0265 moves8_part_0266)
noncomputable def moves8_part_0268 : MoveTable := (.node moves8_part_0264 moves8_part_0267)
noncomputable def moves8_part_0269 : MoveTable := (.node moves8_part_0261 moves8_part_0268)
noncomputable def moves8_part_0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0272 : MoveTable := (.node moves8_part_0270 moves8_part_0271)
noncomputable def moves8_part_0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0275 : MoveTable := (.node moves8_part_0273 moves8_part_0274)
noncomputable def moves8_part_0276 : MoveTable := (.node moves8_part_0272 moves8_part_0275)
noncomputable def moves8_part_0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0279 : MoveTable := (.node moves8_part_0277 moves8_part_0278)
noncomputable def moves8_part_0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_0282 : MoveTable := (.node moves8_part_0280 moves8_part_0281)
noncomputable def moves8_part_0283 : MoveTable := (.node moves8_part_0279 moves8_part_0282)
noncomputable def moves8_part_0284 : MoveTable := (.node moves8_part_0276 moves8_part_0283)
noncomputable def moves8_part_0285 : MoveTable := (.node moves8_part_0269 moves8_part_0284)
noncomputable def moves8_part_0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0288 : MoveTable := (.node moves8_part_0286 moves8_part_0287)
noncomputable def moves8_part_0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0290 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0291 : MoveTable := (.node moves8_part_0289 moves8_part_0290)
noncomputable def moves8_part_0292 : MoveTable := (.node moves8_part_0288 moves8_part_0291)
noncomputable def moves8_part_0293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0295 : MoveTable := (.node moves8_part_0293 moves8_part_0294)
noncomputable def moves8_part_0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0298 : MoveTable := (.node moves8_part_0296 moves8_part_0297)
noncomputable def moves8_part_0299 : MoveTable := (.node moves8_part_0295 moves8_part_0298)
noncomputable def moves8_part_0300 : MoveTable := (.node moves8_part_0292 moves8_part_0299)
noncomputable def moves8_part_0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0303 : MoveTable := (.node moves8_part_0301 moves8_part_0302)
noncomputable def moves8_part_0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0305 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0306 : MoveTable := (.node moves8_part_0304 moves8_part_0305)
noncomputable def moves8_part_0307 : MoveTable := (.node moves8_part_0303 moves8_part_0306)
noncomputable def moves8_part_0308 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0310 : MoveTable := (.node moves8_part_0308 moves8_part_0309)
noncomputable def moves8_part_0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0313 : MoveTable := (.node moves8_part_0311 moves8_part_0312)
noncomputable def moves8_part_0314 : MoveTable := (.node moves8_part_0310 moves8_part_0313)
noncomputable def moves8_part_0315 : MoveTable := (.node moves8_part_0307 moves8_part_0314)
noncomputable def moves8_part_0316 : MoveTable := (.node moves8_part_0300 moves8_part_0315)
noncomputable def moves8_part_0317 : MoveTable := (.node moves8_part_0285 moves8_part_0316)
noncomputable def moves8_part_0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
noncomputable def moves8_part_0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x4326f386b614a0b251a653925bc403,
    0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
noncomputable def moves8_part_0320 : MoveTable := (.node moves8_part_0318 moves8_part_0319)
noncomputable def moves8_part_0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4),
    (-4, 0, -3), (0, 5, 0)), 0x63, 0, 0xb54277cd885c24233684182372a5ca,
    0x14b2d31bce895448301453333afcb74ef60c0d⟩))
noncomputable def moves8_part_0322 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0x4dd4070cb1236861424b99d15659e1,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
noncomputable def moves8_part_0323 : MoveTable := (.node moves8_part_0321 moves8_part_0322)
noncomputable def moves8_part_0324 : MoveTable := (.node moves8_part_0320 moves8_part_0323)
noncomputable def moves8_part_0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0,
    0), (0, -3, -4), (0, 4, -3)), 0x72, 0, 0x339e22b1a14254b390609d63785a54,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
noncomputable def moves8_part_0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0xb5e9594e11010675a5486082e698af,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
noncomputable def moves8_part_0327 : MoveTable := (.node moves8_part_0325 moves8_part_0326)
noncomputable def moves8_part_0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_0330 : MoveTable := (.node moves8_part_0328 moves8_part_0329)
noncomputable def moves8_part_0331 : MoveTable := (.node moves8_part_0327 moves8_part_0330)
noncomputable def moves8_part_0332 : MoveTable := (.node moves8_part_0324 moves8_part_0331)
noncomputable def moves8_part_0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0335 : MoveTable := (.node moves8_part_0333 moves8_part_0334)
noncomputable def moves8_part_0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0338 : MoveTable := (.node moves8_part_0336 moves8_part_0337)
noncomputable def moves8_part_0339 : MoveTable := (.node moves8_part_0335 moves8_part_0338)
noncomputable def moves8_part_0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0342 : MoveTable := (.node moves8_part_0340 moves8_part_0341)
noncomputable def moves8_part_0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0345 : MoveTable := (.node moves8_part_0343 moves8_part_0344)
noncomputable def moves8_part_0346 : MoveTable := (.node moves8_part_0342 moves8_part_0345)
noncomputable def moves8_part_0347 : MoveTable := (.node moves8_part_0339 moves8_part_0346)
noncomputable def moves8_part_0348 : MoveTable := (.node moves8_part_0332 moves8_part_0347)
noncomputable def moves8_part_0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_0351 : MoveTable := (.node moves8_part_0349 moves8_part_0350)
noncomputable def moves8_part_0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0354 : MoveTable := (.node moves8_part_0352 moves8_part_0353)
noncomputable def moves8_part_0355 : MoveTable := (.node moves8_part_0351 moves8_part_0354)
noncomputable def moves8_part_0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0358 : MoveTable := (.node moves8_part_0356 moves8_part_0357)
noncomputable def moves8_part_0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0361 : MoveTable := (.node moves8_part_0359 moves8_part_0360)
noncomputable def moves8_part_0362 : MoveTable := (.node moves8_part_0358 moves8_part_0361)
noncomputable def moves8_part_0363 : MoveTable := (.node moves8_part_0355 moves8_part_0362)
noncomputable def moves8_part_0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0366 : MoveTable := (.node moves8_part_0364 moves8_part_0365)
noncomputable def moves8_part_0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0369 : MoveTable := (.node moves8_part_0367 moves8_part_0368)
noncomputable def moves8_part_0370 : MoveTable := (.node moves8_part_0366 moves8_part_0369)
noncomputable def moves8_part_0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0373 : MoveTable := (.node moves8_part_0371 moves8_part_0372)
noncomputable def moves8_part_0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0376 : MoveTable := (.node moves8_part_0374 moves8_part_0375)
noncomputable def moves8_part_0377 : MoveTable := (.node moves8_part_0373 moves8_part_0376)
noncomputable def moves8_part_0378 : MoveTable := (.node moves8_part_0370 moves8_part_0377)
noncomputable def moves8_part_0379 : MoveTable := (.node moves8_part_0363 moves8_part_0378)
noncomputable def moves8_part_0380 : MoveTable := (.node moves8_part_0348 moves8_part_0379)
noncomputable def moves8_part_0381 : MoveTable := (.node moves8_part_0317 moves8_part_0380)
noncomputable def moves8_part_0382 : MoveTable := (.leaf (⟨5, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
noncomputable def moves8_part_0383 : MoveTable := (.leaf (⟨11, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0, 0x261cf6c38a990e6a8e4d6e2c49057b49b01d66⟩))
noncomputable def moves8_part_0384 : MoveTable := (.node moves8_part_0382 moves8_part_0383)
noncomputable def moves8_part_0385 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (-6, 13, -18)), 0x9c, 0xd702, 0,
    0x1c30a392a476c9df00ed7243be16d254d30965⟩))
noncomputable def moves8_part_0386 : MoveTable := (.leaf (⟨4, 20, (15, 0, 0), ((-3, 6, -22), (18,
    -13, -6), (-14, -18, -3)), 0x39, 0xd0d4, 0, 0x30e64e8f35a09bae45cd51c3a840237630f63a⟩))
noncomputable def moves8_part_0387 : MoveTable := (.node moves8_part_0385 moves8_part_0386)
noncomputable def moves8_part_0388 : MoveTable := (.node moves8_part_0384 moves8_part_0387)
noncomputable def moves8_part_0389 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0), ((3, 6, -22), (-18,
    -13, -6), (14, -18, -3)), 0x6c,
    0xd898, 0, 0x30e4c2c67d26ce22b92c9771eda400947d47a1⟩))
noncomputable def moves8_part_0390 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -18,
    -14), (-22, 6, -3), (6, 13, -18)), 0x36, 0xd423, 0,
    0x1c366e3497101266bd062f36a93ab41e72ac46⟩))
noncomputable def moves8_part_0391 : MoveTable := (.node moves8_part_0389 moves8_part_0390)
noncomputable def moves8_part_0392 : MoveTable := (.leaf (⟨11, 4, (15, 0, 0), ((-3, -14,
    18), (-6, 18, 13), (22, 3, 6)), 0x78, 0x1c445, 0, 0x261831511dbb915ea97535cd91af2a25832ce0⟩))
noncomputable def moves8_part_0393 : MoveTable := (.leaf (⟨5, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14, -3, 18)), 0xd2, 0x14741, 0,
    0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
noncomputable def moves8_part_0394 : MoveTable := (.node moves8_part_0392 moves8_part_0393)
noncomputable def moves8_part_0395 : MoveTable := (.node moves8_part_0391 moves8_part_0394)
noncomputable def moves8_part_0396 : MoveTable := (.node moves8_part_0388 moves8_part_0395)
noncomputable def moves8_part_0397 : MoveTable := (.leaf (⟨6, 13, (16, 0,
    0), ((13, -18, -6), (18, 14, -3), (-6, 3, -22)), 0x1b, 0x210ea, 0,
    0x2a3e09305350ec449a6582593cc7bec195d27d⟩))
noncomputable def moves8_part_0398 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, -6, 18), (6, 22,
    3), (-18, 3, 14)), 0xb1, 0x2b214, 0, 0x2e14115d981f28a47a3b378aac50a36c5cf0ce⟩))
noncomputable def moves8_part_0399 : MoveTable := (.node moves8_part_0397 moves8_part_0398)
noncomputable def moves8_part_0400 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, -6, 18), (-6,
    22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0,
    0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
noncomputable def moves8_part_0401 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558, 0, 0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
noncomputable def moves8_part_0402 : MoveTable := (.node moves8_part_0400 moves8_part_0401)
noncomputable def moves8_part_0403 : MoveTable := (.node moves8_part_0399 moves8_part_0402)
noncomputable def moves8_part_0404 : MoveTable := (.leaf (⟨6, 13, (7, 0, 0), ((-13, -6, -18), (-18,
    -3, 14), (6, -22, 3)), 0xd8, 0xca83,
    0, 0x756c1c247149b68b10e184d9f2f04ae69f574⟩))
noncomputable def moves8_part_0405 : MoveTable := (.leaf (⟨9, 10, (16, 0, 0), ((13, 18, -6), (6,
    3, 22), (-18, 14, 3)), 0x8d, 0x1d062, 0, 0x3754d0f24ba019e3b4e34c152b65960de65c6⟩))
noncomputable def moves8_part_0406 : MoveTable := (.node moves8_part_0404 moves8_part_0405)
noncomputable def moves8_part_0407 : MoveTable := (.leaf (⟨9, 10, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (18, 14, 3)), 0x72, 0x1d508, 0,
    0x37076447a26a66b09dc4e36c0abb568233b3c⟩))
noncomputable def moves8_part_0408 : MoveTable := (.leaf (⟨6, 13, (16, 0, 0), ((13, -6, -18), (18,
    -3, 14), (-6, -22, 3)), 0x27, 0xc615, 0, 0x754ab8813a0d233018975635e407e4fba2fb3⟩))
noncomputable def moves8_part_0409 : MoveTable := (.node moves8_part_0407 moves8_part_0408)
noncomputable def moves8_part_0410 : MoveTable := (.node moves8_part_0406 moves8_part_0409)
noncomputable def moves8_part_0411 : MoveTable := (.node moves8_part_0403 moves8_part_0410)
noncomputable def moves8_part_0412 : MoveTable := (.node moves8_part_0396 moves8_part_0411)
noncomputable def moves8_part_0413 : MoveTable := (.leaf (⟨9, 17, (15, 0, 0), ((-3, -14, -18), (-22,
    -3, 6), (6, -18, 13)),
    0x1e, 0x2909c, 0, 0x6e8c988d869ca8097ccfb84d9af51f50594c2⟩))
noncomputable def moves8_part_0414 : MoveTable := (.leaf (⟨4, 20, (15, 0, 0), ((-3,
    -22, 6), (18, -6, -13), (-14, -3, -18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
noncomputable def moves8_part_0415 : MoveTable := (.node moves8_part_0413 moves8_part_0414)
noncomputable def moves8_part_0416 : MoveTable := (.leaf (⟨5, 23, (8, 0, 0), ((3, 6, 22),
    (-14, 18, -3), (-18, -13, 6)), 0xc9, 0x2b881, 0, 0x25b9955ac320f5f2b689a87b890e00489cf5a3⟩))
noncomputable def moves8_part_0417 : MoveTable := (.leaf (⟨11, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13, 18)), 0x36, 0x2a318, 0,
    0x11a4f6ee3447b2fbab8d982caa67e51050489⟩))
noncomputable def moves8_part_0418 : MoveTable := (.node moves8_part_0416 moves8_part_0417)
noncomputable def moves8_part_0419 : MoveTable := (.node moves8_part_0415 moves8_part_0418)
noncomputable def moves8_part_0420 : MoveTable := (.leaf (⟨11, 22, (15, 0, 0), ((-3,
    18, -14), (22, 6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1, 0,
    0x11389bc76e74c3077d75768232f356454902a⟩))
noncomputable def moves8_part_0421 : MoveTable := (.leaf (⟨5, 23, (15, 0, 0), ((-3, 6, 22), (14, 18,
    -3), (18, -13, 6)), 0x63, 0x2b214, 0, 0x25b7c198d28b33d0d1b578b49020720571b7b9⟩))
noncomputable def moves8_part_0422 : MoveTable := (.node moves8_part_0420 moves8_part_0421)
noncomputable def moves8_part_0423 : MoveTable := (.leaf (⟨4, 20, (8, 0, 0), ((3, -22, 6), (-18, -6,
    -13), (14, -3, -18)), 0x78, 0x29503, 0,
    0x1d8b3d33830d4a978b45f326806ad9c828e83d⟩))
noncomputable def moves8_part_0424 : MoveTable := (.leaf (⟨9, 17, (8, 0, 0), ((3, -14, -18), (22,
    -3, 6), (-6, -18, 13)), 0xb4, 0x298d0, 0, 0x6ee503b43251c7679b9015868ea7b6c9118ab⟩))
noncomputable def moves8_part_0425 : MoveTable := (.node moves8_part_0423 moves8_part_0424)
noncomputable def moves8_part_0426 : MoveTable := (.node moves8_part_0422 moves8_part_0425)
noncomputable def moves8_part_0427 : MoveTable := (.node moves8_part_0419 moves8_part_0426)
noncomputable def moves8_part_0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0430 : MoveTable := (.node moves8_part_0428 moves8_part_0429)
noncomputable def moves8_part_0431 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0433 : MoveTable := (.node moves8_part_0431 moves8_part_0432)
noncomputable def moves8_part_0434 : MoveTable := (.node moves8_part_0430 moves8_part_0433)
noncomputable def moves8_part_0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0436 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0437 : MoveTable := (.node moves8_part_0435 moves8_part_0436)
noncomputable def moves8_part_0438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0440 : MoveTable := (.node moves8_part_0438 moves8_part_0439)
noncomputable def moves8_part_0441 : MoveTable := (.node moves8_part_0437 moves8_part_0440)
noncomputable def moves8_part_0442 : MoveTable := (.node moves8_part_0434 moves8_part_0441)
noncomputable def moves8_part_0443 : MoveTable := (.node moves8_part_0427 moves8_part_0442)
noncomputable def moves8_part_0444 : MoveTable := (.node moves8_part_0412 moves8_part_0443)
noncomputable def moves8_part_0445 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
noncomputable def moves8_part_0446 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0),
    ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x75d75129e63c813244b60a06d65209,
    0⟩))
noncomputable def moves8_part_0447 : MoveTable := (.node moves8_part_0445 moves8_part_0446)
noncomputable def moves8_part_0448 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x33d42aaeee98247b16244c28c68d01, 0⟩))
noncomputable def moves8_part_0449 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21, 20, 0), (20,
    21, 0), (0, 0, 29)), 0xb4, 0x2508b, 0x1b030425b42163638253589cfb9aaa, 0⟩))
noncomputable def moves8_part_0450 : MoveTable := (.node moves8_part_0448 moves8_part_0449)
noncomputable def moves8_part_0451 : MoveTable := (.node moves8_part_0447 moves8_part_0450)
noncomputable def moves8_part_0452 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (-16, -12, 21)), 0x93, 0x19115,
    0x9903070af65828a299ec6caa78a123, 0⟩))
noncomputable def moves8_part_0453 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, 24, -16), (-16,
    -12,
    -21), (24, -11, -12)), 0xc9, 0x14e5, 0x59ea9b11f1734c282143a49812cee0, 0⟩))
noncomputable def moves8_part_0454 : MoveTable := (.node moves8_part_0452 moves8_part_0453)
noncomputable def moves8_part_0455 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 16, 24), (-24,
    -12, 11), (-16, 21, -12)), 0x87, 0xb82a,
    0x41c724b635619e55028b142c4bcdc1, 0⟩))
noncomputable def moves8_part_0456 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, -16, 24), (16,
    -21,
    -12), (-24, -12, -11)), 0x4b, 0x8953, 0x616979003382903719a2ad96f3c524, 0⟩))
noncomputable def moves8_part_0457 : MoveTable := (.node moves8_part_0455 moves8_part_0456)
noncomputable def moves8_part_0458 : MoveTable := (.node moves8_part_0454 moves8_part_0457)
noncomputable def moves8_part_0459 : MoveTable := (.node moves8_part_0451 moves8_part_0458)
noncomputable def moves8_part_0460 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, -16, 24), (-16,
    -21, -12), (24, -12, -11)), 0xe1,
    0x86ac, 0x98412bd0ac1a150134ce226277aed5, 0⟩))
noncomputable def moves8_part_0461 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11), (16, 21, -12)), 0xd2, 0xb544, 0xac5a990ce82bccc5d00a0ba7725a02, 0⟩))
noncomputable def moves8_part_0462 : MoveTable := (.node moves8_part_0460 moves8_part_0461)
noncomputable def moves8_part_0463 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (-24, -11, -12)), 0x63, 0x1b1a,
    0x8bc964d4eb119ae1a91005e650b254, 0⟩))
noncomputable def moves8_part_0464 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 24, 16), (24,
    11,
    -12), (16, -12, 21)), 0xc6, 0x19aa0, 0xb5c4e804935500b63cc51a5113d64d, 0⟩))
noncomputable def moves8_part_0465 : MoveTable := (.node moves8_part_0463 moves8_part_0464)
noncomputable def moves8_part_0466 : MoveTable := (.node moves8_part_0462 moves8_part_0465)
noncomputable def moves8_part_0467 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (12, 16, -21)), 0x27, 0x1422b,
    0x408b49bef619935838e05922c0c9aa, 0⟩))
noncomputable def moves8_part_0468 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, -24, 12), (24, 3,
    -16), (-12, -16, -21)), 0xd8, 0x29503, 0x5b2e43a9b28d8c878eb0080a9989d4, 0⟩))
noncomputable def moves8_part_0469 : MoveTable := (.node moves8_part_0467 moves8_part_0468)
noncomputable def moves8_part_0470 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x931446ac31038f0a99237d2c2ba265, 0⟩))
noncomputable def moves8_part_0471 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, 12, -24), (-24,
    -16,
    3), (12, -21, -16)), 0x1b, 0xd0d4, 0x2cc2e051227d47089ac8b9d6d6488a, 0⟩))
noncomputable def moves8_part_0472 : MoveTable := (.node moves8_part_0470 moves8_part_0471)
noncomputable def moves8_part_0473 : MoveTable := (.node moves8_part_0469 moves8_part_0472)
noncomputable def moves8_part_0474 : MoveTable := (.node moves8_part_0466 moves8_part_0473)
noncomputable def moves8_part_0475 : MoveTable := (.node moves8_part_0459 moves8_part_0474)
noncomputable def moves8_part_0476 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, 12, -24), (24,
    -16, 3), (-12, -21, -16)), 0xe4,
    0xd898, 0x126807066580eaf458d15124c6acf7, 0⟩))
noncomputable def moves8_part_0477 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -12, -24),
    (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x8856d2299281dc01a4d52cd1715a8f, 0⟩))
noncomputable def moves8_part_0478 : MoveTable := (.node moves8_part_0476 moves8_part_0477)
noncomputable def moves8_part_0479 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (12, -16, -21)), 0x27, 0x29622,
    0x9354725d8b41ad18546fa385349401, 0⟩))
noncomputable def moves8_part_0480 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3,
    16), (-12, 16, -21)), 0xd8, 0x14741, 0xb5df3a1448aa4c301dd0536416448b, 0⟩))
noncomputable def moves8_part_0481 : MoveTable := (.node moves8_part_0479 moves8_part_0480)
noncomputable def moves8_part_0482 : MoveTable := (.node moves8_part_0478 moves8_part_0481)
noncomputable def moves8_part_0483 : MoveTable := (.leaf (⟨10, 25, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (-16, -3, -24)), 0x87, 0x232a8,
    0x706039466fab6f6124b45914041d86, 0⟩))
noncomputable def moves8_part_0484 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, -16, 12), (-16,
    -3,
    24), (-12, -24, -11)), 0xe1, 0xd702, 0x44d956c9f1b860e28cea32c0415934, 0⟩))
noncomputable def moves8_part_0485 : MoveTable := (.node moves8_part_0483 moves8_part_0484)
noncomputable def moves8_part_0486 : MoveTable := (.leaf (⟨10, 25, (11, 0, 0), ((-21, 12, 16), (-12,
    11, -24), (-16, -24, -3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
noncomputable def moves8_part_0487 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, 12, -16), (16,
    24,
    -3), (12, -11, -24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
noncomputable def moves8_part_0488 : MoveTable := (.node moves8_part_0486 moves8_part_0487)
noncomputable def moves8_part_0489 : MoveTable := (.node moves8_part_0485 moves8_part_0488)
noncomputable def moves8_part_0490 : MoveTable := (.node moves8_part_0482 moves8_part_0489)
noncomputable def moves8_part_0491 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, 12, -16), (-16,
    24, -3), (-12, -11, -24)), 0xc9,
    0x298d0, 0xb128b4984050ce570617956337a1ac, 0⟩))
noncomputable def moves8_part_0492 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 12, 16),
    (12, 11, -24), (16, -24, -3)), 0xc6, 0x1ca0a, 0x5216c2180711534addb6849d30bc71, 0⟩))
noncomputable def moves8_part_0493 : MoveTable := (.node moves8_part_0491 moves8_part_0492)
noncomputable def moves8_part_0494 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (12, -24, -11)), 0x4b, 0xd423,
    0x8be4dab2687403751c65a26c220166, 0⟩))
noncomputable def moves8_part_0495 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24,
    11), (16, -3, -24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
noncomputable def moves8_part_0496 : MoveTable := (.node moves8_part_0494 moves8_part_0495)
noncomputable def moves8_part_0497 : MoveTable := (.node moves8_part_0493 moves8_part_0496)
noncomputable def moves8_part_0498 : MoveTable := (.leaf (⟨0, 29, (0, 16, 0), ((-29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0x1b, 0x2c419,
    0x8a15592576200e384e970b58513dc6, 0⟩))
noncomputable def moves8_part_0499 : MoveTable := (.leaf (⟨0, 29, (0, 11, 0), ((-29, 0, 0), (0, -21,
    20),
    (0, 20, 21)), 0x27, 0x2508b, 0x794cd7044cbce90180e44d6c85c64a, 0⟩))
noncomputable def moves8_part_0500 : MoveTable := (.node moves8_part_0498 moves8_part_0499)
noncomputable def moves8_part_0501 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0503 : MoveTable := (.node moves8_part_0501 moves8_part_0502)
noncomputable def moves8_part_0504 : MoveTable := (.node moves8_part_0500 moves8_part_0503)
noncomputable def moves8_part_0505 : MoveTable := (.node moves8_part_0497 moves8_part_0504)
noncomputable def moves8_part_0506 : MoveTable := (.node moves8_part_0490 moves8_part_0505)
noncomputable def moves8_part_0507 : MoveTable := (.node moves8_part_0475 moves8_part_0506)
noncomputable def moves8_part_0508 : MoveTable := (.node moves8_part_0444 moves8_part_0507)
noncomputable def moves8_part_0509 : MoveTable := (.node moves8_part_0381 moves8_part_0508)
noncomputable def moves8_part_0510 : MoveTable := (.node moves8_part_0254 moves8_part_0509)
noncomputable def moves8_part_0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x8b4ab386e073ec6a208a9b2a910e50, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
noncomputable def moves8_part_0512 : MoveTable := (.leaf (⟨10, 3,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c,
    0xa163b8c88b42c1cd2b2cab4bbc8a, 0x2fa7c38d4c97db06a08d278128c7c8f6471588⟩))
noncomputable def moves8_part_0513 : MoveTable := (.node moves8_part_0511 moves8_part_0512)
noncomputable def moves8_part_0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2,
    0x64d3518a12451447b8d66c56509c17, 0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
noncomputable def moves8_part_0515 : MoveTable := (.leaf (⟨10, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_0516 : MoveTable := (.node moves8_part_0514 moves8_part_0515)
noncomputable def moves8_part_0517 : MoveTable := (.node moves8_part_0513 moves8_part_0516)
noncomputable def moves8_part_0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0519 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0520 : MoveTable := (.node moves8_part_0518 moves8_part_0519)
noncomputable def moves8_part_0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0523 : MoveTable := (.node moves8_part_0521 moves8_part_0522)
noncomputable def moves8_part_0524 : MoveTable := (.node moves8_part_0520 moves8_part_0523)
noncomputable def moves8_part_0525 : MoveTable := (.node moves8_part_0517 moves8_part_0524)
noncomputable def moves8_part_0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0528 : MoveTable := (.node moves8_part_0526 moves8_part_0527)
noncomputable def moves8_part_0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0531 : MoveTable := (.node moves8_part_0529 moves8_part_0530)
noncomputable def moves8_part_0532 : MoveTable := (.node moves8_part_0528 moves8_part_0531)
noncomputable def moves8_part_0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0534 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0535 : MoveTable := (.node moves8_part_0533 moves8_part_0534)
noncomputable def moves8_part_0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0538 : MoveTable := (.node moves8_part_0536 moves8_part_0537)
noncomputable def moves8_part_0539 : MoveTable := (.node moves8_part_0535 moves8_part_0538)
noncomputable def moves8_part_0540 : MoveTable := (.node moves8_part_0532 moves8_part_0539)
noncomputable def moves8_part_0541 : MoveTable := (.node moves8_part_0525 moves8_part_0540)
noncomputable def moves8_part_0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0544 : MoveTable := (.node moves8_part_0542 moves8_part_0543)
noncomputable def moves8_part_0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0547 : MoveTable := (.node moves8_part_0545 moves8_part_0546)
noncomputable def moves8_part_0548 : MoveTable := (.node moves8_part_0544 moves8_part_0547)
noncomputable def moves8_part_0549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0550 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0551 : MoveTable := (.node moves8_part_0549 moves8_part_0550)
noncomputable def moves8_part_0552 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0554 : MoveTable := (.node moves8_part_0552 moves8_part_0553)
noncomputable def moves8_part_0555 : MoveTable := (.node moves8_part_0551 moves8_part_0554)
noncomputable def moves8_part_0556 : MoveTable := (.node moves8_part_0548 moves8_part_0555)
noncomputable def moves8_part_0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0559 : MoveTable := (.node moves8_part_0557 moves8_part_0558)
noncomputable def moves8_part_0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_0561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0562 : MoveTable := (.node moves8_part_0560 moves8_part_0561)
noncomputable def moves8_part_0563 : MoveTable := (.node moves8_part_0559 moves8_part_0562)
noncomputable def moves8_part_0564 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0565 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0566 : MoveTable := (.node moves8_part_0564 moves8_part_0565)
noncomputable def moves8_part_0567 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0569 : MoveTable := (.node moves8_part_0567 moves8_part_0568)
noncomputable def moves8_part_0570 : MoveTable := (.node moves8_part_0566 moves8_part_0569)
noncomputable def moves8_part_0571 : MoveTable := (.node moves8_part_0563 moves8_part_0570)
noncomputable def moves8_part_0572 : MoveTable := (.node moves8_part_0556 moves8_part_0571)
noncomputable def moves8_part_0573 : MoveTable := (.node moves8_part_0541 moves8_part_0572)
noncomputable def moves8_part_0574 : MoveTable := (.leaf (⟨11, 1, (2,
    0, 0), ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x1c22aab84da193661cb79a08b03e41,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
noncomputable def moves8_part_0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0, 3)), 0x39, 0, 0x620cbad0e38004f885536a5d729256,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
noncomputable def moves8_part_0576 : MoveTable := (.node moves8_part_0574 moves8_part_0575)
noncomputable def moves8_part_0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0,
    -5, 0), (-4, 0, -3)), 0x39, 0, 0xac4436c1ca4d2c62b2e7012530a1eb,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
noncomputable def moves8_part_0578 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (4, 3, 0)), 0x2d, 0, 0x44d64780323b2e5352c980d51755a2,
    0xe9dd4c8c5af9181658be6da69449339d141c1⟩))
noncomputable def moves8_part_0579 : MoveTable := (.node moves8_part_0577 moves8_part_0578)
noncomputable def moves8_part_0580 : MoveTable := (.node moves8_part_0576 moves8_part_0579)
noncomputable def moves8_part_0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0xbad53a25106b1eeb56511100609c65,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
noncomputable def moves8_part_0582 : MoveTable := (.leaf (⟨3, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x208c0384a3ada32635cf5de6a4d208,
    0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
noncomputable def moves8_part_0583 : MoveTable := (.node moves8_part_0581 moves8_part_0582)
noncomputable def moves8_part_0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_0586 : MoveTable := (.node moves8_part_0584 moves8_part_0585)
noncomputable def moves8_part_0587 : MoveTable := (.node moves8_part_0583 moves8_part_0586)
noncomputable def moves8_part_0588 : MoveTable := (.node moves8_part_0580 moves8_part_0587)
noncomputable def moves8_part_0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0591 : MoveTable := (.node moves8_part_0589 moves8_part_0590)
noncomputable def moves8_part_0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0594 : MoveTable := (.node moves8_part_0592 moves8_part_0593)
noncomputable def moves8_part_0595 : MoveTable := (.node moves8_part_0591 moves8_part_0594)
noncomputable def moves8_part_0596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0598 : MoveTable := (.node moves8_part_0596 moves8_part_0597)
noncomputable def moves8_part_0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0601 : MoveTable := (.node moves8_part_0599 moves8_part_0600)
noncomputable def moves8_part_0602 : MoveTable := (.node moves8_part_0598 moves8_part_0601)
noncomputable def moves8_part_0603 : MoveTable := (.node moves8_part_0595 moves8_part_0602)
noncomputable def moves8_part_0604 : MoveTable := (.node moves8_part_0588 moves8_part_0603)
noncomputable def moves8_part_0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_0607 : MoveTable := (.node moves8_part_0605 moves8_part_0606)
noncomputable def moves8_part_0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0610 : MoveTable := (.node moves8_part_0608 moves8_part_0609)
noncomputable def moves8_part_0611 : MoveTable := (.node moves8_part_0607 moves8_part_0610)
noncomputable def moves8_part_0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0613 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0614 : MoveTable := (.node moves8_part_0612 moves8_part_0613)
noncomputable def moves8_part_0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0617 : MoveTable := (.node moves8_part_0615 moves8_part_0616)
noncomputable def moves8_part_0618 : MoveTable := (.node moves8_part_0614 moves8_part_0617)
noncomputable def moves8_part_0619 : MoveTable := (.node moves8_part_0611 moves8_part_0618)
noncomputable def moves8_part_0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0622 : MoveTable := (.node moves8_part_0620 moves8_part_0621)
noncomputable def moves8_part_0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0625 : MoveTable := (.node moves8_part_0623 moves8_part_0624)
noncomputable def moves8_part_0626 : MoveTable := (.node moves8_part_0622 moves8_part_0625)
noncomputable def moves8_part_0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0628 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0629 : MoveTable := (.node moves8_part_0627 moves8_part_0628)
noncomputable def moves8_part_0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0632 : MoveTable := (.node moves8_part_0630 moves8_part_0631)
noncomputable def moves8_part_0633 : MoveTable := (.node moves8_part_0629 moves8_part_0632)
noncomputable def moves8_part_0634 : MoveTable := (.node moves8_part_0626 moves8_part_0633)
noncomputable def moves8_part_0635 : MoveTable := (.node moves8_part_0619 moves8_part_0634)
noncomputable def moves8_part_0636 : MoveTable := (.node moves8_part_0604 moves8_part_0635)
noncomputable def moves8_part_0637 : MoveTable := (.node moves8_part_0573 moves8_part_0636)
noncomputable def moves8_part_0638 : MoveTable := (.leaf (⟨9, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
noncomputable def moves8_part_0639 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
noncomputable def moves8_part_0640 : MoveTable := (.node moves8_part_0638 moves8_part_0639)
noncomputable def moves8_part_0641 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, -18, -14), (22, 6,
    -3), (6, -13, 18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
noncomputable def moves8_part_0642 : MoveTable := (.leaf (⟨6, 5, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (14, 18, 3)), 0x93, 0xc615, 0, 0x2d093751461c7c958bbecdd4904354ea00f1f4⟩))
noncomputable def moves8_part_0643 : MoveTable := (.node moves8_part_0641 moves8_part_0642)
noncomputable def moves8_part_0644 : MoveTable := (.node moves8_part_0640 moves8_part_0643)
noncomputable def moves8_part_0645 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (14, -18, -3)), 0xc6, 0xca83, 0,
    0x2d03bb088e9b2e9b775b0b90566a18889a3f81⟩))
noncomputable def moves8_part_0646 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, 18, 14), (-22, 6,
    -3), (-6, -13, 18)), 0x9c, 0xc4e8, 0, 0x200955fa674c155f7c1db2d990f4c3a2959448⟩))
noncomputable def moves8_part_0647 : MoveTable := (.node moves8_part_0645 moves8_part_0646)
noncomputable def moves8_part_0648 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (-22, -3, -6)), 0x78, 0x1c445, 0,
    0x261831511dbb915ea97535cd91af2a25832ce0⟩))
noncomputable def moves8_part_0649 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
noncomputable def moves8_part_0650 : MoveTable := (.node moves8_part_0648 moves8_part_0649)
noncomputable def moves8_part_0651 : MoveTable := (.node moves8_part_0647 moves8_part_0650)
noncomputable def moves8_part_0652 : MoveTable := (.node moves8_part_0644 moves8_part_0651)
noncomputable def moves8_part_0653 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)),
    0x4e, 0x2a0e1, 0, 0x283e85115b12fcc0bb6dc449b8e6b68185565c⟩))
noncomputable def moves8_part_0654 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0),
    ((13, -6, 18), (-18, 3, 14), (6, 22, 3)), 0x72, 0x2205d, 0,
    0x340298fc8864f9ac5753b35c246db4288df48c⟩))
noncomputable def moves8_part_0655 : MoveTable := (.node moves8_part_0653 moves8_part_0654)
noncomputable def moves8_part_0656 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0), ((13, 6, -18),
    (-6, 22, 3), (18, 3, 14)), 0xb1, 0x2885a, 0, 0x3026c06ce9567bd268a80ce5665b7849a8a796⟩))
noncomputable def moves8_part_0657 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, -18, -6), (18,
    -14, 3), (-6, -3, 22)), 0x1b, 0x22343, 0,
    0x34089e457983c50b33aadd7b0e984260deb364⟩))
noncomputable def moves8_part_0658 : MoveTable := (.node moves8_part_0656 moves8_part_0657)
noncomputable def moves8_part_0659 : MoveTable := (.node moves8_part_0655 moves8_part_0658)
noncomputable def moves8_part_0660 : MoveTable := (.leaf (⟨3, 14, (16, 0, 0), ((13,
    6, 18), (-18, -3, 14), (6, -22, 3)), 0x27, 0x14a58, 0,
    0x1a93e213f0a6cd54e15e6ba22d01b7096749b⟩))
noncomputable def moves8_part_0661 : MoveTable := (.leaf (⟨10, 11, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (-6, -3, -22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
noncomputable def moves8_part_0662 : MoveTable := (.node moves8_part_0660 moves8_part_0661)
noncomputable def moves8_part_0663 : MoveTable := (.leaf (⟨5, 14, (7, 0, 0), ((-13, 18, -6), (18,
    14, 3), (-6, 3, 22)), 0xb1, 0x14741, 0,
    0x1a0f1e69162775eabccd4283509a62c32337d⟩))
noncomputable def moves8_part_0664 : MoveTable := (.leaf (⟨7, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
noncomputable def moves8_part_0665 : MoveTable := (.node moves8_part_0663 moves8_part_0664)
noncomputable def moves8_part_0666 : MoveTable := (.node moves8_part_0662 moves8_part_0665)
noncomputable def moves8_part_0667 : MoveTable := (.node moves8_part_0659 moves8_part_0666)
noncomputable def moves8_part_0668 : MoveTable := (.node moves8_part_0652 moves8_part_0667)
noncomputable def moves8_part_0669 : MoveTable := (.leaf (⟨4, 18, (8, 0, 0), ((3, 14, 18), (6, -18,
    13), (22, 3, -6)),
    0x87, 0x2b214, 0, 0x526c60bb8f1cb0514abfbb2e9cc4933339940⟩))
noncomputable def moves8_part_0670 : MoveTable := (.leaf (⟨9, 2, (15, 0, 0), ((-3,
    -22, 6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0,
    0x1f9a9db1921d79e2c957494094da58c0ce0b70⟩))
noncomputable def moves8_part_0671 : MoveTable := (.node moves8_part_0669 moves8_part_0670)
noncomputable def moves8_part_0672 : MoveTable := (.leaf (⟨6, 20, (8, 0, 0), ((3, 6, 22),
    (-18, -13, 6), (14, -18, 3)), 0x93, 0x298d0, 0, 0x1d8824d6a3d9347335916ebd8c8d100ead7621⟩))
noncomputable def moves8_part_0673 : MoveTable := (.leaf (⟨10, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6, 13, 18)), 0x9c, 0x22343, 0,
    0x6fd36b0ecc49c1794c82565b3688dcce20547⟩))
noncomputable def moves8_part_0674 : MoveTable := (.node moves8_part_0672 moves8_part_0673)
noncomputable def moves8_part_0675 : MoveTable := (.node moves8_part_0671 moves8_part_0674)
noncomputable def moves8_part_0676 : MoveTable := (.leaf (⟨3, 0, (8, 0, 0), ((3, -18,
    14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea, 0,
    0x103059d7ea55cb476df1578a70e3d2644144b⟩))
noncomputable def moves8_part_0677 : MoveTable := (.leaf (⟨7, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14, 18, -3)), 0x6c, 0x21685, 0, 0x2166ca3ac20ee2e56cddfa6224629a8150bf94⟩))
noncomputable def moves8_part_0678 : MoveTable := (.node moves8_part_0676 moves8_part_0677)
noncomputable def moves8_part_0679 : MoveTable := (.leaf (⟨3, 2, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (14, -3, -18)), 0x2d, 0x22343, 0,
    0x1f9bb9128b4f5a13aa4db136006bd18a186c5c⟩))
noncomputable def moves8_part_0680 : MoveTable := (.leaf (⟨8, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42, 0, 0x33ee4765460cd71d4aa457960a86bf6402ce6⟩))
noncomputable def moves8_part_0681 : MoveTable := (.node moves8_part_0679 moves8_part_0680)
noncomputable def moves8_part_0682 : MoveTable := (.node moves8_part_0678 moves8_part_0681)
noncomputable def moves8_part_0683 : MoveTable := (.node moves8_part_0675 moves8_part_0682)
noncomputable def moves8_part_0684 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0686 : MoveTable := (.node moves8_part_0684 moves8_part_0685)
noncomputable def moves8_part_0687 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0689 : MoveTable := (.node moves8_part_0687 moves8_part_0688)
noncomputable def moves8_part_0690 : MoveTable := (.node moves8_part_0686 moves8_part_0689)
noncomputable def moves8_part_0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0692 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0693 : MoveTable := (.node moves8_part_0691 moves8_part_0692)
noncomputable def moves8_part_0694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0696 : MoveTable := (.node moves8_part_0694 moves8_part_0695)
noncomputable def moves8_part_0697 : MoveTable := (.node moves8_part_0693 moves8_part_0696)
noncomputable def moves8_part_0698 : MoveTable := (.node moves8_part_0690 moves8_part_0697)
noncomputable def moves8_part_0699 : MoveTable := (.node moves8_part_0683 moves8_part_0698)
noncomputable def moves8_part_0700 : MoveTable := (.node moves8_part_0668 moves8_part_0699)
noncomputable def moves8_part_0701 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, 20, 0), (0, 0,
    29), (-20,
    21, 0)), 0x2d, 0x2c419, 0x325af2cd7120e1609eb27028242aec, 0⟩))
noncomputable def moves8_part_0702 : MoveTable := (.leaf (⟨2, 1, (11, 0, 0),
    ((-21, 0, -20), (0, -29, 0), (-20, 0, 21)), 0x6c, 0x2c053, 0x651560a1c224477054d22a4ef6c26b,
    0⟩))
noncomputable def moves8_part_0703 : MoveTable := (.node moves8_part_0701 moves8_part_0702)
noncomputable def moves8_part_0704 : MoveTable := (.leaf (⟨8, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
noncomputable def moves8_part_0705 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0), ((21, -20, 0), (0,
    0, 29), (-20, -21, 0)), 0xd2, 0x2521a, 0x38545219738655192d0499ed9962b, 0⟩))
noncomputable def moves8_part_0706 : MoveTable := (.node moves8_part_0704 moves8_part_0705)
noncomputable def moves8_part_0707 : MoveTable := (.node moves8_part_0703 moves8_part_0706)
noncomputable def moves8_part_0708 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0xda6555c44654ce8510b49c121bdb1, 0⟩))
noncomputable def moves8_part_0709 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
noncomputable def moves8_part_0710 : MoveTable := (.node moves8_part_0708 moves8_part_0709)
noncomputable def moves8_part_0711 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, -16, -24), (-16,
    21, -12), (24, 12, -11)), 0xe1, 0x1a868,
    0x50c1643251715a1592e9352a79c1e2, 0⟩))
noncomputable def moves8_part_0712 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, -16, 24), (24,
    12,
    11), (16, -21, -12)), 0x2d, 0x19942, 0x706f3b1050a2d40795868d52d1c907, 0⟩))
noncomputable def moves8_part_0713 : MoveTable := (.node moves8_part_0711 moves8_part_0712)
noncomputable def moves8_part_0714 : MoveTable := (.node moves8_part_0710 moves8_part_0713)
noncomputable def moves8_part_0715 : MoveTable := (.node moves8_part_0707 moves8_part_0714)
noncomputable def moves8_part_0716 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, 16, -24), (-16,
    -21, -12), (24, -12, -11)), 0x1e,
    0x1306c, 0xa18f584c4f22d372b82d1aac062232, 0⟩))
noncomputable def moves8_part_0717 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, 16, 24),
    (24, -12, 11), (16, 21, -12)), 0xd2, 0xb544, 0xac5a990ce82bccc5d00a0ba7725a02, 0⟩))
noncomputable def moves8_part_0718 : MoveTable := (.node moves8_part_0716 moves8_part_0717)
noncomputable def moves8_part_0719 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, -24, 16), (-16,
    12, 21), (-24, -11, -12)), 0x36, 0x2959,
    0x3a64078e2da4168ab1c6b04b3ba882, 0⟩))
noncomputable def moves8_part_0720 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, -24, -16), (24,
    11,
    -12), (16, -12, 21)), 0x39, 0x2a63, 0x8c0adb98744cce87b0222297604aae, 0⟩))
noncomputable def moves8_part_0721 : MoveTable := (.node moves8_part_0719 moves8_part_0720)
noncomputable def moves8_part_0722 : MoveTable := (.node moves8_part_0718 moves8_part_0721)
noncomputable def moves8_part_0723 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, 24, 12), (-12,
    -16, 21), (24, 3, 16)), 0x4e, 0x1c0a9,
    0x484d0bba92389769b083502ad2c5e8, 0⟩))
noncomputable def moves8_part_0724 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16,
    -21), (-24, -3, 16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
noncomputable def moves8_part_0725 : MoveTable := (.node moves8_part_0723 moves8_part_0724)
noncomputable def moves8_part_0726 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, 12, 24), (24,
    16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
noncomputable def moves8_part_0727 : MoveTable := (.leaf (⟨9, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16,
    3), (-12, 21, 16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
noncomputable def moves8_part_0728 : MoveTable := (.node moves8_part_0726 moves8_part_0727)
noncomputable def moves8_part_0729 : MoveTable := (.node moves8_part_0725 moves8_part_0728)
noncomputable def moves8_part_0730 : MoveTable := (.node moves8_part_0722 moves8_part_0729)
noncomputable def moves8_part_0731 : MoveTable := (.node moves8_part_0715 moves8_part_0730)
noncomputable def moves8_part_0732 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (-12, -21, -16)),
    0x1b, 0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
noncomputable def moves8_part_0733 : MoveTable := (.leaf (⟨9, 12, (8, 0, 0), ((11, 12,
    24), (-24, 16, 3), (-12, -21, 16)), 0x1b, 0x21a13, 0xb190e1a5f5b81a722832151702c66c, 0⟩))
noncomputable def moves8_part_0734 : MoveTable := (.node moves8_part_0732 moves8_part_0733)
noncomputable def moves8_part_0735 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16, 21), (24, -3, 16)), 0xe4,
    0x232a8, 0x29b58950f64c6411ecb0a60675e54, 0⟩))
noncomputable def moves8_part_0736 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, 24, 12), (-12,
    16, -21), (-24, 3, 16)), 0x1b, 0x5313, 0x195660de0c3ba76955226a8144122f, 0⟩))
noncomputable def moves8_part_0737 : MoveTable := (.node moves8_part_0735 moves8_part_0736)
noncomputable def moves8_part_0738 : MoveTable := (.node moves8_part_0734 moves8_part_0737)
noncomputable def moves8_part_0739 : MoveTable := (.leaf (⟨2, 26, (18, 0, 0), ((21, -16, -12), (16,
    3, 24), (-12, -24, 11)), 0x1e, 0x210ea,
    0x616678d6eeb3e920acd050103491a2, 0⟩))
noncomputable def moves8_part_0740 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, -16, 12), (-12,
    -24,
    -11), (16, 3, -24)), 0x87, 0x5313, 0x4ddb67c5d5a166c31c88128600c970, 0⟩))
noncomputable def moves8_part_0741 : MoveTable := (.node moves8_part_0739 moves8_part_0740)
noncomputable def moves8_part_0742 : MoveTable := (.leaf (⟨9,
    25, (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
noncomputable def moves8_part_0743 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, -12, 16), (16,
    24,
    -3), (12, -11, -24)), 0x9c, 0x2a644, 0x3942a44c711008985ccd7b96ca5a55, 0⟩))
noncomputable def moves8_part_0744 : MoveTable := (.node moves8_part_0742 moves8_part_0743)
noncomputable def moves8_part_0745 : MoveTable := (.node moves8_part_0741 moves8_part_0744)
noncomputable def moves8_part_0746 : MoveTable := (.node moves8_part_0738 moves8_part_0745)
noncomputable def moves8_part_0747 : MoveTable := (.leaf (⟨9, 25, (18, 0, 0), ((21, 12, -16), (12,
    11, 24), (16, -24, 3)), 0x39, 0x23a42,
    0x1c42f74e126dab74d04501c865b148, 0⟩))
noncomputable def moves8_part_0748 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24,
    -3), (12, 11, -24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
noncomputable def moves8_part_0749 : MoveTable := (.node moves8_part_0747 moves8_part_0748)
noncomputable def moves8_part_0750 : MoveTable := (.leaf (⟨2,
    20, (18, 0, 0), ((21, 16, -12), (-16, 3, -24), (-12, 24, 11)), 0x4b, 0xd423,
    0x8be4dab2687403751c65a26c220166, 0⟩))
noncomputable def moves8_part_0751 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0x508039060b399042d193ba6cd8beae, 0⟩))
noncomputable def moves8_part_0752 : MoveTable := (.node moves8_part_0750 moves8_part_0751)
noncomputable def moves8_part_0753 : MoveTable := (.node moves8_part_0749 moves8_part_0752)
noncomputable def moves8_part_0754 : MoveTable := (.leaf (⟨3, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x35e41b1c7ac6d2088a6821349a977, 0⟩))
noncomputable def moves8_part_0755 : MoveTable := (.leaf (⟨3, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    -21),
    (0, 21, -20)), 0x1b, 0x2c2c2, 0x4428954eeb104c58d6566808f60cee, 0⟩))
noncomputable def moves8_part_0756 : MoveTable := (.node moves8_part_0754 moves8_part_0755)
noncomputable def moves8_part_0757 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0759 : MoveTable := (.node moves8_part_0757 moves8_part_0758)
noncomputable def moves8_part_0760 : MoveTable := (.node moves8_part_0756 moves8_part_0759)
noncomputable def moves8_part_0761 : MoveTable := (.node moves8_part_0753 moves8_part_0760)
noncomputable def moves8_part_0762 : MoveTable := (.node moves8_part_0746 moves8_part_0761)
noncomputable def moves8_part_0763 : MoveTable := (.node moves8_part_0731 moves8_part_0762)
noncomputable def moves8_part_0764 : MoveTable := (.node moves8_part_0700 moves8_part_0763)
noncomputable def moves8_part_0765 : MoveTable := (.node moves8_part_0637 moves8_part_0764)
noncomputable def moves8_part_0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0xb384801a076b2219ac69a3e4a292b7, 0x2fa6ca1d7af8905038b4eb138d4416cd963905⟩))
noncomputable def moves8_part_0767 : MoveTable := (.leaf (⟨4, 1,
    (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c,
    0x21a951bcaa9304e041090da379b4eb, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
noncomputable def moves8_part_0768 : MoveTable := (.node moves8_part_0766 moves8_part_0767)
noncomputable def moves8_part_0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2), (-2, 2,
    1), (2, 1, 2)), 0, 0x19aa0,
    0x7411101a9655d676bcb56492110c93, 0x2dbe2a686762eccab0050572e87831d614b48f⟩))
noncomputable def moves8_part_0770 : MoveTable := (.leaf (⟨7, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_0771 : MoveTable := (.node moves8_part_0769 moves8_part_0770)
noncomputable def moves8_part_0772 : MoveTable := (.node moves8_part_0768 moves8_part_0771)
noncomputable def moves8_part_0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0774 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0775 : MoveTable := (.node moves8_part_0773 moves8_part_0774)
noncomputable def moves8_part_0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0778 : MoveTable := (.node moves8_part_0776 moves8_part_0777)
noncomputable def moves8_part_0779 : MoveTable := (.node moves8_part_0775 moves8_part_0778)
noncomputable def moves8_part_0780 : MoveTable := (.node moves8_part_0772 moves8_part_0779)
noncomputable def moves8_part_0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0783 : MoveTable := (.node moves8_part_0781 moves8_part_0782)
noncomputable def moves8_part_0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0786 : MoveTable := (.node moves8_part_0784 moves8_part_0785)
noncomputable def moves8_part_0787 : MoveTable := (.node moves8_part_0783 moves8_part_0786)
noncomputable def moves8_part_0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0789 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0790 : MoveTable := (.node moves8_part_0788 moves8_part_0789)
noncomputable def moves8_part_0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0793 : MoveTable := (.node moves8_part_0791 moves8_part_0792)
noncomputable def moves8_part_0794 : MoveTable := (.node moves8_part_0790 moves8_part_0793)
noncomputable def moves8_part_0795 : MoveTable := (.node moves8_part_0787 moves8_part_0794)
noncomputable def moves8_part_0796 : MoveTable := (.node moves8_part_0780 moves8_part_0795)
noncomputable def moves8_part_0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0799 : MoveTable := (.node moves8_part_0797 moves8_part_0798)
noncomputable def moves8_part_0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0801 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0802 : MoveTable := (.node moves8_part_0800 moves8_part_0801)
noncomputable def moves8_part_0803 : MoveTable := (.node moves8_part_0799 moves8_part_0802)
noncomputable def moves8_part_0804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0805 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0806 : MoveTable := (.node moves8_part_0804 moves8_part_0805)
noncomputable def moves8_part_0807 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0809 : MoveTable := (.node moves8_part_0807 moves8_part_0808)
noncomputable def moves8_part_0810 : MoveTable := (.node moves8_part_0806 moves8_part_0809)
noncomputable def moves8_part_0811 : MoveTable := (.node moves8_part_0803 moves8_part_0810)
noncomputable def moves8_part_0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0814 : MoveTable := (.node moves8_part_0812 moves8_part_0813)
noncomputable def moves8_part_0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_0816 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0817 : MoveTable := (.node moves8_part_0815 moves8_part_0816)
noncomputable def moves8_part_0818 : MoveTable := (.node moves8_part_0814 moves8_part_0817)
noncomputable def moves8_part_0819 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0820 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0821 : MoveTable := (.node moves8_part_0819 moves8_part_0820)
noncomputable def moves8_part_0822 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0824 : MoveTable := (.node moves8_part_0822 moves8_part_0823)
noncomputable def moves8_part_0825 : MoveTable := (.node moves8_part_0821 moves8_part_0824)
noncomputable def moves8_part_0826 : MoveTable := (.node moves8_part_0818 moves8_part_0825)
noncomputable def moves8_part_0827 : MoveTable := (.node moves8_part_0811 moves8_part_0826)
noncomputable def moves8_part_0828 : MoveTable := (.node moves8_part_0796 moves8_part_0827)
noncomputable def moves8_part_0829 : MoveTable := (.leaf (⟨1, 1, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (4, -3, 0)), 0xd2, 0, 0x1c22aab84da193661cb79a08b03e41,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
noncomputable def moves8_part_0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0, -3)), 0x39, 0, 0x620cbad0e38004f885536a5d729256,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
noncomputable def moves8_part_0831 : MoveTable := (.node moves8_part_0829 moves8_part_0830)
noncomputable def moves8_part_0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0xef14954e6989482c52ad8e19bd0c,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
noncomputable def moves8_part_0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
noncomputable def moves8_part_0834 : MoveTable := (.node moves8_part_0832 moves8_part_0833)
noncomputable def moves8_part_0835 : MoveTable := (.node moves8_part_0831 moves8_part_0834)
noncomputable def moves8_part_0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x339e22b1a14254b390609d63785a54,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
noncomputable def moves8_part_0837 : MoveTable := (.leaf (⟨3, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0xacef1b429221c034a16a7184f6142d,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
noncomputable def moves8_part_0838 : MoveTable := (.node moves8_part_0836 moves8_part_0837)
noncomputable def moves8_part_0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_0841 : MoveTable := (.node moves8_part_0839 moves8_part_0840)
noncomputable def moves8_part_0842 : MoveTable := (.node moves8_part_0838 moves8_part_0841)
noncomputable def moves8_part_0843 : MoveTable := (.node moves8_part_0835 moves8_part_0842)
noncomputable def moves8_part_0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0846 : MoveTable := (.node moves8_part_0844 moves8_part_0845)
noncomputable def moves8_part_0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0849 : MoveTable := (.node moves8_part_0847 moves8_part_0848)
noncomputable def moves8_part_0850 : MoveTable := (.node moves8_part_0846 moves8_part_0849)
noncomputable def moves8_part_0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0853 : MoveTable := (.node moves8_part_0851 moves8_part_0852)
noncomputable def moves8_part_0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0856 : MoveTable := (.node moves8_part_0854 moves8_part_0855)
noncomputable def moves8_part_0857 : MoveTable := (.node moves8_part_0853 moves8_part_0856)
noncomputable def moves8_part_0858 : MoveTable := (.node moves8_part_0850 moves8_part_0857)
noncomputable def moves8_part_0859 : MoveTable := (.node moves8_part_0843 moves8_part_0858)
noncomputable def moves8_part_0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_0862 : MoveTable := (.node moves8_part_0860 moves8_part_0861)
noncomputable def moves8_part_0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0865 : MoveTable := (.node moves8_part_0863 moves8_part_0864)
noncomputable def moves8_part_0866 : MoveTable := (.node moves8_part_0862 moves8_part_0865)
noncomputable def moves8_part_0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0869 : MoveTable := (.node moves8_part_0867 moves8_part_0868)
noncomputable def moves8_part_0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0872 : MoveTable := (.node moves8_part_0870 moves8_part_0871)
noncomputable def moves8_part_0873 : MoveTable := (.node moves8_part_0869 moves8_part_0872)
noncomputable def moves8_part_0874 : MoveTable := (.node moves8_part_0866 moves8_part_0873)
noncomputable def moves8_part_0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0877 : MoveTable := (.node moves8_part_0875 moves8_part_0876)
noncomputable def moves8_part_0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0880 : MoveTable := (.node moves8_part_0878 moves8_part_0879)
noncomputable def moves8_part_0881 : MoveTable := (.node moves8_part_0877 moves8_part_0880)
noncomputable def moves8_part_0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0884 : MoveTable := (.node moves8_part_0882 moves8_part_0883)
noncomputable def moves8_part_0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0887 : MoveTable := (.node moves8_part_0885 moves8_part_0886)
noncomputable def moves8_part_0888 : MoveTable := (.node moves8_part_0884 moves8_part_0887)
noncomputable def moves8_part_0889 : MoveTable := (.node moves8_part_0881 moves8_part_0888)
noncomputable def moves8_part_0890 : MoveTable := (.node moves8_part_0874 moves8_part_0889)
noncomputable def moves8_part_0891 : MoveTable := (.node moves8_part_0859 moves8_part_0890)
noncomputable def moves8_part_0892 : MoveTable := (.node moves8_part_0828 moves8_part_0891)
noncomputable def moves8_part_0893 : MoveTable := (.leaf (⟨2, 5, (8,
    0, 0), ((3, -22, -6), (18, 6, -13), (14, -3, 18)), 0x78, 0xc4e8, 0,
    0x2d08e1a793b485ecbdc99971cc804d44a7869c⟩))
noncomputable def moves8_part_0894 : MoveTable := (.leaf (⟨7, 17, (8, 0, 0), ((3, -14, 18), (22, -3,
    -6), (-6, -18, -13)), 0xe1, 0xd898, 0, 0x1c3a736162232ee33325ea0d41476bd36114cb⟩))
noncomputable def moves8_part_0895 : MoveTable := (.node moves8_part_0893 moves8_part_0894)
noncomputable def moves8_part_0896 : MoveTable := (.leaf (⟨2, 22, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (-6, 13, -18)), 0x63, 0x15119, 0,
    0x22011f8ddba93662e3eeacb441f9a98b24848a⟩))
noncomputable def moves8_part_0897 : MoveTable := (.leaf (⟨4, 19, (8, 0, 0), ((3, -6, 22), (18, -13,
    -6), (-14, -18, -3)), 0xc6, 0x1560c, 0, 0x2f19b3704e5e6c11aab68fc414235ca80175d5⟩))
noncomputable def moves8_part_0898 : MoveTable := (.node moves8_part_0896 moves8_part_0897)
noncomputable def moves8_part_0899 : MoveTable := (.node moves8_part_0895 moves8_part_0898)
noncomputable def moves8_part_0900 : MoveTable := (.leaf (⟨9, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)), 0x63, 0x1ca0a, 0,
    0x35324b6b6e5d1eaaf43c0d50d9e910105c3383⟩))
noncomputable def moves8_part_0901 : MoveTable := (.leaf (⟨8, 17, (15, 0, 0), ((-3, -18, -14), (-22,
    6, -3), (6, 13, -18)), 0x36, 0xd423, 0, 0x1c366e3497101266bd062f36a93ab41e72ac46⟩))
noncomputable def moves8_part_0902 : MoveTable := (.node moves8_part_0900 moves8_part_0901)
noncomputable def moves8_part_0903 : MoveTable := (.leaf (⟨7, 0, (8, 0, 0), ((3, 14, -18), (-22, -3,
    -6), (-6, 18, 13)), 0xe1, 0xc615, 0,
    0x20063cd20d7ba1ef2a6dedcc1e33491d42a162⟩))
noncomputable def moves8_part_0904 : MoveTable := (.leaf (⟨11, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3, -18)), 0x2d, 0xc15a, 0, 0x2d0469d23b711bb0d9e976b50aa901263e502f⟩))
noncomputable def moves8_part_0905 : MoveTable := (.node moves8_part_0903 moves8_part_0904)
noncomputable def moves8_part_0906 : MoveTable := (.node moves8_part_0902 moves8_part_0905)
noncomputable def moves8_part_0907 : MoveTable := (.node moves8_part_0899 moves8_part_0906)
noncomputable def moves8_part_0908 : MoveTable := (.leaf (⟨6, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72,
    0x2046b, 0, 0x321e0d4c3448da48f67d40974cabde05a45e1d⟩))
noncomputable def moves8_part_0909 : MoveTable := (.leaf (⟨8, 14, (7, 0, 0), ((-13, 6,
    -18), (18, -3, -14), (-6, -22, -3)), 0x72, 0x2205d, 0,
    0x340298fc8864f9ac5753b35c246db4288df48c⟩))
noncomputable def moves8_part_0910 : MoveTable := (.node moves8_part_0908 moves8_part_0909)
noncomputable def moves8_part_0911 : MoveTable := (.leaf (⟨7, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
noncomputable def moves8_part_0912 : MoveTable := (.leaf (⟨9, 15, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (18, -14, 3)), 0x8d, 0x2074a, 0,
    0x321692266287c482afb1e54d0b1b5966eec2e8⟩))
noncomputable def moves8_part_0913 : MoveTable := (.node moves8_part_0911 moves8_part_0912)
noncomputable def moves8_part_0914 : MoveTable := (.node moves8_part_0910 moves8_part_0913)
noncomputable def moves8_part_0915 : MoveTable := (.leaf (⟨4, 14, (7, 0, 0), ((-13,
    -6, -18), (18, 3, -14), (-6, 22, -3)), 0x27, 0x14a58, 0,
    0x1a93e213f0a6cd54e15e6ba22d01b7096749b⟩))
noncomputable def moves8_part_0916 : MoveTable := (.leaf (⟨6, 11, (16, 0, 0), ((13, 18, -6), (18,
    -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
noncomputable def moves8_part_0917 : MoveTable := (.node moves8_part_0915 moves8_part_0916)
noncomputable def moves8_part_0918 : MoveTable := (.leaf (⟨2, 12, (16, 0, 0), ((13, -18, 6), (6, -3,
    -22), (18, 14, 3)), 0x27, 0x1c350, 0,
    0x56072657264b6ef28d40c36448abd2a13bf1d⟩))
noncomputable def moves8_part_0919 : MoveTable := (.leaf (⟨10, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0, 0x1b393a6141d354ac17ae98465838dd35d178d⟩))
noncomputable def moves8_part_0920 : MoveTable := (.node moves8_part_0918 moves8_part_0919)
noncomputable def moves8_part_0921 : MoveTable := (.node moves8_part_0917 moves8_part_0920)
noncomputable def moves8_part_0922 : MoveTable := (.node moves8_part_0914 moves8_part_0921)
noncomputable def moves8_part_0923 : MoveTable := (.node moves8_part_0907 moves8_part_0922)
noncomputable def moves8_part_0924 : MoveTable := (.leaf (⟨8, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)),
    0x2d, 0x202d5, 0, 0x4c9bdc5c82ddc04dadc7955d2123aaed4a083⟩))
noncomputable def moves8_part_0925 : MoveTable := (.leaf (⟨3, 20, (8, 0, 0), ((3,
    22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
noncomputable def moves8_part_0926 : MoveTable := (.node moves8_part_0924 moves8_part_0925)
noncomputable def moves8_part_0927 : MoveTable := (.leaf (⟨9, 6, (8, 0, 0), ((3, 6, 22),
    (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0, 0x1956ac94b49d12f7787a349c88d018547bf260⟩))
noncomputable def moves8_part_0928 : MoveTable := (.leaf (⟨10, 22, (8, 0, 0), ((3, 18, -14), (-22,
    6, 3), (6, 13, 18)), 0x36, 0x2a318, 0,
    0x11a4f6ee3447b2fbab8d982caa67e51050489⟩))
noncomputable def moves8_part_0929 : MoveTable := (.node moves8_part_0927 moves8_part_0928)
noncomputable def moves8_part_0930 : MoveTable := (.node moves8_part_0926 moves8_part_0929)
noncomputable def moves8_part_0931 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((3,
    -18, 14), (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0,
    0x6e4065c8d19bbcc18af49979ed04e9aa32c45⟩))
noncomputable def moves8_part_0932 : MoveTable := (.leaf (⟨5, 16, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (18, -13, 6)), 0x9c, 0x284cc, 0, 0x1b483e77a954c46d2eceb8432c4389c3804bb6⟩))
noncomputable def moves8_part_0933 : MoveTable := (.node moves8_part_0931 moves8_part_0932)
noncomputable def moves8_part_0934 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (18, 6, 13)), 0xe1, 0x28711, 0,
    0x1b4acd5063cb7ca78826f4e88826c2ce39581d⟩))
noncomputable def moves8_part_0935 : MoveTable := (.leaf (⟨4, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42, 0, 0x33ee4765460cd71d4aa457960a86bf6402ce6⟩))
noncomputable def moves8_part_0936 : MoveTable := (.node moves8_part_0934 moves8_part_0935)
noncomputable def moves8_part_0937 : MoveTable := (.node moves8_part_0933 moves8_part_0936)
noncomputable def moves8_part_0938 : MoveTable := (.node moves8_part_0930 moves8_part_0937)
noncomputable def moves8_part_0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0941 : MoveTable := (.node moves8_part_0939 moves8_part_0940)
noncomputable def moves8_part_0942 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0944 : MoveTable := (.node moves8_part_0942 moves8_part_0943)
noncomputable def moves8_part_0945 : MoveTable := (.node moves8_part_0941 moves8_part_0944)
noncomputable def moves8_part_0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0947 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0948 : MoveTable := (.node moves8_part_0946 moves8_part_0947)
noncomputable def moves8_part_0949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_0951 : MoveTable := (.node moves8_part_0949 moves8_part_0950)
noncomputable def moves8_part_0952 : MoveTable := (.node moves8_part_0948 moves8_part_0951)
noncomputable def moves8_part_0953 : MoveTable := (.node moves8_part_0945 moves8_part_0952)
noncomputable def moves8_part_0954 : MoveTable := (.node moves8_part_0938 moves8_part_0953)
noncomputable def moves8_part_0955 : MoveTable := (.node moves8_part_0923 moves8_part_0954)
noncomputable def moves8_part_0956 : MoveTable := (.leaf (⟨8, 0, (18, 0, 0), ((21, 20, 0), (20, -21,
    0), (0,
    0, 29)), 0xb4, 0x2c053, 0x2a18d0c1323829510e36792e652e6e, 0⟩))
noncomputable def moves8_part_0957 : MoveTable := (.leaf (⟨10, 1, (18, 0, 0),
    ((21, 0, 20), (0, 29, 0), (20, 0, -21)), 0x6c, 0x2c053, 0x651560a1c224477054d22a4ef6c26b,
    0⟩))
noncomputable def moves8_part_0958 : MoveTable := (.node moves8_part_0956 moves8_part_0957)
noncomputable def moves8_part_0959 : MoveTable := (.leaf (⟨3, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
noncomputable def moves8_part_0960 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((21, -20, 0), (20,
    21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x23cd75a9d318ad101eb4415ac80649, 0⟩))
noncomputable def moves8_part_0961 : MoveTable := (.node moves8_part_0959 moves8_part_0960)
noncomputable def moves8_part_0962 : MoveTable := (.node moves8_part_0958 moves8_part_0961)
noncomputable def moves8_part_0963 : MoveTable := (.leaf (⟨8, 9, (19, 0, 0), ((-3, -24, -16), (16,
    12, -21), (24, -11, 12)), 0x63, 0x1035c,
    0xda6555c44654ce8510b49c121bdb1, 0⟩))
noncomputable def moves8_part_0964 : MoveTable := (.leaf (⟨10, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12,
    21), (-24, 11, 12)), 0xc9, 0x14e5, 0x59ea9b11f1734c282143a49812cee0, 0⟩))
noncomputable def moves8_part_0965 : MoveTable := (.node moves8_part_0963 moves8_part_0964)
noncomputable def moves8_part_0966 : MoveTable := (.leaf (⟨6,
    7, (10, 0, 0), ((3, 16, 24), (16, -21, 12), (-24, -12, 11)), 0xe1, 0x1a868,
    0x50c1643251715a1592e9352a79c1e2, 0⟩))
noncomputable def moves8_part_0967 : MoveTable := (.leaf (⟨9, 5, (19, 0, 0), ((-3, -16, 24), (-24,
    -12,
    -11), (16, -21, -12)), 0x87, 0x1b1a, 0x5c0c23d6612b9f1551370118890db6, 0⟩))
noncomputable def moves8_part_0968 : MoveTable := (.node moves8_part_0966 moves8_part_0967)
noncomputable def moves8_part_0969 : MoveTable := (.node moves8_part_0965 moves8_part_0968)
noncomputable def moves8_part_0970 : MoveTable := (.node moves8_part_0962 moves8_part_0969)
noncomputable def moves8_part_0971 : MoveTable := (.leaf (⟨6, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
noncomputable def moves8_part_0972 : MoveTable := (.leaf (⟨2, 10, (10, 0, 0), ((3, -16, -24),
    (-24, 12, -11), (16, 21, -12)), 0x87, 0x13305, 0x19d6f2562e9a60a68accba0a1900d4, 0⟩))
noncomputable def moves8_part_0973 : MoveTable := (.node moves8_part_0971 moves8_part_0972)
noncomputable def moves8_part_0974 : MoveTable := (.leaf (⟨4, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x3a64078e2da4168ab1c6b04b3ba882, 0⟩))
noncomputable def moves8_part_0975 : MoveTable := (.leaf (⟨7, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
noncomputable def moves8_part_0976 : MoveTable := (.node moves8_part_0974 moves8_part_0975)
noncomputable def moves8_part_0977 : MoveTable := (.node moves8_part_0973 moves8_part_0976)
noncomputable def moves8_part_0978 : MoveTable := (.leaf (⟨4, 15, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x518378367501511a3c6449e4e1598b, 0⟩))
noncomputable def moves8_part_0979 : MoveTable := (.leaf (⟨0, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (24, 3, -16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
noncomputable def moves8_part_0980 : MoveTable := (.node moves8_part_0978 moves8_part_0979)
noncomputable def moves8_part_0981 : MoveTable := (.leaf (⟨7,
    16, (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (24, 16, 3)), 0x72, 0x2340d,
    0x8b5007a8b51b093b096774241a26e6, 0⟩))
noncomputable def moves8_part_0982 : MoveTable := (.leaf (⟨8, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16,
    3), (-12, 21, 16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
noncomputable def moves8_part_0983 : MoveTable := (.node moves8_part_0981 moves8_part_0982)
noncomputable def moves8_part_0984 : MoveTable := (.node moves8_part_0980 moves8_part_0983)
noncomputable def moves8_part_0985 : MoveTable := (.node moves8_part_0977 moves8_part_0984)
noncomputable def moves8_part_0986 : MoveTable := (.node moves8_part_0970 moves8_part_0985)
noncomputable def moves8_part_0987 : MoveTable := (.leaf (⟨9, 19, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (-12, -21, -16)),
    0xb1, 0x14a58, 0xa3c5645cb335469702076488a5b621, 0⟩))
noncomputable def moves8_part_0988 : MoveTable := (.leaf (⟨7, 15, (8, 0, 0), ((11, 12,
    24), (-12, -21, 16), (24, -16, -3)), 0x72, 0x20a99, 0x9092c3add6a0de4020b10c153356ed, 0⟩))
noncomputable def moves8_part_0989 : MoveTable := (.node moves8_part_0987 moves8_part_0988)
noncomputable def moves8_part_0990 : MoveTable := (.leaf (⟨1, 15, (21, 0, 0), ((-11, -24, 12), (12,
    -16, -21), (-24, 3, -16)), 0x1b,
    0x2046b, 0x3a5d2b096c7d0832822832ae16c2b3, 0⟩))
noncomputable def moves8_part_0991 : MoveTable := (.leaf (⟨5, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x20901342ef03691ac945724f358ecc, 0⟩))
noncomputable def moves8_part_0992 : MoveTable := (.node moves8_part_0990 moves8_part_0991)
noncomputable def moves8_part_0993 : MoveTable := (.node moves8_part_0989 moves8_part_0992)
noncomputable def moves8_part_0994 : MoveTable := (.leaf (⟨3, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24, 11)), 0xb4,
    0x29622, 0x4d056010cb3a8a383ae17c5b265513, 0⟩))
noncomputable def moves8_part_0995 : MoveTable := (.leaf (⟨3, 21, (11, 0, 0), ((-21, 16, -12),
    (16, 3, -24), (-12, -24, -11)), 0xb4, 0x14741, 0x71543591270dcc89d62c836d2a01e2, 0⟩))
noncomputable def moves8_part_0996 : MoveTable := (.node moves8_part_0994 moves8_part_0995)
noncomputable def moves8_part_0997 : MoveTable := (.leaf (⟨7, 26, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (-12, 11, -24)), 0x36, 0xc615,
    0x20c406a92882cc193e96a9dc5bb233, 0⟩))
noncomputable def moves8_part_0998 : MoveTable := (.leaf (⟨9, 22, (18, 0, 0), ((21, -12, 16), (-12,
    11,
    24), (-16, -24, 3)), 0x93, 0x202d5, 0xade8d61ac484a2e1166a5a5e808c07, 0⟩))
noncomputable def moves8_part_0999 : MoveTable := (.node moves8_part_0997 moves8_part_0998)
noncomputable def moves8_part_1000 : MoveTable := (.node moves8_part_0996 moves8_part_0999)
noncomputable def moves8_part_1001 : MoveTable := (.node moves8_part_0993 moves8_part_1000)
noncomputable def moves8_part_1002 : MoveTable := (.leaf (⟨5, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12, -11, -24)), 0x63,
    0x21a13, 0x3d4ae65e717cad45c0261900253509, 0⟩))
noncomputable def moves8_part_1003 : MoveTable := (.leaf (⟨6, 20, (18, 0, 0), ((21, 12, 16),
    (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x6b1e88ce5585dc13954310126a2ec4, 0⟩))
noncomputable def moves8_part_1004 : MoveTable := (.node moves8_part_1002 moves8_part_1003)
noncomputable def moves8_part_1005 : MoveTable := (.leaf (⟨9, 21, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x3a48b1a8ae41ae1646b313c14959b0, 0⟩))
noncomputable def moves8_part_1006 : MoveTable := (.leaf (⟨10, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0x508039060b399042d193ba6cd8beae, 0⟩))
noncomputable def moves8_part_1007 : MoveTable := (.node moves8_part_1005 moves8_part_1006)
noncomputable def moves8_part_1008 : MoveTable := (.node moves8_part_1004 moves8_part_1007)
noncomputable def moves8_part_1009 : MoveTable := (.leaf (⟨2, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x35e41b1c7ac6d2088a6821349a977, 0⟩))
noncomputable def moves8_part_1010 : MoveTable := (.leaf (⟨3, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, 21, -20)), 0xb1, 0x2521a, 0x684ac788ce9c2f401067446aa4cacb, 0⟩))
noncomputable def moves8_part_1011 : MoveTable := (.node moves8_part_1009 moves8_part_1010)
noncomputable def moves8_part_1012 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1014 : MoveTable := (.node moves8_part_1012 moves8_part_1013)
noncomputable def moves8_part_1015 : MoveTable := (.node moves8_part_1011 moves8_part_1014)
noncomputable def moves8_part_1016 : MoveTable := (.node moves8_part_1008 moves8_part_1015)
noncomputable def moves8_part_1017 : MoveTable := (.node moves8_part_1001 moves8_part_1016)
noncomputable def moves8_part_1018 : MoveTable := (.node moves8_part_0986 moves8_part_1017)
noncomputable def moves8_part_1019 : MoveTable := (.node moves8_part_0955 moves8_part_1018)
noncomputable def moves8_part_1020 : MoveTable := (.node moves8_part_0892 moves8_part_1019)
noncomputable def moves8_part_1021 : MoveTable := (.node moves8_part_0765 moves8_part_1020)
noncomputable def moves8_part_1022 : MoveTable := (.node moves8_part_0510 moves8_part_1021)
noncomputable def moves8_part_1023 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0,
    0x1942c, 0x228eb40d15a8f72b6af1248c9c861, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
noncomputable def moves8_part_1024 : MoveTable := (.leaf (⟨3, 1, (2, 0, 0), ((-1, 2, -2), (2, -1,
    -2), (-2, -2, -1)), 0, 0x1035c,
    0x21a951bcaa9304e041090da379b4eb, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
noncomputable def moves8_part_1025 : MoveTable := (.node moves8_part_1023 moves8_part_1024)
noncomputable def moves8_part_1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x6dd76386714c100730527d54629074, 0x334e15879f5d1b374f1ec38554174a08234970⟩))
noncomputable def moves8_part_1027 : MoveTable := (.leaf (⟨9, 1,
    (1, 0, 0), ((1, 2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0xb06f16cd6780128649c2312b478d45,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
noncomputable def moves8_part_1028 : MoveTable := (.node moves8_part_1026 moves8_part_1027)
noncomputable def moves8_part_1029 : MoveTable := (.node moves8_part_1025 moves8_part_1028)
noncomputable def moves8_part_1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1032 : MoveTable := (.node moves8_part_1030 moves8_part_1031)
noncomputable def moves8_part_1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1035 : MoveTable := (.node moves8_part_1033 moves8_part_1034)
noncomputable def moves8_part_1036 : MoveTable := (.node moves8_part_1032 moves8_part_1035)
noncomputable def moves8_part_1037 : MoveTable := (.node moves8_part_1029 moves8_part_1036)
noncomputable def moves8_part_1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1040 : MoveTable := (.node moves8_part_1038 moves8_part_1039)
noncomputable def moves8_part_1041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1043 : MoveTable := (.node moves8_part_1041 moves8_part_1042)
noncomputable def moves8_part_1044 : MoveTable := (.node moves8_part_1040 moves8_part_1043)
noncomputable def moves8_part_1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1047 : MoveTable := (.node moves8_part_1045 moves8_part_1046)
noncomputable def moves8_part_1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_1050 : MoveTable := (.node moves8_part_1048 moves8_part_1049)
noncomputable def moves8_part_1051 : MoveTable := (.node moves8_part_1047 moves8_part_1050)
noncomputable def moves8_part_1052 : MoveTable := (.node moves8_part_1044 moves8_part_1051)
noncomputable def moves8_part_1053 : MoveTable := (.node moves8_part_1037 moves8_part_1052)
noncomputable def moves8_part_1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1056 : MoveTable := (.node moves8_part_1054 moves8_part_1055)
noncomputable def moves8_part_1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1059 : MoveTable := (.node moves8_part_1057 moves8_part_1058)
noncomputable def moves8_part_1060 : MoveTable := (.node moves8_part_1056 moves8_part_1059)
noncomputable def moves8_part_1061 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1063 : MoveTable := (.node moves8_part_1061 moves8_part_1062)
noncomputable def moves8_part_1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1066 : MoveTable := (.node moves8_part_1064 moves8_part_1065)
noncomputable def moves8_part_1067 : MoveTable := (.node moves8_part_1063 moves8_part_1066)
noncomputable def moves8_part_1068 : MoveTable := (.node moves8_part_1060 moves8_part_1067)
noncomputable def moves8_part_1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1071 : MoveTable := (.node moves8_part_1069 moves8_part_1070)
noncomputable def moves8_part_1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1074 : MoveTable := (.node moves8_part_1072 moves8_part_1073)
noncomputable def moves8_part_1075 : MoveTable := (.node moves8_part_1071 moves8_part_1074)
noncomputable def moves8_part_1076 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1078 : MoveTable := (.node moves8_part_1076 moves8_part_1077)
noncomputable def moves8_part_1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1081 : MoveTable := (.node moves8_part_1079 moves8_part_1080)
noncomputable def moves8_part_1082 : MoveTable := (.node moves8_part_1078 moves8_part_1081)
noncomputable def moves8_part_1083 : MoveTable := (.node moves8_part_1075 moves8_part_1082)
noncomputable def moves8_part_1084 : MoveTable := (.node moves8_part_1068 moves8_part_1083)
noncomputable def moves8_part_1085 : MoveTable := (.node moves8_part_1053 moves8_part_1084)
noncomputable def moves8_part_1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
noncomputable def moves8_part_1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0x4b6ee216d20c66a041e243166a5467,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
noncomputable def moves8_part_1088 : MoveTable := (.node moves8_part_1086 moves8_part_1087)
noncomputable def moves8_part_1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0,
    5, 0), (4, 0, 3)), 0xc6, 0, 0x958a475da954e2113e0038eb432d88,
    0xc84de98d58f92380c1c9502b77caf57378451⟩))
noncomputable def moves8_part_1090 : MoveTable := (.leaf (⟨8, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0),
    (0, 0, 5)), 0x4b, 0, 0x4dd4070cb1236861424b99d15659e1,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
noncomputable def moves8_part_1091 : MoveTable := (.node moves8_part_1089 moves8_part_1090)
noncomputable def moves8_part_1092 : MoveTable := (.node moves8_part_1088 moves8_part_1091)
noncomputable def moves8_part_1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x9a570ba154639afac6d231c8510c01,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
noncomputable def moves8_part_1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0xb5e9594e11010675a5486082e698af,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
noncomputable def moves8_part_1095 : MoveTable := (.node moves8_part_1093 moves8_part_1094)
noncomputable def moves8_part_1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_1098 : MoveTable := (.node moves8_part_1096 moves8_part_1097)
noncomputable def moves8_part_1099 : MoveTable := (.node moves8_part_1095 moves8_part_1098)
noncomputable def moves8_part_1100 : MoveTable := (.node moves8_part_1092 moves8_part_1099)
noncomputable def moves8_part_1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1103 : MoveTable := (.node moves8_part_1101 moves8_part_1102)
noncomputable def moves8_part_1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1106 : MoveTable := (.node moves8_part_1104 moves8_part_1105)
noncomputable def moves8_part_1107 : MoveTable := (.node moves8_part_1103 moves8_part_1106)
noncomputable def moves8_part_1108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1110 : MoveTable := (.node moves8_part_1108 moves8_part_1109)
noncomputable def moves8_part_1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1113 : MoveTable := (.node moves8_part_1111 moves8_part_1112)
noncomputable def moves8_part_1114 : MoveTable := (.node moves8_part_1110 moves8_part_1113)
noncomputable def moves8_part_1115 : MoveTable := (.node moves8_part_1107 moves8_part_1114)
noncomputable def moves8_part_1116 : MoveTable := (.node moves8_part_1100 moves8_part_1115)
noncomputable def moves8_part_1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_1119 : MoveTable := (.node moves8_part_1117 moves8_part_1118)
noncomputable def moves8_part_1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1122 : MoveTable := (.node moves8_part_1120 moves8_part_1121)
noncomputable def moves8_part_1123 : MoveTable := (.node moves8_part_1119 moves8_part_1122)
noncomputable def moves8_part_1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1125 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1126 : MoveTable := (.node moves8_part_1124 moves8_part_1125)
noncomputable def moves8_part_1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1129 : MoveTable := (.node moves8_part_1127 moves8_part_1128)
noncomputable def moves8_part_1130 : MoveTable := (.node moves8_part_1126 moves8_part_1129)
noncomputable def moves8_part_1131 : MoveTable := (.node moves8_part_1123 moves8_part_1130)
noncomputable def moves8_part_1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1134 : MoveTable := (.node moves8_part_1132 moves8_part_1133)
noncomputable def moves8_part_1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1137 : MoveTable := (.node moves8_part_1135 moves8_part_1136)
noncomputable def moves8_part_1138 : MoveTable := (.node moves8_part_1134 moves8_part_1137)
noncomputable def moves8_part_1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1140 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1141 : MoveTable := (.node moves8_part_1139 moves8_part_1140)
noncomputable def moves8_part_1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1144 : MoveTable := (.node moves8_part_1142 moves8_part_1143)
noncomputable def moves8_part_1145 : MoveTable := (.node moves8_part_1141 moves8_part_1144)
noncomputable def moves8_part_1146 : MoveTable := (.node moves8_part_1138 moves8_part_1145)
noncomputable def moves8_part_1147 : MoveTable := (.node moves8_part_1131 moves8_part_1146)
noncomputable def moves8_part_1148 : MoveTable := (.node moves8_part_1116 moves8_part_1147)
noncomputable def moves8_part_1149 : MoveTable := (.node moves8_part_1085 moves8_part_1148)
noncomputable def moves8_part_1150 : MoveTable := (.leaf (⟨9, 19, (8,
    0, 0), ((3, -22, -6), (18, 6, -13), (-14, 3, -18)), 0x2d, 0x152e0, 0,
    0x2f1865869bf695689cc1db61c8a04502b70abd⟩))
noncomputable def moves8_part_1151 : MoveTable := (.leaf (⟨5, 3, (15, 0, 0), ((-3, 14, -18), (6, 18,
    13), (-22, 3, 6)), 0xd2, 0x4ad1, 0, 0x182b77207166fe577136b01bb4ea849741a089⟩))
noncomputable def moves8_part_1152 : MoveTable := (.node moves8_part_1150 moves8_part_1151)
noncomputable def moves8_part_1153 : MoveTable := (.leaf (⟨5, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
noncomputable def moves8_part_1154 : MoveTable := (.leaf (⟨0, 19, (15, 0, 0), ((-3, 6, -22), (-18,
    13, 6), (14, 18, 3)), 0xc6, 0x1560c, 0, 0x2f19b3704e5e6c11aab68fc414235ca80175d5⟩))
noncomputable def moves8_part_1155 : MoveTable := (.node moves8_part_1153 moves8_part_1154)
noncomputable def moves8_part_1156 : MoveTable := (.node moves8_part_1152 moves8_part_1155)
noncomputable def moves8_part_1157 : MoveTable := (.leaf (⟨3, 23, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (-18, -13, -6)), 0x36, 0x1d811,
    0, 0x3722cf4a661f0e2ed5344f415dc808124cb7a3⟩))
noncomputable def moves8_part_1158 : MoveTable := (.leaf (⟨7, 21, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (-22, 6, -3)), 0x6c, 0x56a1, 0, 0x1a17e257770803eb3d1537089956ab26b4a065⟩))
noncomputable def moves8_part_1159 : MoveTable := (.node moves8_part_1157 moves8_part_1158)
noncomputable def moves8_part_1160 : MoveTable := (.leaf (⟨7, 3, (8, 0, 0), ((3, 14, -18), (-6, 18,
    13), (22, 3, 6)), 0x87, 0x429d, 0,
    0x1827ccae067b60e3468eebca2e5051db749103⟩))
noncomputable def moves8_part_1161 : MoveTable := (.leaf (⟨7, 23, (15, 0, 0), ((-3, -22, -6), (14,
    3, -18), (18, -6, 13)), 0xe1, 0x1d508, 0, 0x372562702bf4cac574e1ec6402e4125c1ee46d⟩))
noncomputable def moves8_part_1162 : MoveTable := (.node moves8_part_1160 moves8_part_1161)
noncomputable def moves8_part_1163 : MoveTable := (.node moves8_part_1159 moves8_part_1162)
noncomputable def moves8_part_1164 : MoveTable := (.node moves8_part_1156 moves8_part_1163)
noncomputable def moves8_part_1165 : MoveTable := (.leaf (⟨10, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
noncomputable def moves8_part_1166 : MoveTable := (.leaf (⟨9, 14, (16, 0, 0),
    ((13, -6, 18), (-18, 3, 14), (6, 22, 3)), 0x72, 0x2205d, 0,
    0x340298fc8864f9ac5753b35c246db4288df48c⟩))
noncomputable def moves8_part_1167 : MoveTable := (.node moves8_part_1165 moves8_part_1166)
noncomputable def moves8_part_1168 : MoveTable := (.leaf (⟨8, 10, (16, 0, 0), ((13, 6, -18),
    (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0, 0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
noncomputable def moves8_part_1169 : MoveTable := (.leaf (⟨4, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318, 0,
    0x2837a58b8a03d20aedd9619c035631dd3e4aaa⟩))
noncomputable def moves8_part_1170 : MoveTable := (.node moves8_part_1168 moves8_part_1169)
noncomputable def moves8_part_1171 : MoveTable := (.node moves8_part_1167 moves8_part_1170)
noncomputable def moves8_part_1172 : MoveTable := (.leaf (⟨10, 12, (16, 0, 0), ((13,
    6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0,
    0x5674e405f125d64cd1ee08b92ac0c68a7f4f8⟩))
noncomputable def moves8_part_1173 : MoveTable := (.leaf (⟨4, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
noncomputable def moves8_part_1174 : MoveTable := (.node moves8_part_1172 moves8_part_1173)
noncomputable def moves8_part_1175 : MoveTable := (.leaf (⟨3, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0,
    0x56072657264b6ef28d40c36448abd2a13bf1d⟩))
noncomputable def moves8_part_1176 : MoveTable := (.leaf (⟨6, 12, (16, 0, 0), ((13, -6, -18), (6,
    22,
    -3), (18, -3, 14)), 0xb1, 0x1c445, 0, 0x562a78b04a6e4436369b3a5522165497c1faf⟩))
noncomputable def moves8_part_1177 : MoveTable := (.node moves8_part_1175 moves8_part_1176)
noncomputable def moves8_part_1178 : MoveTable := (.node moves8_part_1174 moves8_part_1177)
noncomputable def moves8_part_1179 : MoveTable := (.node moves8_part_1171 moves8_part_1178)
noncomputable def moves8_part_1180 : MoveTable := (.node moves8_part_1164 moves8_part_1179)
noncomputable def moves8_part_1181 : MoveTable := (.leaf (⟨9, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b,
    0x2205d, 0, 0x6f84da9d0abda00b6c4b9945d8e59b71510e1⟩))
noncomputable def moves8_part_1182 : MoveTable := (.leaf (⟨8, 5, (8, 0, 0), ((3, 22, -6),
    (18, -6, -13), (14, 3, 18)), 0x87, 0x210ea, 0, 0x216d224e69e3865f262f57b1293520073e068f⟩))
noncomputable def moves8_part_1183 : MoveTable := (.node moves8_part_1181 moves8_part_1182)
noncomputable def moves8_part_1184 : MoveTable := (.leaf (⟨2, 1, (8, 0, 0), ((3, 6, 22), (-14, 18,
    -3), (18, 13, -6)), 0x9c, 0x23a42, 0,
    0x27a9117bcb62e5769781ea6b052f008a8c7183⟩))
noncomputable def moves8_part_1185 : MoveTable := (.leaf (⟨3, 3, (8, 0, 0), ((3, 18, -14), (-6, -13,
    -18), (22, -6, -3)), 0xc6, 0x2074a, 0, 0x4ccbad3ebc05d9b98a863a3c2eb6d15240d24⟩))
noncomputable def moves8_part_1186 : MoveTable := (.node moves8_part_1184 moves8_part_1185)
noncomputable def moves8_part_1187 : MoveTable := (.node moves8_part_1183 moves8_part_1186)
noncomputable def moves8_part_1188 : MoveTable := (.leaf (⟨1, 17, (15, 0, 0), ((-3, 18, -14), (-22,
    -6, -3), (6, -13, -18)), 0x63,
    0x29622, 0, 0x6e4065c8d19bbcc18af49979ed04e9aa32c45⟩))
noncomputable def moves8_part_1189 : MoveTable := (.leaf (⟨0, 23, (15, 0, 0), ((-3, 6,
    22), (14, 18, -3), (18, -13, 6)), 0x63, 0x2b214, 0,
    0x25b7c198d28b33d0d1b578b49020720571b7b9⟩))
noncomputable def moves8_part_1190 : MoveTable := (.node moves8_part_1188 moves8_part_1189)
noncomputable def moves8_part_1191 : MoveTable := (.leaf (⟨7, 16, (15, 0, 0), ((-3, 22, -6),
    (-14, 3, 18), (-18, -6, -13)), 0xe1, 0x28711, 0, 0x1b4acd5063cb7ca78826f4e88826c2ce39581d⟩))
noncomputable def moves8_part_1192 : MoveTable := (.leaf (⟨6, 3, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (-22, 3, -6)), 0x78, 0x20a99, 0,
    0x4ced8192b9f3af23bd18386dd479428b19109⟩))
noncomputable def moves8_part_1193 : MoveTable := (.node moves8_part_1191 moves8_part_1192)
noncomputable def moves8_part_1194 : MoveTable := (.node moves8_part_1190 moves8_part_1193)
noncomputable def moves8_part_1195 : MoveTable := (.node moves8_part_1187 moves8_part_1194)
noncomputable def moves8_part_1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1198 : MoveTable := (.node moves8_part_1196 moves8_part_1197)
noncomputable def moves8_part_1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_1201 : MoveTable := (.node moves8_part_1199 moves8_part_1200)
noncomputable def moves8_part_1202 : MoveTable := (.node moves8_part_1198 moves8_part_1201)
noncomputable def moves8_part_1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1205 : MoveTable := (.node moves8_part_1203 moves8_part_1204)
noncomputable def moves8_part_1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1208 : MoveTable := (.node moves8_part_1206 moves8_part_1207)
noncomputable def moves8_part_1209 : MoveTable := (.node moves8_part_1205 moves8_part_1208)
noncomputable def moves8_part_1210 : MoveTable := (.node moves8_part_1202 moves8_part_1209)
noncomputable def moves8_part_1211 : MoveTable := (.node moves8_part_1195 moves8_part_1210)
noncomputable def moves8_part_1212 : MoveTable := (.node moves8_part_1180 moves8_part_1211)
noncomputable def moves8_part_1213 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0xa352880583b44a49c807554d77b84b, 0⟩))
noncomputable def moves8_part_1214 : MoveTable := (.leaf (⟨6, 3, (11, 0, 0), ((-21, 0, -20), (20, 0,
    -21), (0, 29, 0)), 0x63, 0x254c1, 0x405a3a3130892c591e60bbaab508cf, 0⟩))
noncomputable def moves8_part_1215 : MoveTable := (.node moves8_part_1213 moves8_part_1214)
noncomputable def moves8_part_1216 : MoveTable := (.leaf (⟨9,
    1, (18, 0, 0), ((21, 0, -20), (0, 29, 0), (20, 0, 21)), 0x93, 0x2508b,
    0x9adb03bca9348151dc917082855994, 0⟩))
noncomputable def moves8_part_1217 : MoveTable := (.leaf (⟨1, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29),
    (20, 21, 0)), 0x87, 0x2c419, 0xb2282639418dc83ac8067c12b2cced, 0⟩))
noncomputable def moves8_part_1218 : MoveTable := (.node moves8_part_1216 moves8_part_1217)
noncomputable def moves8_part_1219 : MoveTable := (.node moves8_part_1215 moves8_part_1218)
noncomputable def moves8_part_1220 : MoveTable := (.leaf (⟨9, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0xda6555c44654ce8510b49c121bdb1, 0⟩))
noncomputable def moves8_part_1221 : MoveTable := (.leaf (⟨6, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
noncomputable def moves8_part_1222 : MoveTable := (.node moves8_part_1220 moves8_part_1221)
noncomputable def moves8_part_1223 : MoveTable := (.leaf (⟨4,
    6, (19, 0, 0), ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0,
    0x656c07288744d776c82f8087129934, 0⟩))
noncomputable def moves8_part_1224 : MoveTable := (.leaf (⟨4, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (-24, -12, -11)), 0xb4, 0x13948, 0x78a70a9cd4ba564685c59450c05943, 0⟩))
noncomputable def moves8_part_1225 : MoveTable := (.node moves8_part_1223 moves8_part_1224)
noncomputable def moves8_part_1226 : MoveTable := (.node moves8_part_1222 moves8_part_1225)
noncomputable def moves8_part_1227 : MoveTable := (.node moves8_part_1219 moves8_part_1226)
noncomputable def moves8_part_1228 : MoveTable := (.leaf (⟨10, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
noncomputable def moves8_part_1229 : MoveTable := (.leaf (⟨3, 10, (19, 0, 0), ((-3, 16, 24),
    (24, -12, 11), (-16, -21, 12)), 0x87, 0x13305, 0x19d6f2562e9a60a68accba0a1900d4, 0⟩))
noncomputable def moves8_part_1230 : MoveTable := (.node moves8_part_1228 moves8_part_1229)
noncomputable def moves8_part_1231 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
noncomputable def moves8_part_1232 : MoveTable := (.leaf (⟨8, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11,
    12), (-16, 12, -21)), 0xc6, 0x19aa0, 0xb5c4e804935500b63cc51a5113d64d, 0⟩))
noncomputable def moves8_part_1233 : MoveTable := (.node moves8_part_1231 moves8_part_1232)
noncomputable def moves8_part_1234 : MoveTable := (.node moves8_part_1230 moves8_part_1233)
noncomputable def moves8_part_1235 : MoveTable := (.leaf (⟨8, 15, (21, 0, 0), ((-11, 24, 12), (12,
    16, -21), (-24, -3, -16)), 0xb1, 0x466a,
    0x518378367501511a3c6449e4e1598b, 0⟩))
noncomputable def moves8_part_1236 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((11, -24, 12), (12,
    16,
    21), (-24, -3, 16)), 0x1b, 0x23151, 0x7a0b1ab54020e6c5d8e2a4aee34121, 0⟩))
noncomputable def moves8_part_1237 : MoveTable := (.node moves8_part_1235 moves8_part_1236)
noncomputable def moves8_part_1238 : MoveTable := (.leaf (⟨11, 18, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (-12, 21, -16)), 0x4e, 0x2909c,
    0x229925b6e7b22261c1f5488140b8b3, 0⟩))
noncomputable def moves8_part_1239 : MoveTable := (.leaf (⟨3, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16,
    3), (-12, 21, 16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
noncomputable def moves8_part_1240 : MoveTable := (.node moves8_part_1238 moves8_part_1239)
noncomputable def moves8_part_1241 : MoveTable := (.node moves8_part_1237 moves8_part_1240)
noncomputable def moves8_part_1242 : MoveTable := (.node moves8_part_1234 moves8_part_1241)
noncomputable def moves8_part_1243 : MoveTable := (.node moves8_part_1227 moves8_part_1242)
noncomputable def moves8_part_1244 : MoveTable := (.leaf (⟨2, 12, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (12, 21, 16)), 0x4e,
    0xca83, 0x9b0b15c0540c88a69ee07d46943ac6, 0⟩))
noncomputable def moves8_part_1245 : MoveTable := (.leaf (⟨10, 15, (21, 0, 0), ((-11, -12, -24),
    (12, 21, -16), (-24, 16, 3)), 0x72, 0x20a99, 0x9092c3add6a0de4020b10c153356ed, 0⟩))
noncomputable def moves8_part_1246 : MoveTable := (.node moves8_part_1244 moves8_part_1245)
noncomputable def moves8_part_1247 : MoveTable := (.leaf (⟨11, 16, (21, 0, 0), ((-11, -24, 12),
    (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8,
    0x29b58950f64c6411ecb0a60675e54, 0⟩))
noncomputable def moves8_part_1248 : MoveTable := (.leaf (⟨9, 15, (8, 0, 0), ((11, 24, 12), (-12,
    16,
    -21), (24, -3, -16)), 0x4e, 0x454b, 0xacdb0b84ca8a0a020df45b2c2748e9, 0⟩))
noncomputable def moves8_part_1249 : MoveTable := (.node moves8_part_1247 moves8_part_1248)
noncomputable def moves8_part_1250 : MoveTable := (.node moves8_part_1246 moves8_part_1249)
noncomputable def moves8_part_1251 : MoveTable := (.leaf (⟨0, 24, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (16, 3, 24)), 0xd2, 0x2b460,
    0x45cd521ca91ac20a3e626c99674550, 0⟩))
noncomputable def moves8_part_1252 : MoveTable := (.leaf (⟨4, 25, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x61907501642d049bdaad9be5180dc1, 0⟩))
noncomputable def moves8_part_1253 : MoveTable := (.node moves8_part_1251 moves8_part_1252)
noncomputable def moves8_part_1254 : MoveTable := (.leaf (⟨7, 25, (18, 0, 0), ((21, -12, -16), (12,
    -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
noncomputable def moves8_part_1255 : MoveTable := (.leaf (⟨8, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (-12, 11, 24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
noncomputable def moves8_part_1256 : MoveTable := (.node moves8_part_1254 moves8_part_1255)
noncomputable def moves8_part_1257 : MoveTable := (.node moves8_part_1253 moves8_part_1256)
noncomputable def moves8_part_1258 : MoveTable := (.node moves8_part_1250 moves8_part_1257)
noncomputable def moves8_part_1259 : MoveTable := (.leaf (⟨7, 23, (11, 0, 0), ((-21, -12, 16), (12,
    11, 24), (-16, 24, -3)), 0x93,
    0x2885a, 0x9020a5882341c86616748dab7725ed, 0⟩))
noncomputable def moves8_part_1260 : MoveTable := (.leaf (⟨4, 21, (11, 0, 0), ((-21, -12, -16),
    (16, -24, -3), (-12, -11, 24)), 0x63, 0x14a58, 0x5a92e39483305178cd95a59f013412, 0⟩))
noncomputable def moves8_part_1261 : MoveTable := (.node moves8_part_1259 moves8_part_1260)
noncomputable def moves8_part_1262 : MoveTable := (.leaf (⟨6, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d, 0x1d062,
    0x936cc8ba0a7d05358c01ba2a639125, 0⟩))
noncomputable def moves8_part_1263 : MoveTable := (.leaf (⟨2, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (16, -3, -24)), 0x78, 0x28711, 0x508039060b399042d193ba6cd8beae, 0⟩))
noncomputable def moves8_part_1264 : MoveTable := (.node moves8_part_1262 moves8_part_1263)
noncomputable def moves8_part_1265 : MoveTable := (.node moves8_part_1261 moves8_part_1264)
noncomputable def moves8_part_1266 : MoveTable := (.leaf (⟨5, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0xb2d32aa91119c04bd270339e22b1a1, 0⟩))
noncomputable def moves8_part_1267 : MoveTable := (.leaf (⟨4, 29, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20),
    (0, -20, -21)), 0x27, 0x2508b, 0x794cd7044cbce90180e44d6c85c64a, 0⟩))
noncomputable def moves8_part_1268 : MoveTable := (.node moves8_part_1266 moves8_part_1267)
noncomputable def moves8_part_1269 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1271 : MoveTable := (.node moves8_part_1269 moves8_part_1270)
noncomputable def moves8_part_1272 : MoveTable := (.node moves8_part_1268 moves8_part_1271)
noncomputable def moves8_part_1273 : MoveTable := (.node moves8_part_1265 moves8_part_1272)
noncomputable def moves8_part_1274 : MoveTable := (.node moves8_part_1258 moves8_part_1273)
noncomputable def moves8_part_1275 : MoveTable := (.node moves8_part_1243 moves8_part_1274)
noncomputable def moves8_part_1276 : MoveTable := (.node moves8_part_1212 moves8_part_1275)
noncomputable def moves8_part_1277 : MoveTable := (.node moves8_part_1149 moves8_part_1276)
noncomputable def moves8_part_1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x22aefad0b24ac730b22d320ee85802, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
noncomputable def moves8_part_1279 : MoveTable := (.leaf (⟨6, 1,
    (2, 0, 0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c,
    0x21a951bcaa9304e041090da379b4eb, 0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
noncomputable def moves8_part_1280 : MoveTable := (.node moves8_part_1278 moves8_part_1279)
noncomputable def moves8_part_1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2), (2, -2,
    -1), (-2, -1, -2)), 0, 0x2a63,
    0x6dd76386714c100730527d54629074, 0x334e15879f5d1b374f1ec38554174a08234970⟩))
noncomputable def moves8_part_1282 : MoveTable := (.leaf (⟨1, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_1283 : MoveTable := (.node moves8_part_1281 moves8_part_1282)
noncomputable def moves8_part_1284 : MoveTable := (.node moves8_part_1280 moves8_part_1283)
noncomputable def moves8_part_1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1286 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1287 : MoveTable := (.node moves8_part_1285 moves8_part_1286)
noncomputable def moves8_part_1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1290 : MoveTable := (.node moves8_part_1288 moves8_part_1289)
noncomputable def moves8_part_1291 : MoveTable := (.node moves8_part_1287 moves8_part_1290)
noncomputable def moves8_part_1292 : MoveTable := (.node moves8_part_1284 moves8_part_1291)
noncomputable def moves8_part_1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1295 : MoveTable := (.node moves8_part_1293 moves8_part_1294)
noncomputable def moves8_part_1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1298 : MoveTable := (.node moves8_part_1296 moves8_part_1297)
noncomputable def moves8_part_1299 : MoveTable := (.node moves8_part_1295 moves8_part_1298)
noncomputable def moves8_part_1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1301 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1302 : MoveTable := (.node moves8_part_1300 moves8_part_1301)
noncomputable def moves8_part_1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1305 : MoveTable := (.node moves8_part_1303 moves8_part_1304)
noncomputable def moves8_part_1306 : MoveTable := (.node moves8_part_1302 moves8_part_1305)
noncomputable def moves8_part_1307 : MoveTable := (.node moves8_part_1299 moves8_part_1306)
noncomputable def moves8_part_1308 : MoveTable := (.node moves8_part_1292 moves8_part_1307)
noncomputable def moves8_part_1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1311 : MoveTable := (.node moves8_part_1309 moves8_part_1310)
noncomputable def moves8_part_1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1314 : MoveTable := (.node moves8_part_1312 moves8_part_1313)
noncomputable def moves8_part_1315 : MoveTable := (.node moves8_part_1311 moves8_part_1314)
noncomputable def moves8_part_1316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1317 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1318 : MoveTable := (.node moves8_part_1316 moves8_part_1317)
noncomputable def moves8_part_1319 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1321 : MoveTable := (.node moves8_part_1319 moves8_part_1320)
noncomputable def moves8_part_1322 : MoveTable := (.node moves8_part_1318 moves8_part_1321)
noncomputable def moves8_part_1323 : MoveTable := (.node moves8_part_1315 moves8_part_1322)
noncomputable def moves8_part_1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1326 : MoveTable := (.node moves8_part_1324 moves8_part_1325)
noncomputable def moves8_part_1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_1328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1329 : MoveTable := (.node moves8_part_1327 moves8_part_1328)
noncomputable def moves8_part_1330 : MoveTable := (.node moves8_part_1326 moves8_part_1329)
noncomputable def moves8_part_1331 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1332 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1333 : MoveTable := (.node moves8_part_1331 moves8_part_1332)
noncomputable def moves8_part_1334 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1336 : MoveTable := (.node moves8_part_1334 moves8_part_1335)
noncomputable def moves8_part_1337 : MoveTable := (.node moves8_part_1333 moves8_part_1336)
noncomputable def moves8_part_1338 : MoveTable := (.node moves8_part_1330 moves8_part_1337)
noncomputable def moves8_part_1339 : MoveTable := (.node moves8_part_1323 moves8_part_1338)
noncomputable def moves8_part_1340 : MoveTable := (.node moves8_part_1308 moves8_part_1339)
noncomputable def moves8_part_1341 : MoveTable := (.leaf (⟨7, 0, (2, 0,
    0), ((3, 4, 0), (4, -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
noncomputable def moves8_part_1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x4326f386b614a0b251a653925bc403,
    0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
noncomputable def moves8_part_1343 : MoveTable := (.node moves8_part_1341 moves8_part_1342)
noncomputable def moves8_part_1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4),
    (-4, 0, -3), (0, 5, 0)), 0x63, 0, 0xb54277cd885c24233684182372a5ca,
    0x14b2d31bce895448301453333afcb74ef60c0d⟩))
noncomputable def moves8_part_1345 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 4, 0), (-4, -3,
    0), (0, 0, 5)), 0x4b, 0, 0x4dd4070cb1236861424b99d15659e1,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
noncomputable def moves8_part_1346 : MoveTable := (.node moves8_part_1344 moves8_part_1345)
noncomputable def moves8_part_1347 : MoveTable := (.node moves8_part_1343 moves8_part_1346)
noncomputable def moves8_part_1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x9a570ba154639afac6d231c8510c01,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
noncomputable def moves8_part_1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x1942701844946d57b9ac4428954eeb,
    0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
noncomputable def moves8_part_1350 : MoveTable := (.node moves8_part_1348 moves8_part_1349)
noncomputable def moves8_part_1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_1353 : MoveTable := (.node moves8_part_1351 moves8_part_1352)
noncomputable def moves8_part_1354 : MoveTable := (.node moves8_part_1350 moves8_part_1353)
noncomputable def moves8_part_1355 : MoveTable := (.node moves8_part_1347 moves8_part_1354)
noncomputable def moves8_part_1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1358 : MoveTable := (.node moves8_part_1356 moves8_part_1357)
noncomputable def moves8_part_1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1360 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1361 : MoveTable := (.node moves8_part_1359 moves8_part_1360)
noncomputable def moves8_part_1362 : MoveTable := (.node moves8_part_1358 moves8_part_1361)
noncomputable def moves8_part_1363 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1365 : MoveTable := (.node moves8_part_1363 moves8_part_1364)
noncomputable def moves8_part_1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1368 : MoveTable := (.node moves8_part_1366 moves8_part_1367)
noncomputable def moves8_part_1369 : MoveTable := (.node moves8_part_1365 moves8_part_1368)
noncomputable def moves8_part_1370 : MoveTable := (.node moves8_part_1362 moves8_part_1369)
noncomputable def moves8_part_1371 : MoveTable := (.node moves8_part_1355 moves8_part_1370)
noncomputable def moves8_part_1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_1374 : MoveTable := (.node moves8_part_1372 moves8_part_1373)
noncomputable def moves8_part_1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1377 : MoveTable := (.node moves8_part_1375 moves8_part_1376)
noncomputable def moves8_part_1378 : MoveTable := (.node moves8_part_1374 moves8_part_1377)
noncomputable def moves8_part_1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1380 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1381 : MoveTable := (.node moves8_part_1379 moves8_part_1380)
noncomputable def moves8_part_1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1384 : MoveTable := (.node moves8_part_1382 moves8_part_1383)
noncomputable def moves8_part_1385 : MoveTable := (.node moves8_part_1381 moves8_part_1384)
noncomputable def moves8_part_1386 : MoveTable := (.node moves8_part_1378 moves8_part_1385)
noncomputable def moves8_part_1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1389 : MoveTable := (.node moves8_part_1387 moves8_part_1388)
noncomputable def moves8_part_1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1392 : MoveTable := (.node moves8_part_1390 moves8_part_1391)
noncomputable def moves8_part_1393 : MoveTable := (.node moves8_part_1389 moves8_part_1392)
noncomputable def moves8_part_1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1395 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1396 : MoveTable := (.node moves8_part_1394 moves8_part_1395)
noncomputable def moves8_part_1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1399 : MoveTable := (.node moves8_part_1397 moves8_part_1398)
noncomputable def moves8_part_1400 : MoveTable := (.node moves8_part_1396 moves8_part_1399)
noncomputable def moves8_part_1401 : MoveTable := (.node moves8_part_1393 moves8_part_1400)
noncomputable def moves8_part_1402 : MoveTable := (.node moves8_part_1386 moves8_part_1401)
noncomputable def moves8_part_1403 : MoveTable := (.node moves8_part_1371 moves8_part_1402)
noncomputable def moves8_part_1404 : MoveTable := (.node moves8_part_1340 moves8_part_1403)
noncomputable def moves8_part_1405 : MoveTable := (.leaf (⟨4, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
noncomputable def moves8_part_1406 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, -14, 18), (-22, 3,
    6), (6, 18, 13)), 0x1e, 0x15843, 0, 0x220df28299dcdedecc5e343abca8940d90a924⟩))
noncomputable def moves8_part_1407 : MoveTable := (.node moves8_part_1405 moves8_part_1406)
noncomputable def moves8_part_1408 : MoveTable := (.leaf (⟨1, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
noncomputable def moves8_part_1409 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0), ((-3, 6, -22), (14, 18,
    3), (-18, 13, 6)), 0xc9, 0x1c445, 0, 0x3538bb2d5ee44a9a07a5d5d2a0024bec11f198⟩))
noncomputable def moves8_part_1410 : MoveTable := (.node moves8_part_1408 moves8_part_1409)
noncomputable def moves8_part_1411 : MoveTable := (.node moves8_part_1407 moves8_part_1410)
noncomputable def moves8_part_1412 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)), 0x9c, 0x4ad1,
    0, 0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
noncomputable def moves8_part_1413 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 18, 14), (-6,
    -13, 18), (-22, 6, -3)), 0x6c, 0x56a1, 0, 0x1a17e257770803eb3d1537089956ab26b4a065⟩))
noncomputable def moves8_part_1414 : MoveTable := (.node moves8_part_1412 moves8_part_1413)
noncomputable def moves8_part_1415 : MoveTable := (.leaf (⟨6, 21, (15, 0, 0), ((-3, -14, 18), (6,
    -18, -13), (22, 3, 6)), 0xd2, 0x545c, 0,
    0x1a17488f063971676786a9daaa715999641523⟩))
noncomputable def moves8_part_1416 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 22, 6), (-14, -3,
    18), (18, -6, 13)), 0xb4, 0x1c350, 0, 0x3535e65123b6da4155e9ae7482c50a1e2e606c⟩))
noncomputable def moves8_part_1417 : MoveTable := (.node moves8_part_1415 moves8_part_1416)
noncomputable def moves8_part_1418 : MoveTable := (.node moves8_part_1414 moves8_part_1417)
noncomputable def moves8_part_1419 : MoveTable := (.node moves8_part_1411 moves8_part_1418)
noncomputable def moves8_part_1420 : MoveTable := (.leaf (⟨11, 13, (16, 0, 0), ((13, -18, -6), (18,
    14, -3), (-6, 3, -22)), 0x1b,
    0x210ea, 0, 0x2a3e09305350ec449a6582593cc7bec195d27d⟩))
noncomputable def moves8_part_1421 : MoveTable := (.leaf (⟨5, 9, (7, 0, 0), ((-13, 6,
    -18), (6, 22, 3), (-18, 3, 14)), 0x4e, 0x284cc, 0,
    0x3023acbd60e0d7181544e97d102fdcb2ab7131⟩))
noncomputable def moves8_part_1422 : MoveTable := (.node moves8_part_1420 moves8_part_1421)
noncomputable def moves8_part_1423 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, -6, 18),
    (-18, -3, -14), (-6, 22, 3)), 0x27, 0x2a80b, 0, 0x2838b02fea50bdde04c88ad369d8980f692b95⟩))
noncomputable def moves8_part_1424 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318, 0,
    0x2837a58b8a03d20aedd9619c035631dd3e4aaa⟩))
noncomputable def moves8_part_1425 : MoveTable := (.node moves8_part_1423 moves8_part_1424)
noncomputable def moves8_part_1426 : MoveTable := (.node moves8_part_1422 moves8_part_1425)
noncomputable def moves8_part_1427 : MoveTable := (.leaf (⟨7, 11, (16, 0, 0), ((13,
    6, 18), (18, 3, -14), (6, -22, 3)), 0x8d, 0x15843, 0,
    0x74645e14f568bec90165a5d1b0e04ec797155⟩))
noncomputable def moves8_part_1428 : MoveTable := (.leaf (⟨5, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
noncomputable def moves8_part_1429 : MoveTable := (.node moves8_part_1427 moves8_part_1428)
noncomputable def moves8_part_1430 : MoveTable := (.leaf (⟨2, 11, (7, 0, 0), ((-13, 18, -6), (-18,
    -14, -3), (-6, 3, 22)), 0x1b, 0x15119, 0,
    0x740f62862de986765bb48274cc7d5b0054abc⟩))
noncomputable def moves8_part_1431 : MoveTable := (.leaf (⟨11, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
noncomputable def moves8_part_1432 : MoveTable := (.node moves8_part_1430 moves8_part_1431)
noncomputable def moves8_part_1433 : MoveTable := (.node moves8_part_1429 moves8_part_1432)
noncomputable def moves8_part_1434 : MoveTable := (.node moves8_part_1426 moves8_part_1433)
noncomputable def moves8_part_1435 : MoveTable := (.node moves8_part_1419 moves8_part_1434)
noncomputable def moves8_part_1436 : MoveTable := (.leaf (⟨3, 21, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (-22, -3, 6)),
    0x78, 0x284cc, 0, 0x2d939e4c02fcc88fbd43b45563332ecc424a3⟩))
noncomputable def moves8_part_1437 : MoveTable := (.leaf (⟨4, 1, (15, 0, 0), ((-3,
    -22, 6), (14, 3, 18), (-18, 6, 13)), 0xe1, 0x232a8, 0,
    0x27acae32711bb852aa374f7024b64044fe0f0c⟩))
noncomputable def moves8_part_1438 : MoveTable := (.node moves8_part_1436 moves8_part_1437)
noncomputable def moves8_part_1439 : MoveTable := (.leaf (⟨7, 1, (8, 0, 0), ((3, 6, 22),
    (-14, 18, -3), (18, 13, -6)), 0x9c, 0x23a42, 0, 0x27a9117bcb62e5769781ea6b052f008a8c7183⟩))
noncomputable def moves8_part_1440 : MoveTable := (.leaf (⟨9, 22, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (6, 13, 18)), 0x36, 0x2a318, 0,
    0x11a4f6ee3447b2fbab8d982caa67e51050489⟩))
noncomputable def moves8_part_1441 : MoveTable := (.node moves8_part_1439 moves8_part_1440)
noncomputable def moves8_part_1442 : MoveTable := (.node moves8_part_1438 moves8_part_1441)
noncomputable def moves8_part_1443 : MoveTable := (.leaf (⟨6, 21, (15, 0, 0), ((-3,
    18, -14), (6, -13, -18), (22, 6, 3)), 0xc6, 0x282a3, 0,
    0x2d201dc95df8dc054cf4fa9aeac55a262a069⟩))
noncomputable def moves8_part_1444 : MoveTable := (.leaf (⟨4, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14, 18, -3)), 0x93, 0x2205d, 0, 0x1f9935d5b9d1155893a63a9598016147a1439b⟩))
noncomputable def moves8_part_1445 : MoveTable := (.node moves8_part_1443 moves8_part_1444)
noncomputable def moves8_part_1446 : MoveTable := (.leaf (⟨6, 6, (8, 0, 0), ((3, -22, 6), (14, -3,
    -18), (-18, -6, -13)), 0xb4, 0x2074a, 0,
    0x195a49716b896c23a92eb6f80447ca8c39dc1c⟩))
noncomputable def moves8_part_1447 : MoveTable := (.leaf (⟨1, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0, 0x2de5c1823dd2a761ad9c59659669c6aa19528⟩))
noncomputable def moves8_part_1448 : MoveTable := (.node moves8_part_1446 moves8_part_1447)
noncomputable def moves8_part_1449 : MoveTable := (.node moves8_part_1445 moves8_part_1448)
noncomputable def moves8_part_1450 : MoveTable := (.node moves8_part_1442 moves8_part_1449)
noncomputable def moves8_part_1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1453 : MoveTable := (.node moves8_part_1451 moves8_part_1452)
noncomputable def moves8_part_1454 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1456 : MoveTable := (.node moves8_part_1454 moves8_part_1455)
noncomputable def moves8_part_1457 : MoveTable := (.node moves8_part_1453 moves8_part_1456)
noncomputable def moves8_part_1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1460 : MoveTable := (.node moves8_part_1458 moves8_part_1459)
noncomputable def moves8_part_1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1463 : MoveTable := (.node moves8_part_1461 moves8_part_1462)
noncomputable def moves8_part_1464 : MoveTable := (.node moves8_part_1460 moves8_part_1463)
noncomputable def moves8_part_1465 : MoveTable := (.node moves8_part_1457 moves8_part_1464)
noncomputable def moves8_part_1466 : MoveTable := (.node moves8_part_1450 moves8_part_1465)
noncomputable def moves8_part_1467 : MoveTable := (.node moves8_part_1435 moves8_part_1466)
noncomputable def moves8_part_1468 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
noncomputable def moves8_part_1469 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0),
    ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x75d75129e63c813244b60a06d65209,
    0⟩))
noncomputable def moves8_part_1470 : MoveTable := (.node moves8_part_1468 moves8_part_1469)
noncomputable def moves8_part_1471 : MoveTable := (.leaf (⟨5, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x33d42aaeee98247b16244c28c68d01, 0⟩))
noncomputable def moves8_part_1472 : MoveTable := (.leaf (⟨5, 2, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (20, 21, 0)), 0x78, 0x2c2c2, 0x8ae657b526b4064954e165d481500e, 0⟩))
noncomputable def moves8_part_1473 : MoveTable := (.node moves8_part_1471 moves8_part_1472)
noncomputable def moves8_part_1474 : MoveTable := (.node moves8_part_1470 moves8_part_1473)
noncomputable def moves8_part_1475 : MoveTable := (.leaf (⟨5, 6, (19, 0, 0), ((-3, -24, -16), (-16,
    -12, 21), (-24, 11, -12)), 0x9c, 0xb544,
    0x346824c0a37c82dbcd68500f5231d6, 0⟩))
noncomputable def moves8_part_1476 : MoveTable := (.leaf (⟨11, 6, (10, 0, 0), ((3, 24, -16), (16,
    12,
    21), (24, -11, -12)), 0x63, 0x1942c, 0x7588c3d5405a2f30b5f228d30a08d1, 0⟩))
noncomputable def moves8_part_1477 : MoveTable := (.node moves8_part_1475 moves8_part_1476)
noncomputable def moves8_part_1478 : MoveTable := (.leaf (⟨5, 4, (19, 0, 0), ((-3, -16, -24), (-24,
    -12, 11), (-16, 21, -12)), 0x78, 0x108e9,
    0x5809553ad27858249e682de23851a6, 0⟩))
noncomputable def moves8_part_1479 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (-24, -12, -11)), 0xb4, 0x13948, 0x78a70a9cd4ba564685c59450c05943, 0⟩))
noncomputable def moves8_part_1480 : MoveTable := (.node moves8_part_1478 moves8_part_1479)
noncomputable def moves8_part_1481 : MoveTable := (.node moves8_part_1477 moves8_part_1480)
noncomputable def moves8_part_1482 : MoveTable := (.node moves8_part_1474 moves8_part_1481)
noncomputable def moves8_part_1483 : MoveTable := (.leaf (⟨11, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0xb9471a40cd3a5130bc4c02ea472a56, 0⟩))
noncomputable def moves8_part_1484 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 16, 24), (-16,
    -21,
    12), (24, -12, 11)), 0x4b, 0x1a14c, 0x8c988b006a0b4ae4dc8b13e133d686, 0⟩))
noncomputable def moves8_part_1485 : MoveTable := (.node moves8_part_1483 moves8_part_1484)
noncomputable def moves8_part_1486 : MoveTable := (.leaf (⟨7,
    7, (10, 0, 0), ((3, -24, 16), (16, -12, -21), (-24, -11, -12)), 0x9c, 0x1ab01,
    0xb307154808285cd225773c28233eb3, 0⟩))
noncomputable def moves8_part_1487 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 24, 16), (-16,
    12,
    -21), (24, 11, -12)), 0x63, 0x13a21, 0xacccfa08f05dc89734a1021521c6cc, 0⟩))
noncomputable def moves8_part_1488 : MoveTable := (.node moves8_part_1486 moves8_part_1487)
noncomputable def moves8_part_1489 : MoveTable := (.node moves8_part_1485 moves8_part_1488)
noncomputable def moves8_part_1490 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (12, 16, -21)), 0x27, 0x1422b,
    0x408b49bef619935838e05922c0c9aa, 0⟩))
noncomputable def moves8_part_1491 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, -24, 12), (-12,
    -16,
    -21), (-24, -3, 16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
noncomputable def moves8_part_1492 : MoveTable := (.node moves8_part_1490 moves8_part_1491)
noncomputable def moves8_part_1493 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -12, -24), (24,
    16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x931446ac31038f0a99237d2c2ba265, 0⟩))
noncomputable def moves8_part_1494 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, 12, -24), (-12,
    21,
    16), (24, 16, -3)), 0xd8, 0x1c445, 0xb9a89905d059ec224c6c2d5ea4022d, 0⟩))
noncomputable def moves8_part_1495 : MoveTable := (.node moves8_part_1493 moves8_part_1494)
noncomputable def moves8_part_1496 : MoveTable := (.node moves8_part_1492 moves8_part_1495)
noncomputable def moves8_part_1497 : MoveTable := (.node moves8_part_1489 moves8_part_1496)
noncomputable def moves8_part_1498 : MoveTable := (.node moves8_part_1482 moves8_part_1497)
noncomputable def moves8_part_1499 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, 12, -24), (-12,
    -21, -16), (-24, 16, -3)),
    0x8d, 0x58ca, 0xae03616e699ece4c8554022d7a894, 0⟩))
noncomputable def moves8_part_1500 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -12,
    -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x8856d2299281dc01a4d52cd1715a8f, 0⟩))
noncomputable def moves8_part_1501 : MoveTable := (.node moves8_part_1499 moves8_part_1500)
noncomputable def moves8_part_1502 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16, 21), (24, -3, 16)), 0xe4,
    0x232a8, 0x29b58950f64c6411ecb0a60675e54, 0⟩))
noncomputable def moves8_part_1503 : MoveTable := (.leaf (⟨3, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (-12, 16, -21)), 0xd8, 0x14741, 0xb5df3a1448aa4c301dd0536416448b, 0⟩))
noncomputable def moves8_part_1504 : MoveTable := (.node moves8_part_1502 moves8_part_1503)
noncomputable def moves8_part_1505 : MoveTable := (.node moves8_part_1501 moves8_part_1504)
noncomputable def moves8_part_1506 : MoveTable := (.leaf (⟨7, 24, (11, 0, 0), ((-21, 16, 12), (-12,
    -24, 11), (16, 3, 24)), 0xd2,
    0x2b460, 0x45cd521ca91ac20a3e626c99674550, 0⟩))
noncomputable def moves8_part_1507 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21, 16, -12),
    (-16, -3, 24), (-12, -24, -11)), 0x1e, 0x15119, 0x5d1f27559681aed110090a0e32c553, 0⟩))
noncomputable def moves8_part_1508 : MoveTable := (.node moves8_part_1506 moves8_part_1507)
noncomputable def moves8_part_1509 : MoveTable := (.leaf (⟨7, 24, (11, 0, 0), ((-21, 12, 16), (-12,
    11, -24), (16, 24, 3)), 0xc6, 0x1d284,
    0x8da12535cc13e7402c233d5372a086, 0⟩))
noncomputable def moves8_part_1510 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, -12, 16), (12,
    -11,
    -24), (-16, -24, 3)), 0x39, 0x2b214, 0x218a84dcf508c0b9d04f7314d84a36, 0⟩))
noncomputable def moves8_part_1511 : MoveTable := (.node moves8_part_1509 moves8_part_1510)
noncomputable def moves8_part_1512 : MoveTable := (.node moves8_part_1508 moves8_part_1511)
noncomputable def moves8_part_1513 : MoveTable := (.node moves8_part_1505 moves8_part_1512)
noncomputable def moves8_part_1514 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21, -12, 16), (-16,
    24, -3), (-12, -11, -24)), 0x36,
    0x2a80b, 0x88e68504a74900269af0acad462dcf, 0⟩))
noncomputable def moves8_part_1515 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 12, 16),
    (16, -24, -3), (12, 11, -24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
noncomputable def moves8_part_1516 : MoveTable := (.node moves8_part_1514 moves8_part_1515)
noncomputable def moves8_part_1517 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d, 0x1d062,
    0x936cc8ba0a7d05358c01ba2a639125, 0⟩))
noncomputable def moves8_part_1518 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 16, 12), (16,
    -3,
    -24), (12, -24, 11)), 0xe1, 0x2a318, 0x404678966a20920341b7a2e4fabacc, 0⟩))
noncomputable def moves8_part_1519 : MoveTable := (.node moves8_part_1517 moves8_part_1518)
noncomputable def moves8_part_1520 : MoveTable := (.node moves8_part_1516 moves8_part_1519)
noncomputable def moves8_part_1521 : MoveTable := (.leaf (⟨4, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    20), (0, 20, -21)), 0xd8, 0x2508b,
    0x231a7039e38cab611825a291782d33, 0⟩))
noncomputable def moves8_part_1522 : MoveTable := (.leaf (⟨4, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, -21, 20)), 0xe4, 0x2c419, 0x5de6a4d20829822b4ab171c6c7900d, 0⟩))
noncomputable def moves8_part_1523 : MoveTable := (.node moves8_part_1521 moves8_part_1522)
noncomputable def moves8_part_1524 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1526 : MoveTable := (.node moves8_part_1524 moves8_part_1525)
noncomputable def moves8_part_1527 : MoveTable := (.node moves8_part_1523 moves8_part_1526)
noncomputable def moves8_part_1528 : MoveTable := (.node moves8_part_1520 moves8_part_1527)
noncomputable def moves8_part_1529 : MoveTable := (.node moves8_part_1513 moves8_part_1528)
noncomputable def moves8_part_1530 : MoveTable := (.node moves8_part_1498 moves8_part_1529)
noncomputable def moves8_part_1531 : MoveTable := (.node moves8_part_1467 moves8_part_1530)
noncomputable def moves8_part_1532 : MoveTable := (.node moves8_part_1404 moves8_part_1531)
noncomputable def moves8_part_1533 : MoveTable := (.node moves8_part_1277 moves8_part_1532)
noncomputable def moves8_part_1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x8b4ab386e073ec6a208a9b2a910e50, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
noncomputable def moves8_part_1535 : MoveTable := (.leaf (⟨5, 2,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115,
    0xb50c08a20e3aeeaa95ed990620a64c, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
noncomputable def moves8_part_1536 : MoveTable := (.node moves8_part_1534 moves8_part_1535)
noncomputable def moves8_part_1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2), (-2, -1,
    -2), (-2, 2, 1)), 0, 0x8ae2,
    0x64d3518a12451447b8d66c56509c17, 0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
noncomputable def moves8_part_1538 : MoveTable := (.leaf (⟨5, 2,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (2, 1, -2)), 0, 0xbb10,
    0x24c43485922d5af59d57a5806445d0, 0x37657113eb1d196615a02e2d17033982b491af⟩))
noncomputable def moves8_part_1539 : MoveTable := (.node moves8_part_1537 moves8_part_1538)
noncomputable def moves8_part_1540 : MoveTable := (.node moves8_part_1536 moves8_part_1539)
noncomputable def moves8_part_1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1542 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1543 : MoveTable := (.node moves8_part_1541 moves8_part_1542)
noncomputable def moves8_part_1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1546 : MoveTable := (.node moves8_part_1544 moves8_part_1545)
noncomputable def moves8_part_1547 : MoveTable := (.node moves8_part_1543 moves8_part_1546)
noncomputable def moves8_part_1548 : MoveTable := (.node moves8_part_1540 moves8_part_1547)
noncomputable def moves8_part_1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1551 : MoveTable := (.node moves8_part_1549 moves8_part_1550)
noncomputable def moves8_part_1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1554 : MoveTable := (.node moves8_part_1552 moves8_part_1553)
noncomputable def moves8_part_1555 : MoveTable := (.node moves8_part_1551 moves8_part_1554)
noncomputable def moves8_part_1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1557 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1558 : MoveTable := (.node moves8_part_1556 moves8_part_1557)
noncomputable def moves8_part_1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1561 : MoveTable := (.node moves8_part_1559 moves8_part_1560)
noncomputable def moves8_part_1562 : MoveTable := (.node moves8_part_1558 moves8_part_1561)
noncomputable def moves8_part_1563 : MoveTable := (.node moves8_part_1555 moves8_part_1562)
noncomputable def moves8_part_1564 : MoveTable := (.node moves8_part_1548 moves8_part_1563)
noncomputable def moves8_part_1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1567 : MoveTable := (.node moves8_part_1565 moves8_part_1566)
noncomputable def moves8_part_1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1570 : MoveTable := (.node moves8_part_1568 moves8_part_1569)
noncomputable def moves8_part_1571 : MoveTable := (.node moves8_part_1567 moves8_part_1570)
noncomputable def moves8_part_1572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1573 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1574 : MoveTable := (.node moves8_part_1572 moves8_part_1573)
noncomputable def moves8_part_1575 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1577 : MoveTable := (.node moves8_part_1575 moves8_part_1576)
noncomputable def moves8_part_1578 : MoveTable := (.node moves8_part_1574 moves8_part_1577)
noncomputable def moves8_part_1579 : MoveTable := (.node moves8_part_1571 moves8_part_1578)
noncomputable def moves8_part_1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1582 : MoveTable := (.node moves8_part_1580 moves8_part_1581)
noncomputable def moves8_part_1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_1584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1585 : MoveTable := (.node moves8_part_1583 moves8_part_1584)
noncomputable def moves8_part_1586 : MoveTable := (.node moves8_part_1582 moves8_part_1585)
noncomputable def moves8_part_1587 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1588 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1589 : MoveTable := (.node moves8_part_1587 moves8_part_1588)
noncomputable def moves8_part_1590 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1592 : MoveTable := (.node moves8_part_1590 moves8_part_1591)
noncomputable def moves8_part_1593 : MoveTable := (.node moves8_part_1589 moves8_part_1592)
noncomputable def moves8_part_1594 : MoveTable := (.node moves8_part_1586 moves8_part_1593)
noncomputable def moves8_part_1595 : MoveTable := (.node moves8_part_1579 moves8_part_1594)
noncomputable def moves8_part_1596 : MoveTable := (.node moves8_part_1564 moves8_part_1595)
noncomputable def moves8_part_1597 : MoveTable := (.leaf (⟨9, 2, (2, 0,
    0), ((3, 4, 0), (0, 0, 5), (-4, 3, 0)), 0x87, 0, 0xa98ec1a28b141e0546612ba4db2497,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
noncomputable def moves8_part_1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0, -3)), 0x93, 0, 0x4b6ee216d20c66a041e243166a5467,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
noncomputable def moves8_part_1599 : MoveTable := (.node moves8_part_1597 moves8_part_1598)
noncomputable def moves8_part_1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0,
    -5, 0), (4, 0, 3)), 0x93, 0, 0x202724056f614f7a24d68d4628354e,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
noncomputable def moves8_part_1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0x715b24dae48a8338080f3558740d74,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
noncomputable def moves8_part_1602 : MoveTable := (.node moves8_part_1600 moves8_part_1601)
noncomputable def moves8_part_1603 : MoveTable := (.node moves8_part_1599 moves8_part_1602)
noncomputable def moves8_part_1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x339e22b1a14254b390609d63785a54,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
noncomputable def moves8_part_1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0xacef1b429221c034a16a7184f6142d,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
noncomputable def moves8_part_1606 : MoveTable := (.node moves8_part_1604 moves8_part_1605)
noncomputable def moves8_part_1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_1609 : MoveTable := (.node moves8_part_1607 moves8_part_1608)
noncomputable def moves8_part_1610 : MoveTable := (.node moves8_part_1606 moves8_part_1609)
noncomputable def moves8_part_1611 : MoveTable := (.node moves8_part_1603 moves8_part_1610)
noncomputable def moves8_part_1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1614 : MoveTable := (.node moves8_part_1612 moves8_part_1613)
noncomputable def moves8_part_1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1616 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1617 : MoveTable := (.node moves8_part_1615 moves8_part_1616)
noncomputable def moves8_part_1618 : MoveTable := (.node moves8_part_1614 moves8_part_1617)
noncomputable def moves8_part_1619 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1621 : MoveTable := (.node moves8_part_1619 moves8_part_1620)
noncomputable def moves8_part_1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1624 : MoveTable := (.node moves8_part_1622 moves8_part_1623)
noncomputable def moves8_part_1625 : MoveTable := (.node moves8_part_1621 moves8_part_1624)
noncomputable def moves8_part_1626 : MoveTable := (.node moves8_part_1618 moves8_part_1625)
noncomputable def moves8_part_1627 : MoveTable := (.node moves8_part_1611 moves8_part_1626)
noncomputable def moves8_part_1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1629 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_1630 : MoveTable := (.node moves8_part_1628 moves8_part_1629)
noncomputable def moves8_part_1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1633 : MoveTable := (.node moves8_part_1631 moves8_part_1632)
noncomputable def moves8_part_1634 : MoveTable := (.node moves8_part_1630 moves8_part_1633)
noncomputable def moves8_part_1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1636 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1637 : MoveTable := (.node moves8_part_1635 moves8_part_1636)
noncomputable def moves8_part_1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1640 : MoveTable := (.node moves8_part_1638 moves8_part_1639)
noncomputable def moves8_part_1641 : MoveTable := (.node moves8_part_1637 moves8_part_1640)
noncomputable def moves8_part_1642 : MoveTable := (.node moves8_part_1634 moves8_part_1641)
noncomputable def moves8_part_1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1645 : MoveTable := (.node moves8_part_1643 moves8_part_1644)
noncomputable def moves8_part_1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1648 : MoveTable := (.node moves8_part_1646 moves8_part_1647)
noncomputable def moves8_part_1649 : MoveTable := (.node moves8_part_1645 moves8_part_1648)
noncomputable def moves8_part_1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1651 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1652 : MoveTable := (.node moves8_part_1650 moves8_part_1651)
noncomputable def moves8_part_1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1655 : MoveTable := (.node moves8_part_1653 moves8_part_1654)
noncomputable def moves8_part_1656 : MoveTable := (.node moves8_part_1652 moves8_part_1655)
noncomputable def moves8_part_1657 : MoveTable := (.node moves8_part_1649 moves8_part_1656)
noncomputable def moves8_part_1658 : MoveTable := (.node moves8_part_1642 moves8_part_1657)
noncomputable def moves8_part_1659 : MoveTable := (.node moves8_part_1627 moves8_part_1658)
noncomputable def moves8_part_1660 : MoveTable := (.node moves8_part_1596 moves8_part_1659)
noncomputable def moves8_part_1661 : MoveTable := (.leaf (⟨7, 20, (8,
    0, 0), ((3, -22, -6), (-18, -6, 13), (14, -3, 18)), 0xd2, 0xd423, 0,
    0x30e7da69642862d57cba259035433ec448875d⟩))
noncomputable def moves8_part_1662 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, -14, 18), (-6,
    -18, -13), (22, -3, -6)), 0xd2, 0x4ad1, 0, 0x182b77207166fe577136b01bb4ea849741a089⟩))
noncomputable def moves8_part_1663 : MoveTable := (.node moves8_part_1661 moves8_part_1662)
noncomputable def moves8_part_1664 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (6, -13, 18)), 0x9c, 0xd702, 0,
    0x1c30a392a476c9df00ed7243be16d254d30965⟩))
noncomputable def moves8_part_1665 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, 6, -22), (14,
    18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0, 0x37283f0c56a65a1e26ad97c2240143ae21f5b9⟩))
noncomputable def moves8_part_1666 : MoveTable := (.node moves8_part_1664 moves8_part_1665)
noncomputable def moves8_part_1667 : MoveTable := (.node moves8_part_1663 moves8_part_1666)
noncomputable def moves8_part_1668 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)), 0x9c, 0x4ad1, 0,
    0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
noncomputable def moves8_part_1669 : MoveTable := (.leaf (⟨2, 3, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (22, -6, 3)), 0x39, 0x466a, 0, 0x182766767f4a036f1c0d75181d77a364a42464⟩))
noncomputable def moves8_part_1670 : MoveTable := (.node moves8_part_1668 moves8_part_1669)
noncomputable def moves8_part_1671 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (-22, -3, -6)), 0x78, 0x1c445, 0,
    0x261831511dbb915ea97535cd91af2a25832ce0⟩))
noncomputable def moves8_part_1672 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (14, 3, -18)), 0x2d, 0xc15a, 0, 0x2d0469d23b711bb0d9e976b50aa901263e502f⟩))
noncomputable def moves8_part_1673 : MoveTable := (.node moves8_part_1671 moves8_part_1672)
noncomputable def moves8_part_1674 : MoveTable := (.node moves8_part_1670 moves8_part_1673)
noncomputable def moves8_part_1675 : MoveTable := (.node moves8_part_1667 moves8_part_1674)
noncomputable def moves8_part_1676 : MoveTable := (.leaf (⟨1, 11, (7, 0, 0), ((-13, 18, 6), (-18,
    -14, 3), (-6, 3, -22)), 0x4e,
    0x2a0e1, 0, 0x283e85115b12fcc0bb6dc449b8e6b68185565c⟩))
noncomputable def moves8_part_1677 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13, -6,
    18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
noncomputable def moves8_part_1678 : MoveTable := (.node moves8_part_1676 moves8_part_1677)
noncomputable def moves8_part_1679 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
noncomputable def moves8_part_1680 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558, 0,
    0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
noncomputable def moves8_part_1681 : MoveTable := (.node moves8_part_1679 moves8_part_1680)
noncomputable def moves8_part_1682 : MoveTable := (.node moves8_part_1678 moves8_part_1681)
noncomputable def moves8_part_1683 : MoveTable := (.leaf (⟨4, 15, (16, 0, 0), ((13,
    6, 18), (-6, 22, -3), (-18, -3, 14)), 0xb1, 0x4ad1, 0,
    0x398b1a3270caad932051e7c2f5313b6587517⟩))
noncomputable def moves8_part_1684 : MoveTable := (.leaf (⟨1, 11, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (-6, -3, -22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
noncomputable def moves8_part_1685 : MoveTable := (.node moves8_part_1683 moves8_part_1684)
noncomputable def moves8_part_1686 : MoveTable := (.leaf (⟨3, 13, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (-6, 3, 22)), 0x4e, 0xc15a, 0,
    0x75172096a9c88e344b30a17c8e6ddf205ce9d⟩))
noncomputable def moves8_part_1687 : MoveTable := (.leaf (⟨3, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0, 0x1b393a6141d354ac17ae98465838dd35d178d⟩))
noncomputable def moves8_part_1688 : MoveTable := (.node moves8_part_1686 moves8_part_1687)
noncomputable def moves8_part_1689 : MoveTable := (.node moves8_part_1685 moves8_part_1688)
noncomputable def moves8_part_1690 : MoveTable := (.node moves8_part_1682 moves8_part_1689)
noncomputable def moves8_part_1691 : MoveTable := (.node moves8_part_1675 moves8_part_1690)
noncomputable def moves8_part_1692 : MoveTable := (.leaf (⟨10, 3, (8, 0, 0), ((3, 14, 18), (-6, 18,
    -13), (22, 3, -6)),
    0x2d, 0x202d5, 0, 0x4c9bdc5c82ddc04dadc7955d2123aaed4a083⟩))
noncomputable def moves8_part_1693 : MoveTable := (.leaf (⟨7, 20, (8, 0, 0), ((3,
    22, -6), (-18, 6, 13), (14, 3, 18)), 0x2d, 0x29622, 0,
    0x1d8a19909a5f6966e85f0b5110fb50c0de8751⟩))
noncomputable def moves8_part_1694 : MoveTable := (.node moves8_part_1692 moves8_part_1693)
noncomputable def moves8_part_1695 : MoveTable := (.leaf (⟨4, 23, (15, 0, 0), ((-3, -6,
    -22), (14, -18, 3), (18, 13, -6)), 0xc9, 0x2b881, 0,
    0x25b9955ac320f5f2b689a87b890e00489cf5a3⟩))
noncomputable def moves8_part_1696 : MoveTable := (.leaf (⟨11, 17, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3), (6, 13, 18)), 0xc9, 0x29503, 0, 0x6edb291e4828c93b5c027753749858ef28966⟩))
noncomputable def moves8_part_1697 : MoveTable := (.node moves8_part_1695 moves8_part_1696)
noncomputable def moves8_part_1698 : MoveTable := (.node moves8_part_1694 moves8_part_1697)
noncomputable def moves8_part_1699 : MoveTable := (.leaf (⟨2, 18, (8, 0, 0), ((3, -18, 14), (6, -13,
    -18), (22, 6, 3)), 0x39, 0x2b460, 0,
    0x5258e3c6e217a3c3bb7515613532e5c951c06⟩))
noncomputable def moves8_part_1700 : MoveTable := (.leaf (⟨5, 6, (15, 0, 0), ((-3, 6, 22), (-14,
    -18,
    3), (18, -13, 6)), 0xc9, 0x202d5, 0, 0x1958ba56a116d4e90fc6fa53a8238185904f97⟩))
noncomputable def moves8_part_1701 : MoveTable := (.node moves8_part_1699 moves8_part_1700)
noncomputable def moves8_part_1702 : MoveTable := (.leaf (⟨9, 5, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (14, -3, -18)), 0xd2, 0x21558, 0,
    0x216c44ed7491adafa5366ec98c04aa5427d03c⟩))
noncomputable def moves8_part_1703 : MoveTable := (.leaf (⟨5, 4, (8, 0, 0), ((3, -14, -18), (6, 18,
    -13), (-22, 3, -6)), 0x87, 0x23a42, 0, 0x33ee4765460cd71d4aa457960a86bf6402ce6⟩))
noncomputable def moves8_part_1704 : MoveTable := (.node moves8_part_1702 moves8_part_1703)
noncomputable def moves8_part_1705 : MoveTable := (.node moves8_part_1701 moves8_part_1704)
noncomputable def moves8_part_1706 : MoveTable := (.node moves8_part_1698 moves8_part_1705)
noncomputable def moves8_part_1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1709 : MoveTable := (.node moves8_part_1707 moves8_part_1708)
noncomputable def moves8_part_1710 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1712 : MoveTable := (.node moves8_part_1710 moves8_part_1711)
noncomputable def moves8_part_1713 : MoveTable := (.node moves8_part_1709 moves8_part_1712)
noncomputable def moves8_part_1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1716 : MoveTable := (.node moves8_part_1714 moves8_part_1715)
noncomputable def moves8_part_1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1719 : MoveTable := (.node moves8_part_1717 moves8_part_1718)
noncomputable def moves8_part_1720 : MoveTable := (.node moves8_part_1716 moves8_part_1719)
noncomputable def moves8_part_1721 : MoveTable := (.node moves8_part_1713 moves8_part_1720)
noncomputable def moves8_part_1722 : MoveTable := (.node moves8_part_1706 moves8_part_1721)
noncomputable def moves8_part_1723 : MoveTable := (.node moves8_part_1691 moves8_part_1722)
noncomputable def moves8_part_1724 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29),
    (-20, 21, 0)), 0xd2, 0x2c2c2, 0xa9cc15116192f13025569e655a60f, 0⟩))
noncomputable def moves8_part_1725 : MoveTable := (.leaf (⟨8, 1, (18, 0, 0),
    ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x495e783573a8246892e3a32ca4044e,
    0⟩))
noncomputable def moves8_part_1726 : MoveTable := (.node moves8_part_1724 moves8_part_1725)
noncomputable def moves8_part_1727 : MoveTable := (.leaf (⟨6, 2, (18, 0, 0), ((21, 0, -20), (0, -29,
    0), (-20, 0, -21)), 0x6c,
    0x25650, 0xa21d70304a0d4f224076694cb4c5f3, 0⟩))
noncomputable def moves8_part_1728 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (-20, -21, 0)), 0x2d, 0x254c1, 0x3b4b34adf001ab220e375058ea0ac8, 0⟩))
noncomputable def moves8_part_1729 : MoveTable := (.node moves8_part_1727 moves8_part_1728)
noncomputable def moves8_part_1730 : MoveTable := (.node moves8_part_1726 moves8_part_1729)
noncomputable def moves8_part_1731 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, 24, 16), (24, -11,
    12), (-16, -12, 21)), 0x39, 0x1754,
    0x156015ccc7744afa5d4940c9603592, 0⟩))
noncomputable def moves8_part_1732 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12,
    21), (-24, 11, 12)), 0xc9, 0x14e5, 0x59ea9b11f1734c282143a49812cee0, 0⟩))
noncomputable def moves8_part_1733 : MoveTable := (.node moves8_part_1731 moves8_part_1732)
noncomputable def moves8_part_1734 : MoveTable := (.leaf (⟨1,
    5, (10, 0, 0), ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2,
    0x6da43620044dd547c4ae984f530970, 0⟩))
noncomputable def moves8_part_1735 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (24, 12, 11)), 0xe1, 0xbb10, 0x4d0a61c6020bdb25dd1321dcab0195, 0⟩))
noncomputable def moves8_part_1736 : MoveTable := (.node moves8_part_1734 moves8_part_1735)
noncomputable def moves8_part_1737 : MoveTable := (.node moves8_part_1733 moves8_part_1736)
noncomputable def moves8_part_1738 : MoveTable := (.node moves8_part_1730 moves8_part_1737)
noncomputable def moves8_part_1739 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (-16, -21, -12)), 0xd2,
    0x14e5, 0xcea711a0b8bdc5ba68ab347243080, 0⟩))
noncomputable def moves8_part_1740 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x3914e05aacbae687864da24c588c50, 0⟩))
noncomputable def moves8_part_1741 : MoveTable := (.node moves8_part_1739 moves8_part_1740)
noncomputable def moves8_part_1742 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, -24, 16), (24, 11,
    12), (-16, 12, 21)), 0x93, 0x8953,
    0x1a2c46824cbd12a8b9e5a88309ace6, 0⟩))
noncomputable def moves8_part_1743 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
noncomputable def moves8_part_1744 : MoveTable := (.node moves8_part_1742 moves8_part_1743)
noncomputable def moves8_part_1745 : MoveTable := (.node moves8_part_1741 moves8_part_1744)
noncomputable def moves8_part_1746 : MoveTable := (.leaf (⟨6, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)), 0x72, 0xd423,
    0x752622a420ac1e3322366c8eab916c, 0⟩))
noncomputable def moves8_part_1747 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, 24, -12), (-24,
    -3,
    16), (12, 16, 21)), 0xd8, 0x29503, 0x5b2e43a9b28d8c878eb0080a9989d4, 0⟩))
noncomputable def moves8_part_1748 : MoveTable := (.node moves8_part_1746 moves8_part_1747)
noncomputable def moves8_part_1749 : MoveTable := (.leaf (⟨10,
    17, (21, 0, 0), ((-11, 12, 24), (-12, 21, -16), (-24, -16, -3)), 0x27, 0x2b214,
    0x3add64b263aaa45051b14189713c30, 0⟩))
noncomputable def moves8_part_1750 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, -12, 24), (24,
    16,
    -3), (-12, 21, 16)), 0x1b, 0xd0d4, 0x2cc2e051227d47089ac8b9d6d6488a, 0⟩))
noncomputable def moves8_part_1751 : MoveTable := (.node moves8_part_1749 moves8_part_1750)
noncomputable def moves8_part_1752 : MoveTable := (.node moves8_part_1748 moves8_part_1751)
noncomputable def moves8_part_1753 : MoveTable := (.node moves8_part_1745 moves8_part_1752)
noncomputable def moves8_part_1754 : MoveTable := (.node moves8_part_1738 moves8_part_1753)
noncomputable def moves8_part_1755 : MoveTable := (.leaf (⟨10, 17, (21, 0, 0), ((-11, -12, 24),
    (-12, -21, -16), (-24, 16, -3)),
    0x72, 0x1d811, 0x322e478a01a022d554b259ece62473, 0⟩))
noncomputable def moves8_part_1756 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, 12,
    24), (24, -16, -3), (-12, -21, 16)), 0xb1, 0x298d0, 0x3ddab9314434516abe03995c1a0049, 0⟩))
noncomputable def moves8_part_1757 : MoveTable := (.node moves8_part_1755 moves8_part_1756)
noncomputable def moves8_part_1758 : MoveTable := (.leaf (⟨6, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d,
    0x210ea, 0x1a1f6a992e6dce00924a2ae6265230, 0⟩))
noncomputable def moves8_part_1759 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (12, -16, 21)), 0x8d, 0xd702, 0x52514e8e1be15b450662c9751e4d, 0⟩))
noncomputable def moves8_part_1760 : MoveTable := (.node moves8_part_1758 moves8_part_1759)
noncomputable def moves8_part_1761 : MoveTable := (.node moves8_part_1757 moves8_part_1760)
noncomputable def moves8_part_1762 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (16, 3, 24)), 0x87,
    0x232a8, 0x706039466fab6f6124b45914041d86, 0⟩))
noncomputable def moves8_part_1763 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, 16, -12),
    (12, 24, 11), (16, 3, -24)), 0xd2, 0x454b, 0x7856049d0314caa8464ea32b6b91a6, 0⟩))
noncomputable def moves8_part_1764 : MoveTable := (.node moves8_part_1762 moves8_part_1763)
noncomputable def moves8_part_1765 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (-12, 11, -24)), 0x36, 0xc615,
    0x20c406a92882cc193e96a9dc5bb233, 0⟩))
noncomputable def moves8_part_1766 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (-12, 11, 24)), 0x63, 0x2909c, 0x8c95d09629c6abc02e6350f9c6b2, 0⟩))
noncomputable def moves8_part_1767 : MoveTable := (.node moves8_part_1765 moves8_part_1766)
noncomputable def moves8_part_1768 : MoveTable := (.node moves8_part_1764 moves8_part_1767)
noncomputable def moves8_part_1769 : MoveTable := (.node moves8_part_1761 moves8_part_1768)
noncomputable def moves8_part_1770 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12, -11, -24)), 0x63,
    0x21a13, 0x3d4ae65e717cad45c0261900253509, 0⟩))
noncomputable def moves8_part_1771 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21, 12, 16),
    (-16, 24, 3), (-12, -11, 24)), 0x36, 0xd898, 0x6b1e88ce5585dc13954310126a2ec4, 0⟩))
noncomputable def moves8_part_1772 : MoveTable := (.node moves8_part_1770 moves8_part_1771)
noncomputable def moves8_part_1773 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (16, -3, 24)), 0x78, 0x1c0a9,
    0x22c0a3a0cc48a856d6d70b8708c9f3, 0⟩))
noncomputable def moves8_part_1774 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, -16, -12),
    (12,
    -24, 11), (16, -3, -24)), 0x2d, 0x2074a, 0x652d525ccd8c1d2989450bc0b3a468, 0⟩))
noncomputable def moves8_part_1775 : MoveTable := (.node moves8_part_1773 moves8_part_1774)
noncomputable def moves8_part_1776 : MoveTable := (.node moves8_part_1772 moves8_part_1775)
noncomputable def moves8_part_1777 : MoveTable := (.leaf (⟨7, 29, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, -21, -20)), 0x1b, 0x2c419,
    0x8a15592576200e384e970b58513dc6, 0⟩))
noncomputable def moves8_part_1778 : MoveTable := (.leaf (⟨7, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, 21, -20)), 0xb1, 0x2521a, 0x684ac788ce9c2f401067446aa4cacb, 0⟩))
noncomputable def moves8_part_1779 : MoveTable := (.node moves8_part_1777 moves8_part_1778)
noncomputable def moves8_part_1780 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1782 : MoveTable := (.node moves8_part_1780 moves8_part_1781)
noncomputable def moves8_part_1783 : MoveTable := (.node moves8_part_1779 moves8_part_1782)
noncomputable def moves8_part_1784 : MoveTable := (.node moves8_part_1776 moves8_part_1783)
noncomputable def moves8_part_1785 : MoveTable := (.node moves8_part_1769 moves8_part_1784)
noncomputable def moves8_part_1786 : MoveTable := (.node moves8_part_1754 moves8_part_1785)
noncomputable def moves8_part_1787 : MoveTable := (.node moves8_part_1723 moves8_part_1786)
noncomputable def moves8_part_1788 : MoveTable := (.node moves8_part_1660 moves8_part_1787)
noncomputable def moves8_part_1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x8b4ab386e073ec6a208a9b2a910e50, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
noncomputable def moves8_part_1790 : MoveTable := (.leaf (⟨10, 0,
    (2, 0, 0), ((-1, 2, -2), (2, 2, 1), (2, -1, -2)), 0, 0x1754, 0x396f10342bb38cf251481565383069,
    0x31583f923349dc8b4376d9709528b028b8aa67⟩))
noncomputable def moves8_part_1791 : MoveTable := (.node moves8_part_1789 moves8_part_1790)
noncomputable def moves8_part_1792 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x4898494c23695f552ee7401d485a26,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
noncomputable def moves8_part_1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x916957dd4498d696c581102d071d06,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_1794 : MoveTable := (.node moves8_part_1792 moves8_part_1793)
noncomputable def moves8_part_1795 : MoveTable := (.node moves8_part_1791 moves8_part_1794)
noncomputable def moves8_part_1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1798 : MoveTable := (.node moves8_part_1796 moves8_part_1797)
noncomputable def moves8_part_1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1801 : MoveTable := (.node moves8_part_1799 moves8_part_1800)
noncomputable def moves8_part_1802 : MoveTable := (.node moves8_part_1798 moves8_part_1801)
noncomputable def moves8_part_1803 : MoveTable := (.node moves8_part_1795 moves8_part_1802)
noncomputable def moves8_part_1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1806 : MoveTable := (.node moves8_part_1804 moves8_part_1805)
noncomputable def moves8_part_1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1809 : MoveTable := (.node moves8_part_1807 moves8_part_1808)
noncomputable def moves8_part_1810 : MoveTable := (.node moves8_part_1806 moves8_part_1809)
noncomputable def moves8_part_1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1813 : MoveTable := (.node moves8_part_1811 moves8_part_1812)
noncomputable def moves8_part_1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_1816 : MoveTable := (.node moves8_part_1814 moves8_part_1815)
noncomputable def moves8_part_1817 : MoveTable := (.node moves8_part_1813 moves8_part_1816)
noncomputable def moves8_part_1818 : MoveTable := (.node moves8_part_1810 moves8_part_1817)
noncomputable def moves8_part_1819 : MoveTable := (.node moves8_part_1803 moves8_part_1818)
noncomputable def moves8_part_1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1822 : MoveTable := (.node moves8_part_1820 moves8_part_1821)
noncomputable def moves8_part_1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1824 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1825 : MoveTable := (.node moves8_part_1823 moves8_part_1824)
noncomputable def moves8_part_1826 : MoveTable := (.node moves8_part_1822 moves8_part_1825)
noncomputable def moves8_part_1827 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1829 : MoveTable := (.node moves8_part_1827 moves8_part_1828)
noncomputable def moves8_part_1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1832 : MoveTable := (.node moves8_part_1830 moves8_part_1831)
noncomputable def moves8_part_1833 : MoveTable := (.node moves8_part_1829 moves8_part_1832)
noncomputable def moves8_part_1834 : MoveTable := (.node moves8_part_1826 moves8_part_1833)
noncomputable def moves8_part_1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1837 : MoveTable := (.node moves8_part_1835 moves8_part_1836)
noncomputable def moves8_part_1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1840 : MoveTable := (.node moves8_part_1838 moves8_part_1839)
noncomputable def moves8_part_1841 : MoveTable := (.node moves8_part_1837 moves8_part_1840)
noncomputable def moves8_part_1842 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1844 : MoveTable := (.node moves8_part_1842 moves8_part_1843)
noncomputable def moves8_part_1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1847 : MoveTable := (.node moves8_part_1845 moves8_part_1846)
noncomputable def moves8_part_1848 : MoveTable := (.node moves8_part_1844 moves8_part_1847)
noncomputable def moves8_part_1849 : MoveTable := (.node moves8_part_1841 moves8_part_1848)
noncomputable def moves8_part_1850 : MoveTable := (.node moves8_part_1834 moves8_part_1849)
noncomputable def moves8_part_1851 : MoveTable := (.node moves8_part_1819 moves8_part_1850)
noncomputable def moves8_part_1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0x1c22aab84da193661cb79a08b03e41,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
noncomputable def moves8_part_1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x53a0d18a3535a893dd855bd019c880,
    0x127b2335bef06795a098e2b613bae524a70450⟩))
noncomputable def moves8_part_1854 : MoveTable := (.node moves8_part_1852 moves8_part_1853)
noncomputable def moves8_part_1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0xef14954e6989482c52ad8e19bd0c,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
noncomputable def moves8_part_1856 : MoveTable := (.leaf (⟨10, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
noncomputable def moves8_part_1857 : MoveTable := (.node moves8_part_1855 moves8_part_1856)
noncomputable def moves8_part_1858 : MoveTable := (.node moves8_part_1854 moves8_part_1857)
noncomputable def moves8_part_1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0,
    0), (0, -3, -4), (0, -4, 3)), 0xd8, 0, 0xbad53a25106b1eeb56511100609c65,
    0x39d4886550026610f07a1736df6e8d312ceab6⟩))
noncomputable def moves8_part_1860 : MoveTable := (.leaf (⟨6, 4, (0, 2, 0), ((5, 0, 0), (0, 3, -4),
    (0, 4, 3)), 0x8d, 0, 0x208c0384a3ada32635cf5de6a4d208,
    0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
noncomputable def moves8_part_1861 : MoveTable := (.node moves8_part_1859 moves8_part_1860)
noncomputable def moves8_part_1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_1864 : MoveTable := (.node moves8_part_1862 moves8_part_1863)
noncomputable def moves8_part_1865 : MoveTable := (.node moves8_part_1861 moves8_part_1864)
noncomputable def moves8_part_1866 : MoveTable := (.node moves8_part_1858 moves8_part_1865)
noncomputable def moves8_part_1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1869 : MoveTable := (.node moves8_part_1867 moves8_part_1868)
noncomputable def moves8_part_1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1872 : MoveTable := (.node moves8_part_1870 moves8_part_1871)
noncomputable def moves8_part_1873 : MoveTable := (.node moves8_part_1869 moves8_part_1872)
noncomputable def moves8_part_1874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1876 : MoveTable := (.node moves8_part_1874 moves8_part_1875)
noncomputable def moves8_part_1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1879 : MoveTable := (.node moves8_part_1877 moves8_part_1878)
noncomputable def moves8_part_1880 : MoveTable := (.node moves8_part_1876 moves8_part_1879)
noncomputable def moves8_part_1881 : MoveTable := (.node moves8_part_1873 moves8_part_1880)
noncomputable def moves8_part_1882 : MoveTable := (.node moves8_part_1866 moves8_part_1881)
noncomputable def moves8_part_1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_1885 : MoveTable := (.node moves8_part_1883 moves8_part_1884)
noncomputable def moves8_part_1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1888 : MoveTable := (.node moves8_part_1886 moves8_part_1887)
noncomputable def moves8_part_1889 : MoveTable := (.node moves8_part_1885 moves8_part_1888)
noncomputable def moves8_part_1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1891 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1892 : MoveTable := (.node moves8_part_1890 moves8_part_1891)
noncomputable def moves8_part_1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1895 : MoveTable := (.node moves8_part_1893 moves8_part_1894)
noncomputable def moves8_part_1896 : MoveTable := (.node moves8_part_1892 moves8_part_1895)
noncomputable def moves8_part_1897 : MoveTable := (.node moves8_part_1889 moves8_part_1896)
noncomputable def moves8_part_1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1900 : MoveTable := (.node moves8_part_1898 moves8_part_1899)
noncomputable def moves8_part_1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1903 : MoveTable := (.node moves8_part_1901 moves8_part_1902)
noncomputable def moves8_part_1904 : MoveTable := (.node moves8_part_1900 moves8_part_1903)
noncomputable def moves8_part_1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1906 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1907 : MoveTable := (.node moves8_part_1905 moves8_part_1906)
noncomputable def moves8_part_1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1910 : MoveTable := (.node moves8_part_1908 moves8_part_1909)
noncomputable def moves8_part_1911 : MoveTable := (.node moves8_part_1907 moves8_part_1910)
noncomputable def moves8_part_1912 : MoveTable := (.node moves8_part_1904 moves8_part_1911)
noncomputable def moves8_part_1913 : MoveTable := (.node moves8_part_1897 moves8_part_1912)
noncomputable def moves8_part_1914 : MoveTable := (.node moves8_part_1882 moves8_part_1913)
noncomputable def moves8_part_1915 : MoveTable := (.node moves8_part_1851 moves8_part_1914)
noncomputable def moves8_part_1916 : MoveTable := (.leaf (⟨3, 6, (8,
    0, 0), ((3, -22, -6), (14, -3, 18), (-18, -6, 13)), 0xe1, 0x466a, 0,
    0x2ac9522b736c44613dd15fb0c0e256466982fc⟩))
noncomputable def moves8_part_1917 : MoveTable := (.leaf (⟨5, 18, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (22, -3, -6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
noncomputable def moves8_part_1918 : MoveTable := (.node moves8_part_1916 moves8_part_1917)
noncomputable def moves8_part_1919 : MoveTable := (.leaf (⟨11, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
noncomputable def moves8_part_1920 : MoveTable := (.leaf (⟨4, 6, (8, 0, 0), ((3, -6, 22), (14, 18,
    3), (-18, 13, 6)), 0x36, 0x429d, 0, 0x2ac746d2251abd25e8de0bd51c613432207277⟩))
noncomputable def moves8_part_1921 : MoveTable := (.node moves8_part_1919 moves8_part_1920)
noncomputable def moves8_part_1922 : MoveTable := (.node moves8_part_1918 moves8_part_1921)
noncomputable def moves8_part_1923 : MoveTable := (.leaf (⟨10, 19, (8, 0, 0), ((3, 6, -22), (18, 13,
    6), (-14, 18, 3)), 0x93, 0x15843, 0,
    0x2f133f2986d93e1f56534980524b184a8abba2⟩))
noncomputable def moves8_part_1924 : MoveTable := (.leaf (⟨2, 21, (8, 0, 0), ((3, 18, 14), (-6, -13,
    18), (-22, 6, -3)), 0x6c, 0x56a1, 0, 0x1a17e257770803eb3d1537089956ab26b4a065⟩))
noncomputable def moves8_part_1925 : MoveTable := (.node moves8_part_1923 moves8_part_1924)
noncomputable def moves8_part_1926 : MoveTable := (.leaf (⟨10, 21, (8, 0, 0), ((3, 14, -18), (-6,
    18, 13), (-22, -3, -6)), 0xd2, 0x545c, 0,
    0x1a17488f063971676786a9daaa715999641523⟩))
noncomputable def moves8_part_1927 : MoveTable := (.leaf (⟨10, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
noncomputable def moves8_part_1928 : MoveTable := (.node moves8_part_1926 moves8_part_1927)
noncomputable def moves8_part_1929 : MoveTable := (.node moves8_part_1925 moves8_part_1928)
noncomputable def moves8_part_1930 : MoveTable := (.node moves8_part_1922 moves8_part_1929)
noncomputable def moves8_part_1931 : MoveTable := (.leaf (⟨3, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)),
    0xd8, 0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
noncomputable def moves8_part_1932 : MoveTable := (.leaf (⟨2, 15, (16, 0, 0),
    ((13, -6, 18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
noncomputable def moves8_part_1933 : MoveTable := (.node moves8_part_1931 moves8_part_1932)
noncomputable def moves8_part_1934 : MoveTable := (.leaf (⟨0, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
noncomputable def moves8_part_1935 : MoveTable := (.leaf (⟨5, 11, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (6, 3, -22)), 0xb1, 0x2a318, 0,
    0x2837a58b8a03d20aedd9619c035631dd3e4aaa⟩))
noncomputable def moves8_part_1936 : MoveTable := (.node moves8_part_1934 moves8_part_1935)
noncomputable def moves8_part_1937 : MoveTable := (.node moves8_part_1933 moves8_part_1936)
noncomputable def moves8_part_1938 : MoveTable := (.leaf (⟨8, 9, (16, 0, 0), ((13,
    6, 18), (-6, 22, -3), (18, 3, -14)), 0xe4, 0x58ca, 0,
    0x58835832f4eba5d13055c6cab720bf448f136⟩))
noncomputable def moves8_part_1939 : MoveTable := (.leaf (⟨7, 13, (7, 0, 0), ((-13, -18, 6), (-18,
    14, 3), (6, 3, 22)), 0xb1, 0xc4e8, 0, 0x754394d4c3820959626b11066fb31e4fed26b⟩))
noncomputable def moves8_part_1940 : MoveTable := (.node moves8_part_1938 moves8_part_1939)
noncomputable def moves8_part_1941 : MoveTable := (.leaf (⟨9, 13, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (-6, 3, 22)), 0x4e, 0xc15a, 0,
    0x75172096a9c88e344b30a17c8e6ddf205ce9d⟩))
noncomputable def moves8_part_1942 : MoveTable := (.leaf (⟨7, 15, (7, 0, 0), ((-13, 6, 18), (6, 22,
    -3), (18, -3, 14)), 0x4e, 0x429d, 0, 0x3951b841b5913be80926d52edc29e978ba3b0⟩))
noncomputable def moves8_part_1943 : MoveTable := (.node moves8_part_1941 moves8_part_1942)
noncomputable def moves8_part_1944 : MoveTable := (.node moves8_part_1940 moves8_part_1943)
noncomputable def moves8_part_1945 : MoveTable := (.node moves8_part_1937 moves8_part_1944)
noncomputable def moves8_part_1946 : MoveTable := (.node moves8_part_1930 moves8_part_1945)
noncomputable def moves8_part_1947 : MoveTable := (.leaf (⟨4, 22, (15, 0, 0), ((-3, -14, -18), (22,
    3, -6), (-6, 18, -13)),
    0xe1, 0x2a644, 0, 0x1173667a0b7cd0d78b33b7366502a2af22921⟩))
noncomputable def moves8_part_1948 : MoveTable := (.leaf (⟨3, 1, (8, 0, 0), ((3,
    22, -6), (-14, -3, -18), (18, -6, -13)), 0xe1, 0x232a8, 0,
    0x27acae32711bb852aa374f7024b64044fe0f0c⟩))
noncomputable def moves8_part_1949 : MoveTable := (.node moves8_part_1947 moves8_part_1948)
noncomputable def moves8_part_1950 : MoveTable := (.leaf (⟨11, 6, (8, 0, 0), ((3, 6, 22),
    (14, -18, 3), (-18, -13, 6)), 0x63, 0x20a99, 0, 0x1956ac94b49d12f7787a349c88d018547bf260⟩))
noncomputable def moves8_part_1951 : MoveTable := (.leaf (⟨8, 7, (8, 0, 0), ((3, 18, -14), (22, -6,
    -3), (6, 13, 18)), 0x9c, 0x22343, 0,
    0x6fd36b0ecc49c1794c82565b3688dcce20547⟩))
noncomputable def moves8_part_1952 : MoveTable := (.node moves8_part_1950 moves8_part_1951)
noncomputable def moves8_part_1953 : MoveTable := (.node moves8_part_1949 moves8_part_1952)
noncomputable def moves8_part_1954 : MoveTable := (.leaf (⟨6, 0, (8, 0, 0), ((3, -18,
    14), (-22, -6, -3), (-6, 13, 18)), 0xc9, 0x210ea, 0,
    0x103059d7ea55cb476df1578a70e3d2644144b⟩))
noncomputable def moves8_part_1955 : MoveTable := (.leaf (⟨4, 5, (8, 0, 0), ((3, -6, -22), (18, -13,
    6), (14, 18, -3)), 0x6c, 0x21685, 0, 0x2166ca3ac20ee2e56cddfa6224629a8150bf94⟩))
noncomputable def moves8_part_1956 : MoveTable := (.node moves8_part_1954 moves8_part_1955)
noncomputable def moves8_part_1957 : MoveTable := (.leaf (⟨10, 6, (15, 0, 0), ((-3, 22, -6), (-14,
    3, 18), (18, 6, 13)), 0xb4, 0x2074a, 0,
    0x195a49716b896c23a92eb6f80447ca8c39dc1c⟩))
noncomputable def moves8_part_1958 : MoveTable := (.leaf (⟨4, 7, (15, 0, 0), ((-3, 14, 18), (-22, 3,
    -6), (-6, -18, 13)), 0xe1, 0x22ac8, 0, 0x6fed45a4b670cf258b14148eccb732e809c8a⟩))
noncomputable def moves8_part_1959 : MoveTable := (.node moves8_part_1957 moves8_part_1958)
noncomputable def moves8_part_1960 : MoveTable := (.node moves8_part_1956 moves8_part_1959)
noncomputable def moves8_part_1961 : MoveTable := (.node moves8_part_1953 moves8_part_1960)
noncomputable def moves8_part_1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1964 : MoveTable := (.node moves8_part_1962 moves8_part_1963)
noncomputable def moves8_part_1965 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1967 : MoveTable := (.node moves8_part_1965 moves8_part_1966)
noncomputable def moves8_part_1968 : MoveTable := (.node moves8_part_1964 moves8_part_1967)
noncomputable def moves8_part_1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1971 : MoveTable := (.node moves8_part_1969 moves8_part_1970)
noncomputable def moves8_part_1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_1974 : MoveTable := (.node moves8_part_1972 moves8_part_1973)
noncomputable def moves8_part_1975 : MoveTable := (.node moves8_part_1971 moves8_part_1974)
noncomputable def moves8_part_1976 : MoveTable := (.node moves8_part_1968 moves8_part_1975)
noncomputable def moves8_part_1977 : MoveTable := (.node moves8_part_1961 moves8_part_1976)
noncomputable def moves8_part_1978 : MoveTable := (.node moves8_part_1946 moves8_part_1977)
noncomputable def moves8_part_1979 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
noncomputable def moves8_part_1980 : MoveTable := (.leaf (⟨11, 3, (11, 0, 0),
    ((-21, 0, -20), (20, 0, -21), (0, 29, 0)), 0x63, 0x254c1, 0x405a3a3130892c591e60bbaab508cf,
    0⟩))
noncomputable def moves8_part_1981 : MoveTable := (.node moves8_part_1979 moves8_part_1980)
noncomputable def moves8_part_1982 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0), ((21, 0, -20), (-20, 0,
    -21), (0, 29, 0)), 0xc9,
    0x2521a, 0x825941b4282d89104cf27984a5d5d7, 0⟩))
noncomputable def moves8_part_1983 : MoveTable := (.leaf (⟨5, 1, (18, 0, 0), ((21, -20, 0), (0,
    0, 29), (20, 21, 0)), 0x87, 0x2c419, 0xb2282639418dc83ac8067c12b2cced, 0⟩))
noncomputable def moves8_part_1984 : MoveTable := (.node moves8_part_1982 moves8_part_1983)
noncomputable def moves8_part_1985 : MoveTable := (.node moves8_part_1981 moves8_part_1984)
noncomputable def moves8_part_1986 : MoveTable := (.leaf (⟨2, 5, (10, 0, 0), ((3, 24, 16), (24, -11,
    12), (-16, -12, 21)), 0x39, 0x1754,
    0x156015ccc7744afa5d4940c9603592, 0⟩))
noncomputable def moves8_part_1987 : MoveTable := (.leaf (⟨7, 5, (19, 0, 0), ((-3, -24, 16), (-24,
    11,
    12), (16, 12, 21)), 0xc6, 0x86ac, 0x6480d25903526972bdd131d7380455, 0⟩))
noncomputable def moves8_part_1988 : MoveTable := (.node moves8_part_1986 moves8_part_1987)
noncomputable def moves8_part_1989 : MoveTable := (.leaf (⟨7,
    6, (19, 0, 0), ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0,
    0x656c07288744d776c82f8087129934, 0⟩))
noncomputable def moves8_part_1990 : MoveTable := (.leaf (⟨5, 10, (10, 0, 0), ((3, 16, -24), (-24,
    -12,
    -11), (16, -21, -12)), 0x78, 0x1ab01, 0x45c2504a86135964cd5038deba91d1, 0⟩))
noncomputable def moves8_part_1991 : MoveTable := (.node moves8_part_1989 moves8_part_1990)
noncomputable def moves8_part_1992 : MoveTable := (.node moves8_part_1988 moves8_part_1991)
noncomputable def moves8_part_1993 : MoveTable := (.node moves8_part_1985 moves8_part_1992)
noncomputable def moves8_part_1994 : MoveTable := (.leaf (⟨3, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78,
    0x1942c, 0x808969dc2e02974330af3a2436a6b1, 0⟩))
noncomputable def moves8_part_1995 : MoveTable := (.leaf (⟨9, 6, (10, 0, 0), ((3, -16, -24),
    (16, 21, -12), (24, -12, 11)), 0x1e, 0x19115, 0x3914e05aacbae687864da24c588c50, 0⟩))
noncomputable def moves8_part_1996 : MoveTable := (.node moves8_part_1994 moves8_part_1995)
noncomputable def moves8_part_1997 : MoveTable := (.leaf (⟨8, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
noncomputable def moves8_part_1998 : MoveTable := (.leaf (⟨0, 7, (10, 0, 0), ((3, -24, -16), (16,
    -12,
    21), (-24, -11, 12)), 0x63, 0x13a21, 0xacccfa08f05dc89734a1021521c6cc, 0⟩))
noncomputable def moves8_part_1999 : MoveTable := (.node moves8_part_1997 moves8_part_1998)
noncomputable def moves8_part_2000 : MoveTable := (.node moves8_part_1996 moves8_part_1999)
noncomputable def moves8_part_2001 : MoveTable := (.leaf (⟨0, 13, (21, 0, 0), ((-11, 24, 12), (24,
    3, 16), (-12, -16, 21)), 0x8d, 0x152e0,
    0x6ce85128c795d840aed17540980d0f, 0⟩))
noncomputable def moves8_part_2002 : MoveTable := (.leaf (⟨7, 13, (8, 0, 0), ((11, -24, 12), (-24,
    -3,
    16), (12, 16, 21)), 0x27, 0x2a318, 0x43e03025d5b442b6125731c4aa15b3, 0⟩))
noncomputable def moves8_part_2003 : MoveTable := (.node moves8_part_2001 moves8_part_2002)
noncomputable def moves8_part_2004 : MoveTable := (.leaf (⟨10,
    13, (21, 0, 0), ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
noncomputable def moves8_part_2005 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((11, -12, 24), (12,
    -21,
    -16), (24, 16, -3)), 0x8d, 0x1d284, 0xc04f25d066c414916aa98d2c758eb, 0⟩))
noncomputable def moves8_part_2006 : MoveTable := (.node moves8_part_2004 moves8_part_2005)
noncomputable def moves8_part_2007 : MoveTable := (.node moves8_part_2003 moves8_part_2006)
noncomputable def moves8_part_2008 : MoveTable := (.node moves8_part_2000 moves8_part_2007)
noncomputable def moves8_part_2009 : MoveTable := (.node moves8_part_1993 moves8_part_2008)
noncomputable def moves8_part_2010 : MoveTable := (.leaf (⟨3, 14, (21, 0, 0), ((-11, -12, 24), (12,
    21, 16), (24, -16, 3)), 0x8d,
    0x58ca, 0xae03616e699ece4c8554022d7a894, 0⟩))
noncomputable def moves8_part_2011 : MoveTable := (.leaf (⟨10, 14, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16), (-24, 16, 3)), 0x27, 0x2885a, 0x251ea8b50015532b3a67b998580c2b, 0⟩))
noncomputable def moves8_part_2012 : MoveTable := (.node moves8_part_2010 moves8_part_2011)
noncomputable def moves8_part_2013 : MoveTable := (.leaf (⟨6, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (-12, 16, 21)), 0x72, 0x22629,
    0x22d919054d7400730ea9122857ced7, 0⟩))
noncomputable def moves8_part_2014 : MoveTable := (.leaf (⟨1, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x20901342ef03691ac945724f358ecc, 0⟩))
noncomputable def moves8_part_2015 : MoveTable := (.node moves8_part_2013 moves8_part_2014)
noncomputable def moves8_part_2016 : MoveTable := (.node moves8_part_2012 moves8_part_2015)
noncomputable def moves8_part_2017 : MoveTable := (.leaf (⟨7, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x4d056010cb3a8a383ae17c5b265513, 0⟩))
noncomputable def moves8_part_2018 : MoveTable := (.leaf (⟨10, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3,
    -24), (-12, -24, -11)), 0xb4, 0x14741, 0x71543591270dcc89d62c836d2a01e2, 0⟩))
noncomputable def moves8_part_2019 : MoveTable := (.node moves8_part_2017 moves8_part_2018)
noncomputable def moves8_part_2020 : MoveTable := (.leaf (⟨10, 27, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x956965b1ee33617224401c5130a8e5, 0⟩))
noncomputable def moves8_part_2021 : MoveTable := (.leaf (⟨4, 24, (11, 0, 0), ((-21, 12, -16), (-12,
    11,
    24), (16, 24, -3)), 0x39, 0x2b214, 0x218a84dcf508c0b9d04f7314d84a36, 0⟩))
noncomputable def moves8_part_2022 : MoveTable := (.node moves8_part_2020 moves8_part_2021)
noncomputable def moves8_part_2023 : MoveTable := (.node moves8_part_2019 moves8_part_2022)
noncomputable def moves8_part_2024 : MoveTable := (.node moves8_part_2016 moves8_part_2023)
noncomputable def moves8_part_2025 : MoveTable := (.leaf (⟨5, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9,
    0x298d0, 0xb128b4984050ce570617956337a1ac, 0⟩))
noncomputable def moves8_part_2026 : MoveTable := (.leaf (⟨4, 22, (18, 0, 0), ((21, 12, 16),
    (-12, -11, 24), (-16, 24, 3)), 0x39, 0x4ad1, 0x4ad0f184e028953941d1bd5b433096, 0⟩))
noncomputable def moves8_part_2027 : MoveTable := (.node moves8_part_2025 moves8_part_2026)
noncomputable def moves8_part_2028 : MoveTable := (.leaf (⟨3, 22, (18, 0, 0), ((21, 16, -12), (-12,
    24, 11), (-16, 3, -24)), 0x87, 0x466a,
    0x1a0e902c2f5166274a3033497b5594, 0⟩))
noncomputable def moves8_part_2029 : MoveTable := (.leaf (⟨9, 26, (18, 0, 0), ((21, 16, 12), (16,
    -3,
    -24), (-12, 24, -11)), 0xb4, 0x21558, 0x75eb13ccac951f681961134891a00a, 0⟩))
noncomputable def moves8_part_2030 : MoveTable := (.node moves8_part_2028 moves8_part_2029)
noncomputable def moves8_part_2031 : MoveTable := (.node moves8_part_2027 moves8_part_2030)
noncomputable def moves8_part_2032 : MoveTable := (.leaf (⟨7, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x35e41b1c7ac6d2088a6821349a977, 0⟩))
noncomputable def moves8_part_2033 : MoveTable := (.leaf (⟨6, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    -21),
    (0, 21, -20)), 0x1b, 0x2c2c2, 0x4428954eeb104c58d6566808f60cee, 0⟩))
noncomputable def moves8_part_2034 : MoveTable := (.node moves8_part_2032 moves8_part_2033)
noncomputable def moves8_part_2035 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2037 : MoveTable := (.node moves8_part_2035 moves8_part_2036)
noncomputable def moves8_part_2038 : MoveTable := (.node moves8_part_2034 moves8_part_2037)
noncomputable def moves8_part_2039 : MoveTable := (.node moves8_part_2031 moves8_part_2038)
noncomputable def moves8_part_2040 : MoveTable := (.node moves8_part_2024 moves8_part_2039)
noncomputable def moves8_part_2041 : MoveTable := (.node moves8_part_2009 moves8_part_2040)
noncomputable def moves8_part_2042 : MoveTable := (.node moves8_part_1978 moves8_part_2041)
noncomputable def moves8_part_2043 : MoveTable := (.node moves8_part_1915 moves8_part_2042)
noncomputable def moves8_part_2044 : MoveTable := (.node moves8_part_1788 moves8_part_2043)
noncomputable def moves8_part_2045 : MoveTable := (.node moves8_part_1533 moves8_part_2044)
noncomputable def moves8_part_2046 : MoveTable := (.node moves8_part_1022 moves8_part_2045)
noncomputable def moves8_part_2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (2, 2, -1)),
    0, 0x1942c, 0x228eb40d15a8f72b6af1248c9c861, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
noncomputable def moves8_part_2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305,
    0xadca492a8f1a66b885ac81c06122ce, 0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
noncomputable def moves8_part_2049 : MoveTable := (.node moves8_part_2047 moves8_part_2048)
noncomputable def moves8_part_2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x4898494c23695f552ee7401d485a26, 0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
noncomputable def moves8_part_2051 : MoveTable := (.leaf (⟨8, 1,
    (1, 0, 0), ((1, 2, 2), (-2, -1, 2), (2, -2, 1)), 0, 0x2959, 0xb06f16cd6780128649c2312b478d45,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
noncomputable def moves8_part_2052 : MoveTable := (.node moves8_part_2050 moves8_part_2051)
noncomputable def moves8_part_2053 : MoveTable := (.node moves8_part_2049 moves8_part_2052)
noncomputable def moves8_part_2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2056 : MoveTable := (.node moves8_part_2054 moves8_part_2055)
noncomputable def moves8_part_2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2059 : MoveTable := (.node moves8_part_2057 moves8_part_2058)
noncomputable def moves8_part_2060 : MoveTable := (.node moves8_part_2056 moves8_part_2059)
noncomputable def moves8_part_2061 : MoveTable := (.node moves8_part_2053 moves8_part_2060)
noncomputable def moves8_part_2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2064 : MoveTable := (.node moves8_part_2062 moves8_part_2063)
noncomputable def moves8_part_2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2067 : MoveTable := (.node moves8_part_2065 moves8_part_2066)
noncomputable def moves8_part_2068 : MoveTable := (.node moves8_part_2064 moves8_part_2067)
noncomputable def moves8_part_2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2071 : MoveTable := (.node moves8_part_2069 moves8_part_2070)
noncomputable def moves8_part_2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_2074 : MoveTable := (.node moves8_part_2072 moves8_part_2073)
noncomputable def moves8_part_2075 : MoveTable := (.node moves8_part_2071 moves8_part_2074)
noncomputable def moves8_part_2076 : MoveTable := (.node moves8_part_2068 moves8_part_2075)
noncomputable def moves8_part_2077 : MoveTable := (.node moves8_part_2061 moves8_part_2076)
noncomputable def moves8_part_2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2080 : MoveTable := (.node moves8_part_2078 moves8_part_2079)
noncomputable def moves8_part_2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2083 : MoveTable := (.node moves8_part_2081 moves8_part_2082)
noncomputable def moves8_part_2084 : MoveTable := (.node moves8_part_2080 moves8_part_2083)
noncomputable def moves8_part_2085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2087 : MoveTable := (.node moves8_part_2085 moves8_part_2086)
noncomputable def moves8_part_2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2090 : MoveTable := (.node moves8_part_2088 moves8_part_2089)
noncomputable def moves8_part_2091 : MoveTable := (.node moves8_part_2087 moves8_part_2090)
noncomputable def moves8_part_2092 : MoveTable := (.node moves8_part_2084 moves8_part_2091)
noncomputable def moves8_part_2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2095 : MoveTable := (.node moves8_part_2093 moves8_part_2094)
noncomputable def moves8_part_2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2098 : MoveTable := (.node moves8_part_2096 moves8_part_2097)
noncomputable def moves8_part_2099 : MoveTable := (.node moves8_part_2095 moves8_part_2098)
noncomputable def moves8_part_2100 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2102 : MoveTable := (.node moves8_part_2100 moves8_part_2101)
noncomputable def moves8_part_2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2105 : MoveTable := (.node moves8_part_2103 moves8_part_2104)
noncomputable def moves8_part_2106 : MoveTable := (.node moves8_part_2102 moves8_part_2105)
noncomputable def moves8_part_2107 : MoveTable := (.node moves8_part_2099 moves8_part_2106)
noncomputable def moves8_part_2108 : MoveTable := (.node moves8_part_2092 moves8_part_2107)
noncomputable def moves8_part_2109 : MoveTable := (.node moves8_part_2077 moves8_part_2108)
noncomputable def moves8_part_2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, -4, 0), (4,
    -3, 0), (0, 0, 5)), 0x1e, 0, 0xb088d3a60a0cdc3456e53322f92c14,
    0x85ad35b5aad773d8d31c22ef211427381ca60⟩))
noncomputable def moves8_part_2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0),
    (4, 0, -3)), 0x93, 0, 0x4b6ee216d20c66a041e243166a5467,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
noncomputable def moves8_part_2112 : MoveTable := (.node moves8_part_2110 moves8_part_2111)
noncomputable def moves8_part_2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0,
    -5, 0), (-4, 0, -3)), 0x39, 0, 0xac4436c1ca4d2c62b2e7012530a1eb,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
noncomputable def moves8_part_2114 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
noncomputable def moves8_part_2115 : MoveTable := (.node moves8_part_2113 moves8_part_2114)
noncomputable def moves8_part_2116 : MoveTable := (.node moves8_part_2112 moves8_part_2115)
noncomputable def moves8_part_2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x821349a97773d8d8cab628ce130082,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
noncomputable def moves8_part_2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x1942701844946d57b9ac4428954eeb,
    0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
noncomputable def moves8_part_2119 : MoveTable := (.node moves8_part_2117 moves8_part_2118)
noncomputable def moves8_part_2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_2122 : MoveTable := (.node moves8_part_2120 moves8_part_2121)
noncomputable def moves8_part_2123 : MoveTable := (.node moves8_part_2119 moves8_part_2122)
noncomputable def moves8_part_2124 : MoveTable := (.node moves8_part_2116 moves8_part_2123)
noncomputable def moves8_part_2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2127 : MoveTable := (.node moves8_part_2125 moves8_part_2126)
noncomputable def moves8_part_2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2129 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2130 : MoveTable := (.node moves8_part_2128 moves8_part_2129)
noncomputable def moves8_part_2131 : MoveTable := (.node moves8_part_2127 moves8_part_2130)
noncomputable def moves8_part_2132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2134 : MoveTable := (.node moves8_part_2132 moves8_part_2133)
noncomputable def moves8_part_2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2137 : MoveTable := (.node moves8_part_2135 moves8_part_2136)
noncomputable def moves8_part_2138 : MoveTable := (.node moves8_part_2134 moves8_part_2137)
noncomputable def moves8_part_2139 : MoveTable := (.node moves8_part_2131 moves8_part_2138)
noncomputable def moves8_part_2140 : MoveTable := (.node moves8_part_2124 moves8_part_2139)
noncomputable def moves8_part_2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_2143 : MoveTable := (.node moves8_part_2141 moves8_part_2142)
noncomputable def moves8_part_2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2146 : MoveTable := (.node moves8_part_2144 moves8_part_2145)
noncomputable def moves8_part_2147 : MoveTable := (.node moves8_part_2143 moves8_part_2146)
noncomputable def moves8_part_2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2149 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2150 : MoveTable := (.node moves8_part_2148 moves8_part_2149)
noncomputable def moves8_part_2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2153 : MoveTable := (.node moves8_part_2151 moves8_part_2152)
noncomputable def moves8_part_2154 : MoveTable := (.node moves8_part_2150 moves8_part_2153)
noncomputable def moves8_part_2155 : MoveTable := (.node moves8_part_2147 moves8_part_2154)
noncomputable def moves8_part_2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2158 : MoveTable := (.node moves8_part_2156 moves8_part_2157)
noncomputable def moves8_part_2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2161 : MoveTable := (.node moves8_part_2159 moves8_part_2160)
noncomputable def moves8_part_2162 : MoveTable := (.node moves8_part_2158 moves8_part_2161)
noncomputable def moves8_part_2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2164 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2165 : MoveTable := (.node moves8_part_2163 moves8_part_2164)
noncomputable def moves8_part_2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2168 : MoveTable := (.node moves8_part_2166 moves8_part_2167)
noncomputable def moves8_part_2169 : MoveTable := (.node moves8_part_2165 moves8_part_2168)
noncomputable def moves8_part_2170 : MoveTable := (.node moves8_part_2162 moves8_part_2169)
noncomputable def moves8_part_2171 : MoveTable := (.node moves8_part_2155 moves8_part_2170)
noncomputable def moves8_part_2172 : MoveTable := (.node moves8_part_2140 moves8_part_2171)
noncomputable def moves8_part_2173 : MoveTable := (.node moves8_part_2109 moves8_part_2172)
noncomputable def moves8_part_2174 : MoveTable := (.leaf (⟨3, 5, (15,
    0, 0), ((-3, 22, 6), (-18, -6, 13), (-14, 3, -18)), 0x78, 0xc4e8, 0,
    0x2d08e1a793b485ecbdc99971cc804d44a7869c⟩))
noncomputable def moves8_part_2175 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
noncomputable def moves8_part_2176 : MoveTable := (.node moves8_part_2174 moves8_part_2175)
noncomputable def moves8_part_2177 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
noncomputable def moves8_part_2178 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, -6, 22), (14, 18,
    3), (18, -13, -6)), 0x63, 0x545c, 0, 0x28d7c2f32d58ada1c9d649c598623c70107656⟩))
noncomputable def moves8_part_2179 : MoveTable := (.node moves8_part_2177 moves8_part_2178)
noncomputable def moves8_part_2180 : MoveTable := (.node moves8_part_2176 moves8_part_2179)
noncomputable def moves8_part_2181 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, 6, -22), (14, -18,
    -3), (-18, -13, -6)), 0x9c, 0x4ad1,
    0, 0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
noncomputable def moves8_part_2182 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3, 18, 14), (22,
    -6, 3), (-6, -13, 18)), 0x36, 0xd423, 0, 0x1c366e3497101266bd062f36a93ab41e72ac46⟩))
noncomputable def moves8_part_2183 : MoveTable := (.node moves8_part_2181 moves8_part_2182)
noncomputable def moves8_part_2184 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, -14, 18), (22,
    3, 6), (6, -18, -13)), 0xe1, 0xc615, 0,
    0x20063cd20d7ba1ef2a6dedcc1e33491d42a162⟩))
noncomputable def moves8_part_2185 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, 22, 6), (18, -6,
    13), (-14, -3, 18)), 0x78, 0x15119, 0, 0x2f14edf333330b34f8e134a5868801643ed44e⟩))
noncomputable def moves8_part_2186 : MoveTable := (.node moves8_part_2184 moves8_part_2185)
noncomputable def moves8_part_2187 : MoveTable := (.node moves8_part_2183 moves8_part_2186)
noncomputable def moves8_part_2188 : MoveTable := (.node moves8_part_2180 moves8_part_2187)
noncomputable def moves8_part_2189 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72,
    0x2046b, 0, 0x321e0d4c3448da48f67d40974cabde05a45e1d⟩))
noncomputable def moves8_part_2190 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13, -6,
    18), (6, 22, 3), (18, -3, -14)), 0xe4, 0x2340d, 0,
    0x2c24957c901d38207b33759a2831ab2e4c74ef⟩))
noncomputable def moves8_part_2191 : MoveTable := (.node moves8_part_2189 moves8_part_2190)
noncomputable def moves8_part_2192 : MoveTable := (.leaf (⟨4, 10, (16, 0, 0), ((13, 6, -18),
    (6, -22, -3), (-18, -3, -14)), 0x4e, 0x2b881, 0, 0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
noncomputable def moves8_part_2193 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, -18, -6), (6, 3,
    -22), (-18, 14, -3)), 0xd8, 0x28711, 0,
    0x302616076ac7d4028eb9a75d873a5124fe46c9⟩))
noncomputable def moves8_part_2194 : MoveTable := (.node moves8_part_2192 moves8_part_2193)
noncomputable def moves8_part_2195 : MoveTable := (.node moves8_part_2191 moves8_part_2194)
noncomputable def moves8_part_2196 : MoveTable := (.leaf (⟨7, 12, (16, 0, 0), ((13,
    6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0,
    0x5674e405f125d64cd1ee08b92ac0c68a7f4f8⟩))
noncomputable def moves8_part_2197 : MoveTable := (.leaf (⟨10, 15, (7, 0, 0), ((-13, -18, 6), (6, 3,
    22), (18, -14, -3)), 0x27, 0x466a, 0, 0x39234d153383025f53da9216b782add3ede08⟩))
noncomputable def moves8_part_2198 : MoveTable := (.node moves8_part_2196 moves8_part_2197)
noncomputable def moves8_part_2199 : MoveTable := (.leaf (⟨3, 9, (7, 0, 0), ((-13, 18, -6), (6, -3,
    -22), (-18, -14, -3)), 0x8d, 0x5313, 0,
    0x581f5ab81d859d6e6a390093d44ceb614c6dc⟩))
noncomputable def moves8_part_2200 : MoveTable := (.leaf (⟨4, 10, (16, 0, 0), ((13, -6, -18), (6,
    22,
    -3), (-18, 3, -14)), 0xe4, 0x1d284, 0, 0x37223aa04e4f4c74361f1b5d6026d0b6c9b8e⟩))
noncomputable def moves8_part_2201 : MoveTable := (.node moves8_part_2199 moves8_part_2200)
noncomputable def moves8_part_2202 : MoveTable := (.node moves8_part_2198 moves8_part_2201)
noncomputable def moves8_part_2203 : MoveTable := (.node moves8_part_2195 moves8_part_2202)
noncomputable def moves8_part_2204 : MoveTable := (.node moves8_part_2188 moves8_part_2203)
noncomputable def moves8_part_2205 : MoveTable := (.leaf (⟨9, 18, (15, 0, 0), ((-3, -14, -18), (-6,
    18, -13), (-22, -3,
    6)), 0x87, 0x2b214, 0, 0x526c60bb8f1cb0514abfbb2e9cc4933339940⟩))
noncomputable def moves8_part_2206 : MoveTable := (.leaf (⟨3, 5, (15, 0, 0),
    ((-3, -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0,
    0x216d224e69e3865f262f57b1293520073e068f⟩))
noncomputable def moves8_part_2207 : MoveTable := (.node moves8_part_2205 moves8_part_2206)
noncomputable def moves8_part_2208 : MoveTable := (.leaf (⟨3, 16, (8, 0, 0), ((3, 6, 22),
    (14, -18, 3), (18, 13, -6)), 0x36, 0x2885a, 0, 0x1b4628b5bcdf02735972768c04f118966b7640⟩))
noncomputable def moves8_part_2209 : MoveTable := (.leaf (⟨0, 7, (15, 0, 0), ((-3, -18, 14), (-22,
    6, 3), (-6, -13, -18)), 0x9c, 0x22343, 0,
    0x6fd36b0ecc49c1794c82565b3688dcce20547⟩))
noncomputable def moves8_part_2210 : MoveTable := (.node moves8_part_2208 moves8_part_2209)
noncomputable def moves8_part_2211 : MoveTable := (.node moves8_part_2207 moves8_part_2210)
noncomputable def moves8_part_2212 : MoveTable := (.leaf (⟨4, 17, (8, 0, 0), ((3,
    -18, 14), (22, 6, 3), (-6, 13, 18)), 0x63, 0x29622, 0,
    0x6e4065c8d19bbcc18af49979ed04e9aa32c45⟩))
noncomputable def moves8_part_2213 : MoveTable := (.leaf (⟨2, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5, 0, 0x1958ba56a116d4e90fc6fa53a8238185904f97⟩))
noncomputable def moves8_part_2214 : MoveTable := (.node moves8_part_2212 moves8_part_2213)
noncomputable def moves8_part_2215 : MoveTable := (.leaf (⟨7, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0,
    0x237cc0cc7cd3bd2b843e2cd90c05a21617545d⟩))
noncomputable def moves8_part_2216 : MoveTable := (.leaf (⟨10, 0, (15, 0, 0), ((-3, 14, 18), (22,
    -3, 6), (6, 18, -13)), 0x1e, 0x21a13, 0, 0x10ee8353498fb71b7ca87b751248cf0712165⟩))
noncomputable def moves8_part_2217 : MoveTable := (.node moves8_part_2215 moves8_part_2216)
noncomputable def moves8_part_2218 : MoveTable := (.node moves8_part_2214 moves8_part_2217)
noncomputable def moves8_part_2219 : MoveTable := (.node moves8_part_2211 moves8_part_2218)
noncomputable def moves8_part_2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2222 : MoveTable := (.node moves8_part_2220 moves8_part_2221)
noncomputable def moves8_part_2223 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2224 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2225 : MoveTable := (.node moves8_part_2223 moves8_part_2224)
noncomputable def moves8_part_2226 : MoveTable := (.node moves8_part_2222 moves8_part_2225)
noncomputable def moves8_part_2227 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2229 : MoveTable := (.node moves8_part_2227 moves8_part_2228)
noncomputable def moves8_part_2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2232 : MoveTable := (.node moves8_part_2230 moves8_part_2231)
noncomputable def moves8_part_2233 : MoveTable := (.node moves8_part_2229 moves8_part_2232)
noncomputable def moves8_part_2234 : MoveTable := (.node moves8_part_2226 moves8_part_2233)
noncomputable def moves8_part_2235 : MoveTable := (.node moves8_part_2219 moves8_part_2234)
noncomputable def moves8_part_2236 : MoveTable := (.node moves8_part_2204 moves8_part_2235)
noncomputable def moves8_part_2237 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, 20, 0), (20, -21,
    0), (0,
    0, 29)), 0xb4, 0x2c053, 0x2a18d0c1323829510e36792e652e6e, 0⟩))
noncomputable def moves8_part_2238 : MoveTable := (.leaf (⟨6, 1, (18, 0, 0),
    ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x495e783573a8246892e3a32ca4044e,
    0⟩))
noncomputable def moves8_part_2239 : MoveTable := (.node moves8_part_2237 moves8_part_2238)
noncomputable def moves8_part_2240 : MoveTable := (.leaf (⟨2, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
noncomputable def moves8_part_2241 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, -20, 0), (20,
    21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x23cd75a9d318ad101eb4415ac80649, 0⟩))
noncomputable def moves8_part_2242 : MoveTable := (.node moves8_part_2240 moves8_part_2241)
noncomputable def moves8_part_2243 : MoveTable := (.node moves8_part_2239 moves8_part_2242)
noncomputable def moves8_part_2244 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x2cae6450206d84c9c12a590713b9f5, 0⟩))
noncomputable def moves8_part_2245 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, 24, -16), (-24,
    11,
    12), (-16, -12, -21)), 0x6c, 0xb0a5, 0x48e28a9db27b0a6a2960bd9c20c264, 0⟩))
noncomputable def moves8_part_2246 : MoveTable := (.node moves8_part_2244 moves8_part_2245)
noncomputable def moves8_part_2247 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, -16, -24), (-24,
    -12, 11), (16, -21, 12)), 0x2d, 0x8ae2,
    0x6da43620044dd547c4ae984f530970, 0⟩))
noncomputable def moves8_part_2248 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, -16, 24), (-24,
    -12,
    -11), (-16, 21, 12)), 0xd2, 0x2959, 0x69a1488cb79a127609e1b494e25560, 0⟩))
noncomputable def moves8_part_2249 : MoveTable := (.node moves8_part_2247 moves8_part_2248)
noncomputable def moves8_part_2250 : MoveTable := (.node moves8_part_2246 moves8_part_2249)
noncomputable def moves8_part_2251 : MoveTable := (.node moves8_part_2243 moves8_part_2250)
noncomputable def moves8_part_2252 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0xcea711a0b8bdc5ba68ab347243080, 0⟩))
noncomputable def moves8_part_2253 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, 16, 24), (-24,
    12,
    -11), (-16, -21, 12)), 0x2d, 0x1035c, 0x959caa900b1302f44ce9336901c6e5, 0⟩))
noncomputable def moves8_part_2254 : MoveTable := (.node moves8_part_2252 moves8_part_2253)
noncomputable def moves8_part_2255 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
noncomputable def moves8_part_2256 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11,
    12), (-16, 12, -21)), 0xc6, 0x19aa0, 0xb5c4e804935500b63cc51a5113d64d, 0⟩))
noncomputable def moves8_part_2257 : MoveTable := (.node moves8_part_2255 moves8_part_2256)
noncomputable def moves8_part_2258 : MoveTable := (.node moves8_part_2254 moves8_part_2257)
noncomputable def moves8_part_2259 : MoveTable := (.leaf (⟨3, 15, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x518378367501511a3c6449e4e1598b, 0⟩))
noncomputable def moves8_part_2260 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, 24, -12), (-12,
    -16,
    -21), (24, 3, -16)), 0x1b, 0x23151, 0x7a0b1ab54020e6c5d8e2a4aee34121, 0⟩))
noncomputable def moves8_part_2261 : MoveTable := (.node moves8_part_2259 moves8_part_2260)
noncomputable def moves8_part_2262 : MoveTable := (.leaf (⟨5,
    13, (8, 0, 0), ((11, -12, -24), (-24, -16, -3), (12, -21, 16)), 0xb1, 0x2a644,
    0x1a5f543a008aec125d92514f333454, 0⟩))
noncomputable def moves8_part_2263 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, 12, -24), (24,
    16,
    -3), (12, -21, -16)), 0xb1, 0xc615, 0xa0a0b895935124105ced359c848eaf, 0⟩))
noncomputable def moves8_part_2264 : MoveTable := (.node moves8_part_2262 moves8_part_2263)
noncomputable def moves8_part_2265 : MoveTable := (.node moves8_part_2261 moves8_part_2264)
noncomputable def moves8_part_2266 : MoveTable := (.node moves8_part_2258 moves8_part_2265)
noncomputable def moves8_part_2267 : MoveTable := (.node moves8_part_2251 moves8_part_2266)
noncomputable def moves8_part_2268 : MoveTable := (.leaf (⟨5, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b,
    0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
noncomputable def moves8_part_2269 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, -12, -24),
    (24, -16, -3), (12, 21, -16)), 0x1b, 0x21a13, 0xb190e1a5f5b81a722832151702c66c, 0⟩))
noncomputable def moves8_part_2270 : MoveTable := (.node moves8_part_2268 moves8_part_2269)
noncomputable def moves8_part_2271 : MoveTable := (.leaf (⟨3, 15, (8, 0, 0), ((11, 24, -12), (-12,
    16, 21), (24, -3, 16)), 0x1b, 0x2046b,
    0x3a5d2b096c7d0832822832ae16c2b3, 0⟩))
noncomputable def moves8_part_2272 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (24, -3, -16)), 0xb1, 0x1c350, 0x951d781829b2c471919343e256d40a, 0⟩))
noncomputable def moves8_part_2273 : MoveTable := (.node moves8_part_2271 moves8_part_2272)
noncomputable def moves8_part_2274 : MoveTable := (.node moves8_part_2270 moves8_part_2273)
noncomputable def moves8_part_2275 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, -16, -12), (-12,
    -24, 11), (16, 3, 24)), 0x2d, 0x282a3,
    0x5c0321804a220c79b285755f16d937, 0⟩))
noncomputable def moves8_part_2276 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x61907501642d049bdaad9be5180dc1, 0⟩))
noncomputable def moves8_part_2277 : MoveTable := (.node moves8_part_2275 moves8_part_2276)
noncomputable def moves8_part_2278 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x190a77254bba026ab271901a283ed4, 0⟩))
noncomputable def moves8_part_2279 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11,
    -24), (-16, -24, 3)), 0xc6, 0x284cc, 0x1844b54012310e8a4cac6bd2ebd6d1, 0⟩))
noncomputable def moves8_part_2280 : MoveTable := (.node moves8_part_2278 moves8_part_2279)
noncomputable def moves8_part_2281 : MoveTable := (.node moves8_part_2277 moves8_part_2280)
noncomputable def moves8_part_2282 : MoveTable := (.node moves8_part_2274 moves8_part_2281)
noncomputable def moves8_part_2283 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (-12, -11, -24)), 0x9c,
    0x22ac8, 0x484d7c2966563345cc120ce54b96a, 0⟩))
noncomputable def moves8_part_2284 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, -12, -16),
    (12, 11, -24), (-16, 24, 3)), 0x6c, 0x58ca, 0x7b5c9ade369d1852190708d6282a40, 0⟩))
noncomputable def moves8_part_2285 : MoveTable := (.node moves8_part_2283 moves8_part_2284)
noncomputable def moves8_part_2286 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, 16, -12), (-12,
    24, 11), (16, -3, 24)), 0xd2, 0x56a1,
    0xaba2fb36e964cb4410e682e4100d42, 0⟩))
noncomputable def moves8_part_2287 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, -16, -12),
    (-12, 24,
    -11), (-16, 3, 24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
noncomputable def moves8_part_2288 : MoveTable := (.node moves8_part_2286 moves8_part_2287)
noncomputable def moves8_part_2289 : MoveTable := (.node moves8_part_2285 moves8_part_2288)
noncomputable def moves8_part_2290 : MoveTable := (.leaf (⟨9, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)), 0x4e, 0x2521a,
    0x3b98323da095a3531441bad53a2510, 0⟩))
noncomputable def moves8_part_2291 : MoveTable := (.leaf (⟨9, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, -21, 20)), 0xe4, 0x2c419, 0x5de6a4d20829822b4ab171c6c7900d, 0⟩))
noncomputable def moves8_part_2292 : MoveTable := (.node moves8_part_2290 moves8_part_2291)
noncomputable def moves8_part_2293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2295 : MoveTable := (.node moves8_part_2293 moves8_part_2294)
noncomputable def moves8_part_2296 : MoveTable := (.node moves8_part_2292 moves8_part_2295)
noncomputable def moves8_part_2297 : MoveTable := (.node moves8_part_2289 moves8_part_2296)
noncomputable def moves8_part_2298 : MoveTable := (.node moves8_part_2282 moves8_part_2297)
noncomputable def moves8_part_2299 : MoveTable := (.node moves8_part_2267 moves8_part_2298)
noncomputable def moves8_part_2300 : MoveTable := (.node moves8_part_2236 moves8_part_2299)
noncomputable def moves8_part_2301 : MoveTable := (.node moves8_part_2173 moves8_part_2300)
noncomputable def moves8_part_2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0, 0x1942c,
    0x228eb40d15a8f72b6af1248c9c861, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
noncomputable def moves8_part_2303 : MoveTable := (.leaf (⟨4, 3,
    (1, 0, 0), ((1, -2, 2), (2, -1, -2), (2, 2, 1)), 0, 0x13305, 0xadca492a8f1a66b885ac81c06122ce,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
noncomputable def moves8_part_2304 : MoveTable := (.node moves8_part_2302 moves8_part_2303)
noncomputable def moves8_part_2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x4898494c23695f552ee7401d485a26,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
noncomputable def moves8_part_2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x916957dd4498d696c581102d071d06,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_2307 : MoveTable := (.node moves8_part_2305 moves8_part_2306)
noncomputable def moves8_part_2308 : MoveTable := (.node moves8_part_2304 moves8_part_2307)
noncomputable def moves8_part_2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2311 : MoveTable := (.node moves8_part_2309 moves8_part_2310)
noncomputable def moves8_part_2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2314 : MoveTable := (.node moves8_part_2312 moves8_part_2313)
noncomputable def moves8_part_2315 : MoveTable := (.node moves8_part_2311 moves8_part_2314)
noncomputable def moves8_part_2316 : MoveTable := (.node moves8_part_2308 moves8_part_2315)
noncomputable def moves8_part_2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2319 : MoveTable := (.node moves8_part_2317 moves8_part_2318)
noncomputable def moves8_part_2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2322 : MoveTable := (.node moves8_part_2320 moves8_part_2321)
noncomputable def moves8_part_2323 : MoveTable := (.node moves8_part_2319 moves8_part_2322)
noncomputable def moves8_part_2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2326 : MoveTable := (.node moves8_part_2324 moves8_part_2325)
noncomputable def moves8_part_2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_2329 : MoveTable := (.node moves8_part_2327 moves8_part_2328)
noncomputable def moves8_part_2330 : MoveTable := (.node moves8_part_2326 moves8_part_2329)
noncomputable def moves8_part_2331 : MoveTable := (.node moves8_part_2323 moves8_part_2330)
noncomputable def moves8_part_2332 : MoveTable := (.node moves8_part_2316 moves8_part_2331)
noncomputable def moves8_part_2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2335 : MoveTable := (.node moves8_part_2333 moves8_part_2334)
noncomputable def moves8_part_2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2338 : MoveTable := (.node moves8_part_2336 moves8_part_2337)
noncomputable def moves8_part_2339 : MoveTable := (.node moves8_part_2335 moves8_part_2338)
noncomputable def moves8_part_2340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2342 : MoveTable := (.node moves8_part_2340 moves8_part_2341)
noncomputable def moves8_part_2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2345 : MoveTable := (.node moves8_part_2343 moves8_part_2344)
noncomputable def moves8_part_2346 : MoveTable := (.node moves8_part_2342 moves8_part_2345)
noncomputable def moves8_part_2347 : MoveTable := (.node moves8_part_2339 moves8_part_2346)
noncomputable def moves8_part_2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2350 : MoveTable := (.node moves8_part_2348 moves8_part_2349)
noncomputable def moves8_part_2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2353 : MoveTable := (.node moves8_part_2351 moves8_part_2352)
noncomputable def moves8_part_2354 : MoveTable := (.node moves8_part_2350 moves8_part_2353)
noncomputable def moves8_part_2355 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2357 : MoveTable := (.node moves8_part_2355 moves8_part_2356)
noncomputable def moves8_part_2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2360 : MoveTable := (.node moves8_part_2358 moves8_part_2359)
noncomputable def moves8_part_2361 : MoveTable := (.node moves8_part_2357 moves8_part_2360)
noncomputable def moves8_part_2362 : MoveTable := (.node moves8_part_2354 moves8_part_2361)
noncomputable def moves8_part_2363 : MoveTable := (.node moves8_part_2347 moves8_part_2362)
noncomputable def moves8_part_2364 : MoveTable := (.node moves8_part_2332 moves8_part_2363)
noncomputable def moves8_part_2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0xa98ec1a28b141e0546612ba4db2497,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
noncomputable def moves8_part_2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)), 0xc6, 0, 0x7ac2894c04b9cacb1934729b010eb1,
    0xe9c1afbcd6c88ae63681e592b94ee9848044e⟩))
noncomputable def moves8_part_2367 : MoveTable := (.node moves8_part_2365 moves8_part_2366)
noncomputable def moves8_part_2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4,
    0, -3), (0, 5, 0)), 0x9c, 0, 0x8c8c0651eb45ea50ba6321ed0129a9,
    0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
noncomputable def moves8_part_2369 : MoveTable := (.leaf (⟨10, 1, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x87, 0, 0x689d554603b24d4b94ec0c9e059113,
    0x127aed06b633700cab7c5b3d508a64bbc13a01⟩))
noncomputable def moves8_part_2370 : MoveTable := (.node moves8_part_2368 moves8_part_2369)
noncomputable def moves8_part_2371 : MoveTable := (.node moves8_part_2367 moves8_part_2370)
noncomputable def moves8_part_2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x821349a97773d8d8cab628ce130082,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
noncomputable def moves8_part_2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0xacef1b429221c034a16a7184f6142d,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
noncomputable def moves8_part_2374 : MoveTable := (.node moves8_part_2372 moves8_part_2373)
noncomputable def moves8_part_2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_2377 : MoveTable := (.node moves8_part_2375 moves8_part_2376)
noncomputable def moves8_part_2378 : MoveTable := (.node moves8_part_2374 moves8_part_2377)
noncomputable def moves8_part_2379 : MoveTable := (.node moves8_part_2371 moves8_part_2378)
noncomputable def moves8_part_2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2382 : MoveTable := (.node moves8_part_2380 moves8_part_2381)
noncomputable def moves8_part_2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2384 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2385 : MoveTable := (.node moves8_part_2383 moves8_part_2384)
noncomputable def moves8_part_2386 : MoveTable := (.node moves8_part_2382 moves8_part_2385)
noncomputable def moves8_part_2387 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2389 : MoveTable := (.node moves8_part_2387 moves8_part_2388)
noncomputable def moves8_part_2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2392 : MoveTable := (.node moves8_part_2390 moves8_part_2391)
noncomputable def moves8_part_2393 : MoveTable := (.node moves8_part_2389 moves8_part_2392)
noncomputable def moves8_part_2394 : MoveTable := (.node moves8_part_2386 moves8_part_2393)
noncomputable def moves8_part_2395 : MoveTable := (.node moves8_part_2379 moves8_part_2394)
noncomputable def moves8_part_2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_2398 : MoveTable := (.node moves8_part_2396 moves8_part_2397)
noncomputable def moves8_part_2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2401 : MoveTable := (.node moves8_part_2399 moves8_part_2400)
noncomputable def moves8_part_2402 : MoveTable := (.node moves8_part_2398 moves8_part_2401)
noncomputable def moves8_part_2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2404 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2405 : MoveTable := (.node moves8_part_2403 moves8_part_2404)
noncomputable def moves8_part_2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2408 : MoveTable := (.node moves8_part_2406 moves8_part_2407)
noncomputable def moves8_part_2409 : MoveTable := (.node moves8_part_2405 moves8_part_2408)
noncomputable def moves8_part_2410 : MoveTable := (.node moves8_part_2402 moves8_part_2409)
noncomputable def moves8_part_2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2412 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2413 : MoveTable := (.node moves8_part_2411 moves8_part_2412)
noncomputable def moves8_part_2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2416 : MoveTable := (.node moves8_part_2414 moves8_part_2415)
noncomputable def moves8_part_2417 : MoveTable := (.node moves8_part_2413 moves8_part_2416)
noncomputable def moves8_part_2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2419 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2420 : MoveTable := (.node moves8_part_2418 moves8_part_2419)
noncomputable def moves8_part_2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2423 : MoveTable := (.node moves8_part_2421 moves8_part_2422)
noncomputable def moves8_part_2424 : MoveTable := (.node moves8_part_2420 moves8_part_2423)
noncomputable def moves8_part_2425 : MoveTable := (.node moves8_part_2417 moves8_part_2424)
noncomputable def moves8_part_2426 : MoveTable := (.node moves8_part_2410 moves8_part_2425)
noncomputable def moves8_part_2427 : MoveTable := (.node moves8_part_2395 moves8_part_2426)
noncomputable def moves8_part_2428 : MoveTable := (.node moves8_part_2364 moves8_part_2427)
noncomputable def moves8_part_2429 : MoveTable := (.leaf (⟨0, 1, (15,
    0, 0), ((-3, 22, 6), (14, -3, 18), (-18, -6, 13)), 0x1e, 0x1c0a9, 0,
    0x3536edc48cb2b3dcddaaa1413d012d80960f1c⟩))
noncomputable def moves8_part_2430 : MoveTable := (.leaf (⟨3, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0, 0x261cf6c38a990e6a8e4d6e2c49057b49b01d66⟩))
noncomputable def moves8_part_2431 : MoveTable := (.node moves8_part_2429 moves8_part_2430)
noncomputable def moves8_part_2432 : MoveTable := (.leaf (⟨2, 0, (15, 0, 0), ((-3, 18, 14), (22, 6,
    -3), (6, -13, 18)), 0x36, 0xc15a, 0,
    0x20009bacd3eb26e6c3e6eea4c5d8a1c93408ab⟩))
noncomputable def moves8_part_2433 : MoveTable := (.leaf (⟨11, 23, (15, 0, 0), ((-3, 6, -22), (14,
    18, 3), (18, -13, -6)), 0x9c, 0x1d284, 0, 0x37283f0c56a65a1e26ad97c2240143ae21f5b9⟩))
noncomputable def moves8_part_2434 : MoveTable := (.node moves8_part_2432 moves8_part_2433)
noncomputable def moves8_part_2435 : MoveTable := (.node moves8_part_2431 moves8_part_2434)
noncomputable def moves8_part_2436 : MoveTable := (.leaf (⟨9, 16, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (-18, -13, -6)), 0xc9, 0x58ca,
    0, 0x28d532a59de0fe133a4b91b0e22710ccbb4ba0⟩))
noncomputable def moves8_part_2437 : MoveTable := (.leaf (⟨6, 22, (8, 0, 0), ((3, 18, 14), (-22,
    6, -3), (6, 13, -18)), 0xc9, 0x152e0, 0, 0x2209d1db6f0e25db5d1df0c914d5cbe0851029⟩))
noncomputable def moves8_part_2438 : MoveTable := (.node moves8_part_2436 moves8_part_2437)
noncomputable def moves8_part_2439 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (22, 3, 6)), 0x2d, 0x1d284, 0,
    0x2428b5701df980da887d77dd158e226793a8c0⟩))
noncomputable def moves8_part_2440 : MoveTable := (.leaf (⟨4, 16, (8, 0, 0), ((3, 22, 6), (14, 3,
    -18), (18, -6, 13)), 0x1e, 0x5313, 0, 0x28d2dd8f542b3d389be232938f0b09a22ed812⟩))
noncomputable def moves8_part_2441 : MoveTable := (.node moves8_part_2439 moves8_part_2440)
noncomputable def moves8_part_2442 : MoveTable := (.node moves8_part_2438 moves8_part_2441)
noncomputable def moves8_part_2443 : MoveTable := (.node moves8_part_2435 moves8_part_2442)
noncomputable def moves8_part_2444 : MoveTable := (.leaf (⟨0, 10, (7, 0, 0), ((-13, 18, 6), (-6, 3,
    -22), (18, 14, -3)), 0xd8,
    0x2b460, 0, 0x2e1e809243d53d31388ec6783565ad854365dc⟩))
noncomputable def moves8_part_2445 : MoveTable := (.leaf (⟨11, 15, (16, 0, 0), ((13, -6,
    18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
noncomputable def moves8_part_2446 : MoveTable := (.node moves8_part_2444 moves8_part_2445)
noncomputable def moves8_part_2447 : MoveTable := (.leaf (⟨1, 10, (7, 0, 0), ((-13, -6, 18),
    (-6, 22, 3), (18, 3, 14)), 0x4e, 0x2b881, 0, 0x2e193c13ea888c6d87d0d312d9b48097571b99⟩))
noncomputable def moves8_part_2448 : MoveTable := (.leaf (⟨10, 14, (16, 0, 0), ((13, 18, 6), (-18,
    14, -3), (6, 3, -22)), 0x1b, 0x22343, 0,
    0x34089e457983c50b33aadd7b0e984260deb364⟩))
noncomputable def moves8_part_2449 : MoveTable := (.node moves8_part_2447 moves8_part_2448)
noncomputable def moves8_part_2450 : MoveTable := (.node moves8_part_2446 moves8_part_2449)
noncomputable def moves8_part_2451 : MoveTable := (.leaf (⟨11, 10, (7, 0, 0), ((-13,
    -6, -18), (-6, 22, -3), (18, 3, -14)), 0x1b, 0x1d811, 0,
    0x377ca6057504de0ec1ea29b168d142ab770d9⟩))
noncomputable def moves8_part_2452 : MoveTable := (.leaf (⟨7, 14, (16, 0, 0), ((13, 18, -6), (-18,
    14, 3), (6, 3, 22)), 0x4e, 0x1422b, 0, 0x1a3c4b233f8112a795d6ee1db144a1b0eed84⟩))
noncomputable def moves8_part_2453 : MoveTable := (.node moves8_part_2451 moves8_part_2452)
noncomputable def moves8_part_2454 : MoveTable := (.leaf (⟨4, 9, (16, 0, 0), ((13, -18, 6), (-6, 3,
    22), (18, 14, 3)), 0x8d, 0x5313, 0,
    0x581f5ab81d859d6e6a390093d44ceb614c6dc⟩))
noncomputable def moves8_part_2455 : MoveTable := (.leaf (⟨3, 11, (7, 0, 0), ((-13, 6, 18), (-18, 3,
    -14), (-6, -22, 3)), 0x72, 0x1560c, 0, 0x7442fa90be2c2b722813773da60760daaab92⟩))
noncomputable def moves8_part_2456 : MoveTable := (.node moves8_part_2454 moves8_part_2455)
noncomputable def moves8_part_2457 : MoveTable := (.node moves8_part_2453 moves8_part_2456)
noncomputable def moves8_part_2458 : MoveTable := (.node moves8_part_2450 moves8_part_2457)
noncomputable def moves8_part_2459 : MoveTable := (.node moves8_part_2443 moves8_part_2458)
noncomputable def moves8_part_2460 : MoveTable := (.leaf (⟨9, 4, (15, 0, 0), ((-3, -14, -18), (-6,
    18, -13), (22, 3, -6)),
    0xd2, 0x2340d, 0, 0x336422ab0f3db8935a3b9a26ded4171231d60⟩))
noncomputable def moves8_part_2461 : MoveTable := (.leaf (⟨1, 5, (15, 0, 0), ((-3,
    -22, 6), (-18, 6, 13), (-14, -3, -18)), 0x87, 0x210ea, 0,
    0x216d224e69e3865f262f57b1293520073e068f⟩))
noncomputable def moves8_part_2462 : MoveTable := (.node moves8_part_2460 moves8_part_2461)
noncomputable def moves8_part_2463 : MoveTable := (.leaf (⟨8, 16, (15, 0, 0), ((-3, -6,
    -22), (-14, 18, -3), (-18, -13, 6)), 0x36, 0x2885a, 0,
    0x1b4628b5bcdf02735972768c04f118966b7640⟩))
noncomputable def moves8_part_2464 : MoveTable := (.leaf (⟨4, 0, (8, 0, 0), ((3, 18, -14), (-22, 6,
    3), (-6, -13, -18)), 0x63, 0x21558, 0, 0x10acb4feb026bab9bb0db924e8776131588a8⟩))
noncomputable def moves8_part_2465 : MoveTable := (.node moves8_part_2463 moves8_part_2464)
noncomputable def moves8_part_2466 : MoveTable := (.node moves8_part_2462 moves8_part_2465)
noncomputable def moves8_part_2467 : MoveTable := (.leaf (⟨0, 22, (15, 0, 0), ((-3, 18, -14), (22,
    6, 3), (-6, 13, 18)), 0x9c, 0x2a0e1,
    0, 0x11389bc76e74c3077d75768232f356454902a⟩))
noncomputable def moves8_part_2468 : MoveTable := (.leaf (⟨10, 23, (15, 0, 0), ((-3, 6, 22), (14,
    18, -3), (18, -13, 6)), 0x63, 0x2b214, 0, 0x25b7c198d28b33d0d1b578b49020720571b7b9⟩))
noncomputable def moves8_part_2469 : MoveTable := (.node moves8_part_2467 moves8_part_2468)
noncomputable def moves8_part_2470 : MoveTable := (.leaf (⟨5, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0,
    0x237cc0cc7cd3bd2b843e2cd90c05a21617545d⟩))
noncomputable def moves8_part_2471 : MoveTable := (.leaf (⟨10, 17, (15, 0, 0), ((-3, 14, 18), (-22,
    3, -6), (6, 18, -13)), 0xb4, 0x298d0, 0, 0x6ee503b43251c7679b9015868ea7b6c9118ab⟩))
noncomputable def moves8_part_2472 : MoveTable := (.node moves8_part_2470 moves8_part_2471)
noncomputable def moves8_part_2473 : MoveTable := (.node moves8_part_2469 moves8_part_2472)
noncomputable def moves8_part_2474 : MoveTable := (.node moves8_part_2466 moves8_part_2473)
noncomputable def moves8_part_2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2477 : MoveTable := (.node moves8_part_2475 moves8_part_2476)
noncomputable def moves8_part_2478 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2480 : MoveTable := (.node moves8_part_2478 moves8_part_2479)
noncomputable def moves8_part_2481 : MoveTable := (.node moves8_part_2477 moves8_part_2480)
noncomputable def moves8_part_2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2484 : MoveTable := (.node moves8_part_2482 moves8_part_2483)
noncomputable def moves8_part_2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2487 : MoveTable := (.node moves8_part_2485 moves8_part_2486)
noncomputable def moves8_part_2488 : MoveTable := (.node moves8_part_2484 moves8_part_2487)
noncomputable def moves8_part_2489 : MoveTable := (.node moves8_part_2481 moves8_part_2488)
noncomputable def moves8_part_2490 : MoveTable := (.node moves8_part_2474 moves8_part_2489)
noncomputable def moves8_part_2491 : MoveTable := (.node moves8_part_2459 moves8_part_2490)
noncomputable def moves8_part_2492 : MoveTable := (.leaf (⟨9, 0, (11, 0, 0), ((-21, -20, 0), (-20,
    21, 0),
    (0, 0, 29)), 0xe1, 0x2508b, 0x9b94bb99e48d843a54e04c830634a8, 0⟩))
noncomputable def moves8_part_2493 : MoveTable := (.leaf (⟨4, 2, (18, 0, 0),
    ((21, 0, 20), (0, 29, 0), (-20, 0, 21)), 0x39, 0x2508b, 0x50980bb91491ea1b0e049be29598ad,
    0⟩))
noncomputable def moves8_part_2494 : MoveTable := (.node moves8_part_2492 moves8_part_2493)
noncomputable def moves8_part_2495 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6,
    0x2c053, 0x2b5668a66f812c3a8647452ee60142, 0⟩))
noncomputable def moves8_part_2496 : MoveTable := (.leaf (⟨10, 2, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (20, 21, 0)), 0x78, 0x2c2c2, 0x8ae657b526b4064954e165d481500e, 0⟩))
noncomputable def moves8_part_2497 : MoveTable := (.node moves8_part_2495 moves8_part_2496)
noncomputable def moves8_part_2498 : MoveTable := (.node moves8_part_2494 moves8_part_2497)
noncomputable def moves8_part_2499 : MoveTable := (.leaf (⟨11, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0xb80b36069250e08309cd7c6c4aa567, 0⟩))
noncomputable def moves8_part_2500 : MoveTable := (.leaf (⟨3, 7, (19, 0, 0), ((-3, -24, 16), (-16,
    -12,
    -21), (24, -11, -12)), 0x36, 0x1a225, 0x4024a88d966b825bad249d5e615207, 0⟩))
noncomputable def moves8_part_2501 : MoveTable := (.node moves8_part_2499 moves8_part_2500)
noncomputable def moves8_part_2502 : MoveTable := (.leaf (⟨7, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63,
    0x7ca276a4605d110754ccb949610553, 0⟩))
noncomputable def moves8_part_2503 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((3, 16, -24), (-16,
    21,
    12), (-24, -12, -11)), 0x1e, 0x10b0b, 0x54c4125ae5331d544174181a989df2, 0⟩))
noncomputable def moves8_part_2504 : MoveTable := (.node moves8_part_2502 moves8_part_2503)
noncomputable def moves8_part_2505 : MoveTable := (.node moves8_part_2501 moves8_part_2504)
noncomputable def moves8_part_2506 : MoveTable := (.node moves8_part_2498 moves8_part_2505)
noncomputable def moves8_part_2507 : MoveTable := (.leaf (⟨0, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0xb9471a40cd3a5130bc4c02ea472a56, 0⟩))
noncomputable def moves8_part_2508 : MoveTable := (.leaf (⟨4, 4, (10, 0, 0), ((3, -16, -24), (24,
    -12,
    11), (16, 21, -12)), 0x2d, 0x1035c, 0x959caa900b1302f44ce9336901c6e5, 0⟩))
noncomputable def moves8_part_2509 : MoveTable := (.node moves8_part_2507 moves8_part_2508)
noncomputable def moves8_part_2510 : MoveTable := (.leaf (⟨11, 9, (19, 0, 0), ((-3, 24, -16), (16,
    -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x3a64078e2da4168ab1c6b04b3ba882, 0⟩))
noncomputable def moves8_part_2511 : MoveTable := (.leaf (⟨1, 6, (10, 0, 0), ((3, -24, -16), (16,
    -12,
    21), (24, 11, -12)), 0x36, 0xb82a, 0x19609152266864f42e77b3984a9c0a, 0⟩))
noncomputable def moves8_part_2512 : MoveTable := (.node moves8_part_2510 moves8_part_2511)
noncomputable def moves8_part_2513 : MoveTable := (.node moves8_part_2509 moves8_part_2512)
noncomputable def moves8_part_2514 : MoveTable := (.leaf (⟨2, 17, (8, 0, 0), ((11, -24, -12), (12,
    16, -21), (24, 3, 16)), 0x1b, 0x1d062,
    0x7de060a0448d1a02aa556586b99d2e, 0⟩))
noncomputable def moves8_part_2515 : MoveTable := (.leaf (⟨0, 15, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (-24, -3, 16)), 0xe4, 0x2074a, 0x62c56939271928f444059d60d0dd46, 0⟩))
noncomputable def moves8_part_2516 : MoveTable := (.node moves8_part_2514 moves8_part_2515)
noncomputable def moves8_part_2517 : MoveTable := (.leaf (⟨9,
    14, (8, 0, 0), ((11, -12, -24), (-12, 21, -16), (-24, -16, -3)), 0xd8, 0x284cc,
    0x21b153e84926a23cdd6584702b0d7, 0⟩))
noncomputable def moves8_part_2518 : MoveTable := (.leaf (⟨4, 19, (8, 0, 0), ((11, -12, 24), (24,
    16, -3),
    (12, -21, -16)), 0x4e, 0x140cd, 0x996e8b09f448ea63c00e0c5ab5124c, 0⟩))
noncomputable def moves8_part_2519 : MoveTable := (.node moves8_part_2517 moves8_part_2518)
noncomputable def moves8_part_2520 : MoveTable := (.node moves8_part_2516 moves8_part_2519)
noncomputable def moves8_part_2521 : MoveTable := (.node moves8_part_2513 moves8_part_2520)
noncomputable def moves8_part_2522 : MoveTable := (.node moves8_part_2506 moves8_part_2521)
noncomputable def moves8_part_2523 : MoveTable := (.leaf (⟨5, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (12, 21, 16)), 0xe4,
    0xd898, 0x126807066580eaf458d15124c6acf7, 0⟩))
noncomputable def moves8_part_2524 : MoveTable := (.leaf (⟨9, 17, (21, 0, 0), ((-11, -12, -24),
    (-12, -21, 16), (-24, 16, 3)), 0xd8, 0x2b881, 0x1cd89b39672c9558b680805e2b90c8, 0⟩))
noncomputable def moves8_part_2525 : MoveTable := (.node moves8_part_2523 moves8_part_2524)
noncomputable def moves8_part_2526 : MoveTable := (.leaf (⟨0, 19, (21, 0, 0), ((-11, -24, 12), (-24,
    3, -16), (-12, 16, 21)), 0x72, 0x22629,
    0x22d919054d7400730ea9122857ced7, 0⟩))
noncomputable def moves8_part_2527 : MoveTable := (.leaf (⟨3, 16, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (24, -3, -16)), 0xb1, 0x1c350, 0x951d781829b2c471919343e256d40a, 0⟩))
noncomputable def moves8_part_2528 : MoveTable := (.node moves8_part_2526 moves8_part_2527)
noncomputable def moves8_part_2529 : MoveTable := (.node moves8_part_2525 moves8_part_2528)
noncomputable def moves8_part_2530 : MoveTable := (.leaf (⟨1, 23, (11, 0, 0), ((-21, 16, 12), (12,
    24, -11), (-16, -3, -24)), 0x2d, 0x282a3,
    0x5c0321804a220c79b285755f16d937, 0⟩))
noncomputable def moves8_part_2531 : MoveTable := (.leaf (⟨3, 26, (11, 0, 0), ((-21, 16, -12), (-16,
    -3,
    24), (12, 24, 11)), 0x4b, 0xc15a, 0x6892440d403402ba4acfbba3599d85, 0⟩))
noncomputable def moves8_part_2532 : MoveTable := (.node moves8_part_2530 moves8_part_2531)
noncomputable def moves8_part_2533 : MoveTable := (.leaf (⟨3,
    23, (18, 0, 0), ((21, -12, -16), (-12, 11, -24), (16, 24, 3)), 0x39, 0x545c,
    0xb46f54b9af2b2933a0c40495012c61, 0⟩))
noncomputable def moves8_part_2534 : MoveTable := (.leaf (⟨8, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11,
    -24), (-16, -24, 3)), 0xc6, 0x284cc, 0x1844b54012310e8a4cac6bd2ebd6d1, 0⟩))
noncomputable def moves8_part_2535 : MoveTable := (.node moves8_part_2533 moves8_part_2534)
noncomputable def moves8_part_2536 : MoveTable := (.node moves8_part_2532 moves8_part_2535)
noncomputable def moves8_part_2537 : MoveTable := (.node moves8_part_2529 moves8_part_2536)
noncomputable def moves8_part_2538 : MoveTable := (.leaf (⟨10, 24, (11, 0, 0), ((-21, -12, 16),
    (-12, -11, -24), (16, -24, 3)), 0x6c,
    0x2b881, 0xa9ee9414c45806178a93b46506a98e, 0⟩))
noncomputable def moves8_part_2539 : MoveTable := (.leaf (⟨2, 22, (18, 0, 0), ((21, 12, 16),
    (-12, -11, 24), (-16, 24, 3)), 0x39, 0x4ad1, 0x4ad0f184e028953941d1bd5b433096, 0⟩))
noncomputable def moves8_part_2540 : MoveTable := (.node moves8_part_2538 moves8_part_2539)
noncomputable def moves8_part_2541 : MoveTable := (.leaf (⟨7, 27, (18, 0, 0), ((21, 16, -12), (16,
    -3, 24), (12, -24, -11)), 0xb4, 0x152e0,
    0xb32ae93e8b6dcd0480829aa2519d01, 0⟩))
noncomputable def moves8_part_2542 : MoveTable := (.leaf (⟨5, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24,
    11), (16, -3, -24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
noncomputable def moves8_part_2543 : MoveTable := (.node moves8_part_2541 moves8_part_2542)
noncomputable def moves8_part_2544 : MoveTable := (.node moves8_part_2540 moves8_part_2543)
noncomputable def moves8_part_2545 : MoveTable := (.leaf (⟨8, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0xb2d32aa91119c04bd270339e22b1a1, 0⟩))
noncomputable def moves8_part_2546 : MoveTable := (.leaf (⟨9, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21),
    (0, 21, -20)), 0xb1, 0x2521a, 0x684ac788ce9c2f401067446aa4cacb, 0⟩))
noncomputable def moves8_part_2547 : MoveTable := (.node moves8_part_2545 moves8_part_2546)
noncomputable def moves8_part_2548 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2550 : MoveTable := (.node moves8_part_2548 moves8_part_2549)
noncomputable def moves8_part_2551 : MoveTable := (.node moves8_part_2547 moves8_part_2550)
noncomputable def moves8_part_2552 : MoveTable := (.node moves8_part_2544 moves8_part_2551)
noncomputable def moves8_part_2553 : MoveTable := (.node moves8_part_2537 moves8_part_2552)
noncomputable def moves8_part_2554 : MoveTable := (.node moves8_part_2522 moves8_part_2553)
noncomputable def moves8_part_2555 : MoveTable := (.node moves8_part_2491 moves8_part_2554)
noncomputable def moves8_part_2556 : MoveTable := (.node moves8_part_2428 moves8_part_2555)
noncomputable def moves8_part_2557 : MoveTable := (.node moves8_part_2301 moves8_part_2556)
noncomputable def moves8_part_2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665,
    0xabcca2168363a4282408bb6cb09e33, 0x2997467d61f850e07bd3ecd2092805d5584966⟩))
noncomputable def moves8_part_2559 : MoveTable := (.leaf (⟨0, 2,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115,
    0xb50c08a20e3aeeaa95ed990620a64c, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
noncomputable def moves8_part_2560 : MoveTable := (.node moves8_part_2558 moves8_part_2559)
noncomputable def moves8_part_2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x4898494c23695f552ee7401d485a26, 0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
noncomputable def moves8_part_2562 : MoveTable := (.leaf (⟨2, 3,
    (2, 0, 0), ((-1, -2, -2), (-2, 2, -1), (-2, -1, 2)), 0, 0x13948,
    0x916957dd4498d696c581102d071d06, 0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
noncomputable def moves8_part_2563 : MoveTable := (.node moves8_part_2561 moves8_part_2562)
noncomputable def moves8_part_2564 : MoveTable := (.node moves8_part_2560 moves8_part_2563)
noncomputable def moves8_part_2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2566 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2567 : MoveTable := (.node moves8_part_2565 moves8_part_2566)
noncomputable def moves8_part_2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2570 : MoveTable := (.node moves8_part_2568 moves8_part_2569)
noncomputable def moves8_part_2571 : MoveTable := (.node moves8_part_2567 moves8_part_2570)
noncomputable def moves8_part_2572 : MoveTable := (.node moves8_part_2564 moves8_part_2571)
noncomputable def moves8_part_2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2575 : MoveTable := (.node moves8_part_2573 moves8_part_2574)
noncomputable def moves8_part_2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2578 : MoveTable := (.node moves8_part_2576 moves8_part_2577)
noncomputable def moves8_part_2579 : MoveTable := (.node moves8_part_2575 moves8_part_2578)
noncomputable def moves8_part_2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2581 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2582 : MoveTable := (.node moves8_part_2580 moves8_part_2581)
noncomputable def moves8_part_2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2585 : MoveTable := (.node moves8_part_2583 moves8_part_2584)
noncomputable def moves8_part_2586 : MoveTable := (.node moves8_part_2582 moves8_part_2585)
noncomputable def moves8_part_2587 : MoveTable := (.node moves8_part_2579 moves8_part_2586)
noncomputable def moves8_part_2588 : MoveTable := (.node moves8_part_2572 moves8_part_2587)
noncomputable def moves8_part_2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2591 : MoveTable := (.node moves8_part_2589 moves8_part_2590)
noncomputable def moves8_part_2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2593 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2594 : MoveTable := (.node moves8_part_2592 moves8_part_2593)
noncomputable def moves8_part_2595 : MoveTable := (.node moves8_part_2591 moves8_part_2594)
noncomputable def moves8_part_2596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2597 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2598 : MoveTable := (.node moves8_part_2596 moves8_part_2597)
noncomputable def moves8_part_2599 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2601 : MoveTable := (.node moves8_part_2599 moves8_part_2600)
noncomputable def moves8_part_2602 : MoveTable := (.node moves8_part_2598 moves8_part_2601)
noncomputable def moves8_part_2603 : MoveTable := (.node moves8_part_2595 moves8_part_2602)
noncomputable def moves8_part_2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2606 : MoveTable := (.node moves8_part_2604 moves8_part_2605)
noncomputable def moves8_part_2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_2608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2609 : MoveTable := (.node moves8_part_2607 moves8_part_2608)
noncomputable def moves8_part_2610 : MoveTable := (.node moves8_part_2606 moves8_part_2609)
noncomputable def moves8_part_2611 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2612 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2613 : MoveTable := (.node moves8_part_2611 moves8_part_2612)
noncomputable def moves8_part_2614 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2616 : MoveTable := (.node moves8_part_2614 moves8_part_2615)
noncomputable def moves8_part_2617 : MoveTable := (.node moves8_part_2613 moves8_part_2616)
noncomputable def moves8_part_2618 : MoveTable := (.node moves8_part_2610 moves8_part_2617)
noncomputable def moves8_part_2619 : MoveTable := (.node moves8_part_2603 moves8_part_2618)
noncomputable def moves8_part_2620 : MoveTable := (.node moves8_part_2588 moves8_part_2619)
noncomputable def moves8_part_2621 : MoveTable := (.leaf (⟨5, 2, (3, 0,
    0), ((-3, -4, 0), (0, 0, 5), (4, -3, 0)), 0x2d, 0, 0x25ec9934ae9855178050a2c683b2a6,
    0xc8c5af949e9a649d022803e75b32af7513e21⟩))
noncomputable def moves8_part_2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3),
    (0, 5, 0)), 0x36, 0, 0x5be8c01a512d6e81cdc14b542858e4,
    0xa4d2eb6a5f6a619c1789a7823b9e622990c13⟩))
noncomputable def moves8_part_2623 : MoveTable := (.node moves8_part_2621 moves8_part_2622)
noncomputable def moves8_part_2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0,
    5, 0), (-4, 0, -3)), 0x93, 0, 0x202724056f614f7a24d68d4628354e,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
noncomputable def moves8_part_2625 : MoveTable := (.leaf (⟨7, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x619f15ca80aa0b79846e159a449d50,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
noncomputable def moves8_part_2626 : MoveTable := (.node moves8_part_2624 moves8_part_2625)
noncomputable def moves8_part_2627 : MoveTable := (.node moves8_part_2623 moves8_part_2626)
noncomputable def moves8_part_2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, 3, 4)), 0x1b, 0, 0x2bda60b9825216919c0484653a56d7,
    0x3bc200274086b8a4b26a8ce7d6d366750a62fb⟩))
noncomputable def moves8_part_2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x8c272ad2f638c804292b794cd7044c,
    0x39d1ad0209c80339aa2ca29d4199b4df5de2f4⟩))
noncomputable def moves8_part_2630 : MoveTable := (.node moves8_part_2628 moves8_part_2629)
noncomputable def moves8_part_2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_2633 : MoveTable := (.node moves8_part_2631 moves8_part_2632)
noncomputable def moves8_part_2634 : MoveTable := (.node moves8_part_2630 moves8_part_2633)
noncomputable def moves8_part_2635 : MoveTable := (.node moves8_part_2627 moves8_part_2634)
noncomputable def moves8_part_2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2638 : MoveTable := (.node moves8_part_2636 moves8_part_2637)
noncomputable def moves8_part_2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2641 : MoveTable := (.node moves8_part_2639 moves8_part_2640)
noncomputable def moves8_part_2642 : MoveTable := (.node moves8_part_2638 moves8_part_2641)
noncomputable def moves8_part_2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2645 : MoveTable := (.node moves8_part_2643 moves8_part_2644)
noncomputable def moves8_part_2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2648 : MoveTable := (.node moves8_part_2646 moves8_part_2647)
noncomputable def moves8_part_2649 : MoveTable := (.node moves8_part_2645 moves8_part_2648)
noncomputable def moves8_part_2650 : MoveTable := (.node moves8_part_2642 moves8_part_2649)
noncomputable def moves8_part_2651 : MoveTable := (.node moves8_part_2635 moves8_part_2650)
noncomputable def moves8_part_2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_2654 : MoveTable := (.node moves8_part_2652 moves8_part_2653)
noncomputable def moves8_part_2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2657 : MoveTable := (.node moves8_part_2655 moves8_part_2656)
noncomputable def moves8_part_2658 : MoveTable := (.node moves8_part_2654 moves8_part_2657)
noncomputable def moves8_part_2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2661 : MoveTable := (.node moves8_part_2659 moves8_part_2660)
noncomputable def moves8_part_2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2664 : MoveTable := (.node moves8_part_2662 moves8_part_2663)
noncomputable def moves8_part_2665 : MoveTable := (.node moves8_part_2661 moves8_part_2664)
noncomputable def moves8_part_2666 : MoveTable := (.node moves8_part_2658 moves8_part_2665)
noncomputable def moves8_part_2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2669 : MoveTable := (.node moves8_part_2667 moves8_part_2668)
noncomputable def moves8_part_2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2672 : MoveTable := (.node moves8_part_2670 moves8_part_2671)
noncomputable def moves8_part_2673 : MoveTable := (.node moves8_part_2669 moves8_part_2672)
noncomputable def moves8_part_2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2676 : MoveTable := (.node moves8_part_2674 moves8_part_2675)
noncomputable def moves8_part_2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2679 : MoveTable := (.node moves8_part_2677 moves8_part_2678)
noncomputable def moves8_part_2680 : MoveTable := (.node moves8_part_2676 moves8_part_2679)
noncomputable def moves8_part_2681 : MoveTable := (.node moves8_part_2673 moves8_part_2680)
noncomputable def moves8_part_2682 : MoveTable := (.node moves8_part_2666 moves8_part_2681)
noncomputable def moves8_part_2683 : MoveTable := (.node moves8_part_2651 moves8_part_2682)
noncomputable def moves8_part_2684 : MoveTable := (.node moves8_part_2620 moves8_part_2683)
noncomputable def moves8_part_2685 : MoveTable := (.leaf (⟨8, 23, (15,
    0, 0), ((-3, 22, 6), (14, -3, 18), (18, 6, -13)), 0x4b, 0x1d062, 0,
    0x372669e584f0a358fca2e350b92225c0868f3d⟩))
noncomputable def moves8_part_2686 : MoveTable := (.leaf (⟨0, 18, (15, 0, 0), ((-3, 14, -18), (-6,
    -18, -13), (-22, 3, 6)), 0x78, 0x1d811, 0, 0x242c72e382db1eeeaf452c1ccd24730ba01947⟩))
noncomputable def moves8_part_2687 : MoveTable := (.node moves8_part_2685 moves8_part_2686)
noncomputable def moves8_part_2688 : MoveTable := (.leaf (⟨7, 7, (15, 0, 0), ((-3, 18, 14), (-22,
    -6, 3), (-6, 13, -18)), 0xc9, 0x14741, 0,
    0x1e3127b3ac34d95b20e530533a37da16c38544⟩))
noncomputable def moves8_part_2689 : MoveTable := (.leaf (⟨6, 1, (8, 0, 0), ((3, -6, 22), (-14, -18,
    -3), (18, -13, -6)), 0xc9, 0x1c445, 0, 0x3538bb2d5ee44a9a07a5d5d2a0024bec11f198⟩))
noncomputable def moves8_part_2690 : MoveTable := (.node moves8_part_2688 moves8_part_2689)
noncomputable def moves8_part_2691 : MoveTable := (.node moves8_part_2687 moves8_part_2690)
noncomputable def moves8_part_2692 : MoveTable := (.leaf (⟨11, 1, (8, 0, 0), ((3, 6, -22), (-14, 18,
    3), (18, 13, 6)), 0x63, 0x1ca0a, 0,
    0x35324b6b6e5d1eaaf43c0d50d9e910105c3383⟩))
noncomputable def moves8_part_2693 : MoveTable := (.leaf (⟨0, 4, (15, 0, 0), ((-3, -18, -14), (-6,
    -13, 18), (22, -6, 3)), 0xc6, 0x1c0a9, 0, 0x2618d999875434d2fc16aae7a098dc9a53980b⟩))
noncomputable def moves8_part_2694 : MoveTable := (.node moves8_part_2692 moves8_part_2693)
noncomputable def moves8_part_2695 : MoveTable := (.leaf (⟨7, 22, (15, 0, 0), ((-3, -14, 18), (22,
    3, 6), (-6, 18, 13)), 0xb4, 0x1560c, 0,
    0x2206b8f31539b1eb0b65afdc9a12415f522541⟩))
noncomputable def moves8_part_2696 : MoveTable := (.leaf (⟨2, 2, (8, 0, 0), ((3, 22, 6), (-18, 6,
    -13), (-14, -3, 18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
noncomputable def moves8_part_2697 : MoveTable := (.node moves8_part_2695 moves8_part_2696)
noncomputable def moves8_part_2698 : MoveTable := (.node moves8_part_2694 moves8_part_2697)
noncomputable def moves8_part_2699 : MoveTable := (.node moves8_part_2691 moves8_part_2698)
noncomputable def moves8_part_2700 : MoveTable := (.leaf (⟨3, 15, (7, 0, 0), ((-13, 18, 6), (6, -3,
    22), (18, 14, -3)), 0x72,
    0x2046b, 0, 0x321e0d4c3448da48f67d40974cabde05a45e1d⟩))
noncomputable def moves8_part_2701 : MoveTable := (.leaf (⟨0, 15, (7, 0, 0), ((-13, 6,
    -18), (6, 22, 3), (18, -3, -14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
noncomputable def moves8_part_2702 : MoveTable := (.node moves8_part_2700 moves8_part_2701)
noncomputable def moves8_part_2703 : MoveTable := (.leaf (⟨4, 8, (7, 0, 0), ((-13, -6, 18),
    (18, 3, 14), (6, -22, -3)), 0xd8, 0x298d0, 0, 0x36074c50e98e4a61ebb05524d63760d196979a⟩))
noncomputable def moves8_part_2704 : MoveTable := (.leaf (⟨2, 13, (7, 0, 0), ((-13, -18, -6), (-18,
    14, -3), (6, 3, -22)), 0xe4, 0x21558, 0,
    0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
noncomputable def moves8_part_2705 : MoveTable := (.node moves8_part_2703 moves8_part_2704)
noncomputable def moves8_part_2706 : MoveTable := (.node moves8_part_2702 moves8_part_2705)
noncomputable def moves8_part_2707 : MoveTable := (.leaf (⟨4, 12, (16, 0, 0), ((13,
    6, 18), (6, -22, 3), (18, 3, -14)), 0x4e, 0x1ca0a, 0,
    0x5674e405f125d64cd1ee08b92ac0c68a7f4f8⟩))
noncomputable def moves8_part_2708 : MoveTable := (.leaf (⟨11, 11, (16, 0, 0), ((13, 18, -6), (18,
    -14, -3), (6, 3, 22)), 0xe4, 0x152e0, 0, 0x744bd6c447a1111b72ef30062da39a6ee564a⟩))
noncomputable def moves8_part_2709 : MoveTable := (.node moves8_part_2707 moves8_part_2708)
noncomputable def moves8_part_2710 : MoveTable := (.leaf (⟨9, 11, (16, 0, 0), ((13, -18, 6), (18,
    14, 3), (6, -3, -22)), 0x1b, 0x15119, 0,
    0x740f62862de986765bb48274cc7d5b0054abc⟩))
noncomputable def moves8_part_2711 : MoveTable := (.leaf (⟨8, 8, (7, 0, 0), ((-13, 6, 18), (18, -3,
    14), (6, 22, -3)), 0x8d, 0xd0d4, 0, 0x1b393a6141d354ac17ae98465838dd35d178d⟩))
noncomputable def moves8_part_2712 : MoveTable := (.node moves8_part_2710 moves8_part_2711)
noncomputable def moves8_part_2713 : MoveTable := (.node moves8_part_2709 moves8_part_2712)
noncomputable def moves8_part_2714 : MoveTable := (.node moves8_part_2706 moves8_part_2713)
noncomputable def moves8_part_2715 : MoveTable := (.node moves8_part_2699 moves8_part_2714)
noncomputable def moves8_part_2716 : MoveTable := (.leaf (⟨3, 22, (8, 0, 0), ((3, 14, 18), (-22, -3,
    6), (6, -18, 13)),
    0xe1, 0x2a644, 0, 0x1173667a0b7cd0d78b33b7366502a2af22921⟩))
noncomputable def moves8_part_2717 : MoveTable := (.leaf (⟨9, 23, (15, 0, 0), ((-3,
    -22, 6), (14, 3, 18), (18, -6, -13)), 0xb4, 0x2b460, 0,
    0x25bc2a137959a8d68b3f0d6020974882ee8f2d⟩))
noncomputable def moves8_part_2718 : MoveTable := (.node moves8_part_2716 moves8_part_2717)
noncomputable def moves8_part_2719 : MoveTable := (.leaf (⟨10, 20, (8, 0, 0), ((3, 6, 22),
    (-18, -13, 6), (14, -18, 3)), 0x93, 0x298d0, 0, 0x1d8824d6a3d9347335916ebd8c8d100ead7621⟩))
noncomputable def moves8_part_2720 : MoveTable := (.leaf (⟨7, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151, 0,
    0x33b472cec06aa2797d09d543f0496cad380cb⟩))
noncomputable def moves8_part_2721 : MoveTable := (.node moves8_part_2719 moves8_part_2720)
noncomputable def moves8_part_2722 : MoveTable := (.node moves8_part_2718 moves8_part_2721)
noncomputable def moves8_part_2723 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((3,
    -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0,
    0x5258e3c6e217a3c3bb7515613532e5c951c06⟩))
noncomputable def moves8_part_2724 : MoveTable := (.leaf (⟨7, 6, (8, 0, 0), ((3, -6, -22), (14, 18,
    -3), (-18, 13, -6)), 0xc9, 0x202d5, 0, 0x1958ba56a116d4e90fc6fa53a8238185904f97⟩))
noncomputable def moves8_part_2725 : MoveTable := (.node moves8_part_2723 moves8_part_2724)
noncomputable def moves8_part_2726 : MoveTable := (.leaf (⟨3, 19, (8, 0, 0), ((3, -22, 6), (18, 6,
    13), (-14, 3, 18)), 0x87, 0x2a318, 0,
    0x237cc0cc7cd3bd2b843e2cd90c05a21617545d⟩))
noncomputable def moves8_part_2727 : MoveTable := (.leaf (⟨9, 21, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (22, -3, 6)), 0x2d, 0x2885a, 0, 0x2de5c1823dd2a761ad9c59659669c6aa19528⟩))
noncomputable def moves8_part_2728 : MoveTable := (.node moves8_part_2726 moves8_part_2727)
noncomputable def moves8_part_2729 : MoveTable := (.node moves8_part_2725 moves8_part_2728)
noncomputable def moves8_part_2730 : MoveTable := (.node moves8_part_2722 moves8_part_2729)
noncomputable def moves8_part_2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2733 : MoveTable := (.node moves8_part_2731 moves8_part_2732)
noncomputable def moves8_part_2734 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2736 : MoveTable := (.node moves8_part_2734 moves8_part_2735)
noncomputable def moves8_part_2737 : MoveTable := (.node moves8_part_2733 moves8_part_2736)
noncomputable def moves8_part_2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2740 : MoveTable := (.node moves8_part_2738 moves8_part_2739)
noncomputable def moves8_part_2741 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2743 : MoveTable := (.node moves8_part_2741 moves8_part_2742)
noncomputable def moves8_part_2744 : MoveTable := (.node moves8_part_2740 moves8_part_2743)
noncomputable def moves8_part_2745 : MoveTable := (.node moves8_part_2737 moves8_part_2744)
noncomputable def moves8_part_2746 : MoveTable := (.node moves8_part_2730 moves8_part_2745)
noncomputable def moves8_part_2747 : MoveTable := (.node moves8_part_2715 moves8_part_2746)
noncomputable def moves8_part_2748 : MoveTable := (.leaf (⟨10, 0, (18, 0, 0), ((21, 20, 0), (20,
    -21, 0), (0,
    0, 29)), 0xb4, 0x2c053, 0x2a18d0c1323829510e36792e652e6e, 0⟩))
noncomputable def moves8_part_2749 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0),
    ((21, 0, 20), (0, 29, 0), (20, 0, -21)), 0x6c, 0x2c053, 0x651560a1c224477054d22a4ef6c26b,
    0⟩))
noncomputable def moves8_part_2750 : MoveTable := (.node moves8_part_2748 moves8_part_2749)
noncomputable def moves8_part_2751 : MoveTable := (.leaf (⟨9, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c,
    0x2c419, 0x33d42aaeee98247b16244c28c68d01, 0⟩))
noncomputable def moves8_part_2752 : MoveTable := (.leaf (⟨7, 0, (18, 0, 0), ((21, -20, 0), (20,
    21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x23cd75a9d318ad101eb4415ac80649, 0⟩))
noncomputable def moves8_part_2753 : MoveTable := (.node moves8_part_2751 moves8_part_2752)
noncomputable def moves8_part_2754 : MoveTable := (.node moves8_part_2750 moves8_part_2753)
noncomputable def moves8_part_2755 : MoveTable := (.leaf (⟨0, 10, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x2cae6450206d84c9c12a590713b9f5, 0⟩))
noncomputable def moves8_part_2756 : MoveTable := (.leaf (⟨8, 6, (19, 0, 0), ((-3, -24, 16), (-16,
    -12,
    -21), (-24, 11, 12)), 0x63, 0x1942c, 0x7588c3d5405a2f30b5f228d30a08d1, 0⟩))
noncomputable def moves8_part_2757 : MoveTable := (.node moves8_part_2755 moves8_part_2756)
noncomputable def moves8_part_2758 : MoveTable := (.leaf (⟨11, 10, (10, 0, 0), ((3, 16, 24), (-24,
    -12, 11), (16, -21, 12)), 0xd2, 0x13a21,
    0x746a47ace3541336584da181209517, 0⟩))
noncomputable def moves8_part_2759 : MoveTable := (.leaf (⟨2, 8, (19, 0, 0), ((-3, -16, 24), (16,
    -21,
    -12), (-24, -12, -11)), 0x4b, 0x8953, 0x616979003382903719a2ad96f3c524, 0⟩))
noncomputable def moves8_part_2760 : MoveTable := (.node moves8_part_2758 moves8_part_2759)
noncomputable def moves8_part_2761 : MoveTable := (.node moves8_part_2757 moves8_part_2760)
noncomputable def moves8_part_2762 : MoveTable := (.node moves8_part_2754 moves8_part_2761)
noncomputable def moves8_part_2763 : MoveTable := (.leaf (⟨3, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0xcea711a0b8bdc5ba68ab347243080, 0⟩))
noncomputable def moves8_part_2764 : MoveTable := (.leaf (⟨9, 7, (10, 0, 0), ((3, -16, -24), (16,
    21,
    -12), (-24, 12, -11)), 0x4b, 0x1a14c, 0x8c988b006a0b4ae4dc8b13e133d686, 0⟩))
noncomputable def moves8_part_2765 : MoveTable := (.node moves8_part_2763 moves8_part_2764)
noncomputable def moves8_part_2766 : MoveTable := (.leaf (⟨4, 10, (10, 0, 0), ((3, -24, 16), (-24,
    -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x22e2371eaf84d49b3582914d7a2001, 0⟩))
noncomputable def moves8_part_2767 : MoveTable := (.leaf (⟨4, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12,
    21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x9502c994174406a6b8463ad3525a2f, 0⟩))
noncomputable def moves8_part_2768 : MoveTable := (.node moves8_part_2766 moves8_part_2767)
noncomputable def moves8_part_2769 : MoveTable := (.node moves8_part_2765 moves8_part_2768)
noncomputable def moves8_part_2770 : MoveTable := (.leaf (⟨10, 12, (8, 0, 0), ((11, -24, -12), (-24,
    -3, -16), (-12, -16, 21)), 0xd8, 0xc4e8,
    0x59453a321120552bb40740ecf355c9, 0⟩))
noncomputable def moves8_part_2771 : MoveTable := (.leaf (⟨7, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16,
    21), (24, 3, -16)), 0xb1, 0x28711, 0x53680221f1ac84971ed328ccbb8590, 0⟩))
noncomputable def moves8_part_2772 : MoveTable := (.node moves8_part_2770 moves8_part_2771)
noncomputable def moves8_part_2773 : MoveTable := (.leaf (⟨7,
    17, (8, 0, 0), ((11, -12, -24), (12, -21, 16), (24, 16, 3)), 0x27, 0x2b214,
    0x3add64b263aaa45051b14189713c30, 0⟩))
noncomputable def moves8_part_2774 : MoveTable := (.leaf (⟨4, 17, (21, 0, 0), ((-11, 12, -24), (-12,
    21,
    16), (-24, -16, 3)), 0x8d, 0x1d284, 0xc04f25d066c414916aa98d2c758eb, 0⟩))
noncomputable def moves8_part_2775 : MoveTable := (.node moves8_part_2773 moves8_part_2774)
noncomputable def moves8_part_2776 : MoveTable := (.node moves8_part_2772 moves8_part_2775)
noncomputable def moves8_part_2777 : MoveTable := (.node moves8_part_2769 moves8_part_2776)
noncomputable def moves8_part_2778 : MoveTable := (.node moves8_part_2762 moves8_part_2777)
noncomputable def moves8_part_2779 : MoveTable := (.leaf (⟨4, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b,
    0x15843, 0x2aa6769a82b924c5c43648eaf72010, 0⟩))
noncomputable def moves8_part_2780 : MoveTable := (.leaf (⟨6, 16, (21, 0, 0), ((-11, -12, -24),
    (-12, -21, 16), (24, -16, -3)), 0x8d, 0x23a42, 0xa954f021b1991833ac5635d340ca0e, 0⟩))
noncomputable def moves8_part_2781 : MoveTable := (.node moves8_part_2779 moves8_part_2780)
noncomputable def moves8_part_2782 : MoveTable := (.leaf (⟨6, 17, (8, 0, 0), ((11, 24, -12), (12,
    -16, -21), (24, -3, 16)), 0xb1, 0x2b460,
    0xb31633cdc9516b2a440dbbcd040482, 0⟩))
noncomputable def moves8_part_2783 : MoveTable := (.leaf (⟨11, 17, (21, 0, 0), ((-11, -24, -12),
    (-12,
    16, -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x20901342ef03691ac945724f358ecc, 0⟩))
noncomputable def moves8_part_2784 : MoveTable := (.node moves8_part_2782 moves8_part_2783)
noncomputable def moves8_part_2785 : MoveTable := (.node moves8_part_2781 moves8_part_2784)
noncomputable def moves8_part_2786 : MoveTable := (.leaf (⟨10, 20, (18, 0, 0), ((21, -16, -12),
    (-16, -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x4d056010cb3a8a383ae17c5b265513, 0⟩))
noncomputable def moves8_part_2787 : MoveTable := (.leaf (⟨7, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3,
    -24), (-12, -24, -11)), 0xb4, 0x14741, 0x71543591270dcc89d62c836d2a01e2, 0⟩))
noncomputable def moves8_part_2788 : MoveTable := (.node moves8_part_2786 moves8_part_2787)
noncomputable def moves8_part_2789 : MoveTable := (.leaf (⟨6, 21, (11, 0, 0), ((-21, 12, 16), (16,
    24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x190a77254bba026ab271901a283ed4, 0⟩))
noncomputable def moves8_part_2790 : MoveTable := (.leaf (⟨3, 27, (18, 0, 0), ((21, -12, 16), (16,
    24,
    -3), (12, -11, -24)), 0x9c, 0x2a644, 0x3942a44c711008985ccd7b96ca5a55, 0⟩))
noncomputable def moves8_part_2791 : MoveTable := (.node moves8_part_2789 moves8_part_2790)
noncomputable def moves8_part_2792 : MoveTable := (.node moves8_part_2788 moves8_part_2791)
noncomputable def moves8_part_2793 : MoveTable := (.node moves8_part_2785 moves8_part_2792)
noncomputable def moves8_part_2794 : MoveTable := (.leaf (⟨9, 24, (11, 0, 0), ((-21, -12, 16), (-12,
    -11, -24), (16, -24, 3)), 0x6c,
    0x2b881, 0xa9ee9414c45806178a93b46506a98e, 0⟩))
noncomputable def moves8_part_2795 : MoveTable := (.leaf (⟨1, 20, (11, 0, 0), ((-21, -12, -16),
    (16, -24, -3), (12, 11, -24)), 0x36, 0xd898, 0x6b1e88ce5585dc13954310126a2ec4, 0⟩))
noncomputable def moves8_part_2796 : MoveTable := (.node moves8_part_2794 moves8_part_2795)
noncomputable def moves8_part_2797 : MoveTable := (.leaf (⟨0, 21, (11, 0, 0), ((-21, -16, 12), (16,
    -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x3a48b1a8ae41ae1646b313c14959b0, 0⟩))
noncomputable def moves8_part_2798 : MoveTable := (.leaf (⟨7, 22, (18, 0, 0), ((21, 16, 12), (-12,
    24,
    -11), (-16, 3, 24)), 0x2d, 0x2074a, 0x652d525ccd8c1d2989450bc0b3a468, 0⟩))
noncomputable def moves8_part_2799 : MoveTable := (.node moves8_part_2797 moves8_part_2798)
noncomputable def moves8_part_2800 : MoveTable := (.node moves8_part_2796 moves8_part_2799)
noncomputable def moves8_part_2801 : MoveTable := (.leaf (⟨11, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)), 0x4e, 0x2521a,
    0x3b98323da095a3531441bad53a2510, 0⟩))
noncomputable def moves8_part_2802 : MoveTable := (.leaf (⟨10, 29, (0, 11, 0), ((29, 0, 0), (0, -21,
    20),
    (0, 20, 21)), 0xd8, 0x25650, 0x6082e698af8527721c0354a2b45aa9, 0⟩))
noncomputable def moves8_part_2803 : MoveTable := (.node moves8_part_2801 moves8_part_2802)
noncomputable def moves8_part_2804 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2806 : MoveTable := (.node moves8_part_2804 moves8_part_2805)
noncomputable def moves8_part_2807 : MoveTable := (.node moves8_part_2803 moves8_part_2806)
noncomputable def moves8_part_2808 : MoveTable := (.node moves8_part_2800 moves8_part_2807)
noncomputable def moves8_part_2809 : MoveTable := (.node moves8_part_2793 moves8_part_2808)
noncomputable def moves8_part_2810 : MoveTable := (.node moves8_part_2778 moves8_part_2809)
noncomputable def moves8_part_2811 : MoveTable := (.node moves8_part_2747 moves8_part_2810)
noncomputable def moves8_part_2812 : MoveTable := (.node moves8_part_2684 moves8_part_2811)
noncomputable def moves8_part_2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2, 1, -2)), 0, 0x86ac,
    0x1a60c94c555209433ece0ac0dbc4e5, 0x2b87c25c69ba41647adbaec28509059748cd47⟩))
noncomputable def moves8_part_2814 : MoveTable := (.leaf (⟨4, 2,
    (2, 0, 0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115,
    0xb50c08a20e3aeeaa95ed990620a64c, 0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
noncomputable def moves8_part_2815 : MoveTable := (.node moves8_part_2813 moves8_part_2814)
noncomputable def moves8_part_2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, -2, 2), (-2, -1,
    -2), (2, -2, -1)), 0, 0xb82a,
    0x4898494c23695f552ee7401d485a26, 0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
noncomputable def moves8_part_2817 : MoveTable := (.leaf (⟨5, 0,
    (1, 0, 0), ((1, 2, 2), (-2, 2, -1), (-2, -1, 2)), 0, 0x8953, 0xa8a7264123a110a759e629e3768161,
    0x2b8274cde4a0f65ddbd0f22a2ec04a0253aa71⟩))
noncomputable def moves8_part_2818 : MoveTable := (.node moves8_part_2816 moves8_part_2817)
noncomputable def moves8_part_2819 : MoveTable := (.node moves8_part_2815 moves8_part_2818)
noncomputable def moves8_part_2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2822 : MoveTable := (.node moves8_part_2820 moves8_part_2821)
noncomputable def moves8_part_2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2825 : MoveTable := (.node moves8_part_2823 moves8_part_2824)
noncomputable def moves8_part_2826 : MoveTable := (.node moves8_part_2822 moves8_part_2825)
noncomputable def moves8_part_2827 : MoveTable := (.node moves8_part_2819 moves8_part_2826)
noncomputable def moves8_part_2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2830 : MoveTable := (.node moves8_part_2828 moves8_part_2829)
noncomputable def moves8_part_2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2833 : MoveTable := (.node moves8_part_2831 moves8_part_2832)
noncomputable def moves8_part_2834 : MoveTable := (.node moves8_part_2830 moves8_part_2833)
noncomputable def moves8_part_2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2837 : MoveTable := (.node moves8_part_2835 moves8_part_2836)
noncomputable def moves8_part_2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_2840 : MoveTable := (.node moves8_part_2838 moves8_part_2839)
noncomputable def moves8_part_2841 : MoveTable := (.node moves8_part_2837 moves8_part_2840)
noncomputable def moves8_part_2842 : MoveTable := (.node moves8_part_2834 moves8_part_2841)
noncomputable def moves8_part_2843 : MoveTable := (.node moves8_part_2827 moves8_part_2842)
noncomputable def moves8_part_2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2846 : MoveTable := (.node moves8_part_2844 moves8_part_2845)
noncomputable def moves8_part_2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2849 : MoveTable := (.node moves8_part_2847 moves8_part_2848)
noncomputable def moves8_part_2850 : MoveTable := (.node moves8_part_2846 moves8_part_2849)
noncomputable def moves8_part_2851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2853 : MoveTable := (.node moves8_part_2851 moves8_part_2852)
noncomputable def moves8_part_2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2856 : MoveTable := (.node moves8_part_2854 moves8_part_2855)
noncomputable def moves8_part_2857 : MoveTable := (.node moves8_part_2853 moves8_part_2856)
noncomputable def moves8_part_2858 : MoveTable := (.node moves8_part_2850 moves8_part_2857)
noncomputable def moves8_part_2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2861 : MoveTable := (.node moves8_part_2859 moves8_part_2860)
noncomputable def moves8_part_2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2864 : MoveTable := (.node moves8_part_2862 moves8_part_2863)
noncomputable def moves8_part_2865 : MoveTable := (.node moves8_part_2861 moves8_part_2864)
noncomputable def moves8_part_2866 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2868 : MoveTable := (.node moves8_part_2866 moves8_part_2867)
noncomputable def moves8_part_2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2871 : MoveTable := (.node moves8_part_2869 moves8_part_2870)
noncomputable def moves8_part_2872 : MoveTable := (.node moves8_part_2868 moves8_part_2871)
noncomputable def moves8_part_2873 : MoveTable := (.node moves8_part_2865 moves8_part_2872)
noncomputable def moves8_part_2874 : MoveTable := (.node moves8_part_2858 moves8_part_2873)
noncomputable def moves8_part_2875 : MoveTable := (.node moves8_part_2843 moves8_part_2874)
noncomputable def moves8_part_2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x8946e02ae9351a45ca020beccaa0f3,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
noncomputable def moves8_part_2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x4326f386b614a0b251a653925bc403,
    0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
noncomputable def moves8_part_2878 : MoveTable := (.node moves8_part_2876 moves8_part_2877)
noncomputable def moves8_part_2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4),
    (-4, 0, -3), (0, 5, 0)), 0x9c, 0, 0x8c8c0651eb45ea50ba6321ed0129a9,
    0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
noncomputable def moves8_part_2880 : MoveTable := (.leaf (⟨11, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0x715b24dae48a8338080f3558740d74,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
noncomputable def moves8_part_2881 : MoveTable := (.node moves8_part_2879 moves8_part_2880)
noncomputable def moves8_part_2882 : MoveTable := (.node moves8_part_2878 moves8_part_2881)
noncomputable def moves8_part_2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x821349a97773d8d8cab628ce130082,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
noncomputable def moves8_part_2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)), 0x1b, 0, 0x443214c7b4ab16bd8e552e85c269,
    0x3bc014c20a543442645b1e7a3a57c363badb3a⟩))
noncomputable def moves8_part_2885 : MoveTable := (.node moves8_part_2883 moves8_part_2884)
noncomputable def moves8_part_2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_2888 : MoveTable := (.node moves8_part_2886 moves8_part_2887)
noncomputable def moves8_part_2889 : MoveTable := (.node moves8_part_2885 moves8_part_2888)
noncomputable def moves8_part_2890 : MoveTable := (.node moves8_part_2882 moves8_part_2889)
noncomputable def moves8_part_2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2893 : MoveTable := (.node moves8_part_2891 moves8_part_2892)
noncomputable def moves8_part_2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2895 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2896 : MoveTable := (.node moves8_part_2894 moves8_part_2895)
noncomputable def moves8_part_2897 : MoveTable := (.node moves8_part_2893 moves8_part_2896)
noncomputable def moves8_part_2898 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2900 : MoveTable := (.node moves8_part_2898 moves8_part_2899)
noncomputable def moves8_part_2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2903 : MoveTable := (.node moves8_part_2901 moves8_part_2902)
noncomputable def moves8_part_2904 : MoveTable := (.node moves8_part_2900 moves8_part_2903)
noncomputable def moves8_part_2905 : MoveTable := (.node moves8_part_2897 moves8_part_2904)
noncomputable def moves8_part_2906 : MoveTable := (.node moves8_part_2890 moves8_part_2905)
noncomputable def moves8_part_2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_2909 : MoveTable := (.node moves8_part_2907 moves8_part_2908)
noncomputable def moves8_part_2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2912 : MoveTable := (.node moves8_part_2910 moves8_part_2911)
noncomputable def moves8_part_2913 : MoveTable := (.node moves8_part_2909 moves8_part_2912)
noncomputable def moves8_part_2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2915 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2916 : MoveTable := (.node moves8_part_2914 moves8_part_2915)
noncomputable def moves8_part_2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2919 : MoveTable := (.node moves8_part_2917 moves8_part_2918)
noncomputable def moves8_part_2920 : MoveTable := (.node moves8_part_2916 moves8_part_2919)
noncomputable def moves8_part_2921 : MoveTable := (.node moves8_part_2913 moves8_part_2920)
noncomputable def moves8_part_2922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2924 : MoveTable := (.node moves8_part_2922 moves8_part_2923)
noncomputable def moves8_part_2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2927 : MoveTable := (.node moves8_part_2925 moves8_part_2926)
noncomputable def moves8_part_2928 : MoveTable := (.node moves8_part_2924 moves8_part_2927)
noncomputable def moves8_part_2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2930 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2931 : MoveTable := (.node moves8_part_2929 moves8_part_2930)
noncomputable def moves8_part_2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2934 : MoveTable := (.node moves8_part_2932 moves8_part_2933)
noncomputable def moves8_part_2935 : MoveTable := (.node moves8_part_2931 moves8_part_2934)
noncomputable def moves8_part_2936 : MoveTable := (.node moves8_part_2928 moves8_part_2935)
noncomputable def moves8_part_2937 : MoveTable := (.node moves8_part_2921 moves8_part_2936)
noncomputable def moves8_part_2938 : MoveTable := (.node moves8_part_2906 moves8_part_2937)
noncomputable def moves8_part_2939 : MoveTable := (.node moves8_part_2875 moves8_part_2938)
noncomputable def moves8_part_2940 : MoveTable := (.leaf (⟨7, 2, (15,
    0, 0), ((-3, 22, 6), (18, 6, -13), (14, -3, 18)), 0x87, 0x1422b, 0,
    0x32f75e486c6a72515db2678031633682580b7c⟩))
noncomputable def moves8_part_2941 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, -14, 18), (6, 18,
    13), (-22, 3, 6)), 0x2d, 0x1ca0a, 0, 0x261cf6c38a990e6a8e4d6e2c49057b49b01d66⟩))
noncomputable def moves8_part_2942 : MoveTable := (.node moves8_part_2940 moves8_part_2941)
noncomputable def moves8_part_2943 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3, 18, 14), (6, -13,
    18), (-22, -6, 3)), 0x6c, 0x454b, 0,
    0x182017afb4f2e8eaa1e6366549b4bacf020d28⟩))
noncomputable def moves8_part_2944 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, 6, -22), (18,
    -13, -6), (14, 18, 3)), 0x6c, 0x140cd, 0, 0x32f6caae3de28b2a64c513d32c202b3431721b⟩))
noncomputable def moves8_part_2945 : MoveTable := (.node moves8_part_2943 moves8_part_2944)
noncomputable def moves8_part_2946 : MoveTable := (.node moves8_part_2942 moves8_part_2945)
noncomputable def moves8_part_2947 : MoveTable := (.leaf (⟨1, 6, (15, 0, 0), ((-3, -6, 22), (-14,
    18, 3), (18, 13, 6)), 0x9c, 0x4ad1, 0,
    0x2ac5b68495a2ee971b43d3a1660608ceabcf80⟩))
noncomputable def moves8_part_2948 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 18, 14), (22, -6,
    3), (6, 13, -18)), 0x63, 0x1422b, 0, 0x1e36ea159f5222e29c066d262d1bbc5c622827⟩))
noncomputable def moves8_part_2949 : MoveTable := (.node moves8_part_2947 moves8_part_2948)
noncomputable def moves8_part_2950 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3, 14, -18), (6, -18,
    -13), (22, 3, 6)), 0x2d, 0x1d284, 0,
    0x2428b5701df980da887d77dd158e226793a8c0⟩))
noncomputable def moves8_part_2951 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -22, -6), (18,
    -6, 13), (14, 3, -18)), 0xd2, 0x14741, 0, 0x32f3d62d44aeec4d36eaa84287461ad80e6c50⟩))
noncomputable def moves8_part_2952 : MoveTable := (.node moves8_part_2950 moves8_part_2951)
noncomputable def moves8_part_2953 : MoveTable := (.node moves8_part_2949 moves8_part_2952)
noncomputable def moves8_part_2954 : MoveTable := (.node moves8_part_2946 moves8_part_2953)
noncomputable def moves8_part_2955 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -18, -6), (-6, 3,
    -22), (18, 14, -3)),
    0x27, 0x282a3, 0, 0x302e8d6d3c0acaccd7750087c88ad643b4da3c⟩))
noncomputable def moves8_part_2956 : MoveTable := (.leaf (⟨5, 15, (16, 0, 0),
    ((13, -6, 18), (-6, -22, -3), (-18, 3, 14)), 0x1b, 0x202d5, 0,
    0x3213289c68e2c79c144cab6d944ed4f0bbf510⟩))
noncomputable def moves8_part_2957 : MoveTable := (.node moves8_part_2955 moves8_part_2956)
noncomputable def moves8_part_2958 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, -6, 18),
    (-6, 22, 3), (-18, -3, -14)), 0x1b, 0x23a42, 0, 0x2c29b812e2ca9ce9a6d8d1025d958855479fb8⟩))
noncomputable def moves8_part_2959 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13, 18, 6), (18,
    -14, 3), (-6, -3, 22)), 0xe4, 0x21558, 0,
    0x2a3721aa8245c286ccd1238c8377399f2ece8b⟩))
noncomputable def moves8_part_2960 : MoveTable := (.node moves8_part_2958 moves8_part_2959)
noncomputable def moves8_part_2961 : MoveTable := (.node moves8_part_2957 moves8_part_2960)
noncomputable def moves8_part_2962 : MoveTable := (.leaf (⟨10, 13, (16, 0, 0), ((13,
    6, 18), (18, 3, -14), (-6, 22, -3)), 0xd8, 0xca83, 0,
    0x756c1c247149b68b10e184d9f2f04ae69f574⟩))
noncomputable def moves8_part_2963 : MoveTable := (.leaf (⟨5, 8, (16, 0, 0), ((13, 18, -6), (-18,
    14,
    3), (-6, -3, -22)), 0x1b, 0xd423, 0, 0x1b340933bba20ae58552cf1df3542591e69a5⟩))
noncomputable def moves8_part_2964 : MoveTable := (.node moves8_part_2962 moves8_part_2963)
noncomputable def moves8_part_2965 : MoveTable := (.leaf (⟨9, 12, (7, 0, 0), ((-13, 18, -6), (-6, 3,
    22), (-18, -14, -3)), 0x27, 0x1c350, 0,
    0x56072657264b6ef28d40c36448abd2a13bf1d⟩))
noncomputable def moves8_part_2966 : MoveTable := (.leaf (⟨9, 9, (16, 0, 0), ((13, -6, -18), (-6,
    -22, 3), (18, -3, 14)), 0x1b, 0x545c, 0, 0x5859fa51b1b033aa09a2f4269e196d59b2791⟩))
noncomputable def moves8_part_2967 : MoveTable := (.node moves8_part_2965 moves8_part_2966)
noncomputable def moves8_part_2968 : MoveTable := (.node moves8_part_2964 moves8_part_2967)
noncomputable def moves8_part_2969 : MoveTable := (.node moves8_part_2961 moves8_part_2968)
noncomputable def moves8_part_2970 : MoveTable := (.node moves8_part_2954 moves8_part_2969)
noncomputable def moves8_part_2971 : MoveTable := (.leaf (⟨3, 7, (8, 0, 0), ((3, 14, 18), (22, 3,
    -6), (6, -18, 13)), 0x4b,
    0x2205d, 0, 0x6f84da9d0abda00b6c4b9945d8e59b71510e1⟩))
noncomputable def moves8_part_2972 : MoveTable := (.leaf (⟨6, 2, (15, 0, 0), ((-3, -22,
    6), (18, -6, -13), (14, 3, 18)), 0x78, 0x22629, 0,
    0x1f9a9db1921d79e2c957494094da58c0ce0b70⟩))
noncomputable def moves8_part_2973 : MoveTable := (.node moves8_part_2971 moves8_part_2972)
noncomputable def moves8_part_2974 : MoveTable := (.leaf (⟨0, 2, (15, 0, 0), ((-3, -6, -22),
    (18, 13, -6), (14, -18, 3)), 0xc6, 0x22ac8, 0, 0x1f98a0f7ab9b24f714992cad0cac080cbdf202⟩))
noncomputable def moves8_part_2975 : MoveTable := (.leaf (⟨10, 4, (8, 0, 0), ((3, 18, -14), (6, 13,
    18), (-22, 6, 3)), 0x39, 0x23151, 0,
    0x33b472cec06aa2797d09d543f0496cad380cb⟩))
noncomputable def moves8_part_2976 : MoveTable := (.node moves8_part_2974 moves8_part_2975)
noncomputable def moves8_part_2977 : MoveTable := (.node moves8_part_2973 moves8_part_2976)
noncomputable def moves8_part_2978 : MoveTable := (.leaf (⟨7, 18, (8, 0, 0), ((3,
    -18, 14), (6, -13, -18), (22, 6, 3)), 0x39, 0x2b460, 0,
    0x5258e3c6e217a3c3bb7515613532e5c951c06⟩))
noncomputable def moves8_part_2979 : MoveTable := (.leaf (⟨7, 2, (15, 0, 0), ((-3, 6, 22), (18, -13,
    6), (14, 18, -3)), 0x93, 0x2205d, 0, 0x1f9935d5b9d1155893a63a9598016147a1439b⟩))
noncomputable def moves8_part_2980 : MoveTable := (.node moves8_part_2978 moves8_part_2979)
noncomputable def moves8_part_2981 : MoveTable := (.leaf (⟨1, 20, (15, 0, 0), ((-3, 22, -6), (18, 6,
    13), (-14, 3, 18)), 0x78, 0x29503, 0,
    0x1d8b3d33830d4a978b45f326806ad9c828e83d⟩))
noncomputable def moves8_part_2982 : MoveTable := (.leaf (⟨9, 3, (15, 0, 0), ((-3, 14, 18), (6, 18,
    -13), (-22, 3, -6)), 0x78, 0x20a99, 0, 0x4ced8192b9f3af23bd18386dd479428b19109⟩))
noncomputable def moves8_part_2983 : MoveTable := (.node moves8_part_2981 moves8_part_2982)
noncomputable def moves8_part_2984 : MoveTable := (.node moves8_part_2980 moves8_part_2983)
noncomputable def moves8_part_2985 : MoveTable := (.node moves8_part_2977 moves8_part_2984)
noncomputable def moves8_part_2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2988 : MoveTable := (.node moves8_part_2986 moves8_part_2987)
noncomputable def moves8_part_2989 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2991 : MoveTable := (.node moves8_part_2989 moves8_part_2990)
noncomputable def moves8_part_2992 : MoveTable := (.node moves8_part_2988 moves8_part_2991)
noncomputable def moves8_part_2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2995 : MoveTable := (.node moves8_part_2993 moves8_part_2994)
noncomputable def moves8_part_2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_2998 : MoveTable := (.node moves8_part_2996 moves8_part_2997)
noncomputable def moves8_part_2999 : MoveTable := (.node moves8_part_2995 moves8_part_2998)
noncomputable def moves8_part_3000 : MoveTable := (.node moves8_part_2992 moves8_part_2999)
noncomputable def moves8_part_3001 : MoveTable := (.node moves8_part_2985 moves8_part_3000)
noncomputable def moves8_part_3002 : MoveTable := (.node moves8_part_2970 moves8_part_3001)
noncomputable def moves8_part_3003 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0,
    0, 29)), 0x1e, 0x25650, 0xa352880583b44a49c807554d77b84b, 0⟩))
noncomputable def moves8_part_3004 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0),
    ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x75d75129e63c813244b60a06d65209,
    0⟩))
noncomputable def moves8_part_3005 : MoveTable := (.node moves8_part_3003 moves8_part_3004)
noncomputable def moves8_part_3006 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21, 0, 20), (0, 29,
    0), (-20, 0, -21)), 0x39,
    0x2c688, 0x13901b2a8cb8e2491aa05ce0d79d25, 0⟩))
noncomputable def moves8_part_3007 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21, 20, 0), (0,
    0, 29), (-20, -21, 0)), 0x2d, 0x254c1, 0x3b4b34adf001ab220e375058ea0ac8, 0⟩))
noncomputable def moves8_part_3008 : MoveTable := (.node moves8_part_3006 moves8_part_3007)
noncomputable def moves8_part_3009 : MoveTable := (.node moves8_part_3005 moves8_part_3008)
noncomputable def moves8_part_3010 : MoveTable := (.leaf (⟨5, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0xb80b36069250e08309cd7c6c4aa567, 0⟩))
noncomputable def moves8_part_3011 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x512cb901d563c419a507845a535e83, 0⟩))
noncomputable def moves8_part_3012 : MoveTable := (.node moves8_part_3010 moves8_part_3011)
noncomputable def moves8_part_3013 : MoveTable := (.leaf (⟨5,
    5, (10, 0, 0), ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2,
    0x6da43620044dd547c4ae984f530970, 0⟩))
noncomputable def moves8_part_3014 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21,
    -12), (24, 12, 11)), 0xe1, 0xbb10, 0x4d0a61c6020bdb25dd1321dcab0195, 0⟩))
noncomputable def moves8_part_3015 : MoveTable := (.node moves8_part_3013 moves8_part_3014)
noncomputable def moves8_part_3016 : MoveTable := (.node moves8_part_3012 moves8_part_3015)
noncomputable def moves8_part_3017 : MoveTable := (.node moves8_part_3009 moves8_part_3016)
noncomputable def moves8_part_3018 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0xb9471a40cd3a5130bc4c02ea472a56, 0⟩))
noncomputable def moves8_part_3019 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12,
    11), (-16, -21, 12)), 0x87, 0x13305, 0x19d6f2562e9a60a68accba0a1900d4, 0⟩))
noncomputable def moves8_part_3020 : MoveTable := (.node moves8_part_3018 moves8_part_3019)
noncomputable def moves8_part_3021 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, -24, 16), (16,
    -12, -21), (24, 11, 12)), 0xc9, 0x19942,
    0x2aa7612ce9dd0b93da18985482465, 0⟩))
noncomputable def moves8_part_3022 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 24, 16), (24,
    11,
    -12), (-16, 12, -21)), 0x93, 0x1a868, 0x68835e4560acd52613abdc788c8b, 0⟩))
noncomputable def moves8_part_3023 : MoveTable := (.node moves8_part_3021 moves8_part_3022)
noncomputable def moves8_part_3024 : MoveTable := (.node moves8_part_3020 moves8_part_3023)
noncomputable def moves8_part_3025 : MoveTable := (.leaf (⟨11, 14, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (-24, -3, -16)), 0xe4, 0x56a1,
    0x642e132ca3b4dc7126b27c488a014d, 0⟩))
noncomputable def moves8_part_3026 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, 24, -12), (-24,
    -3,
    16), (12, 16, 21)), 0xd8, 0x29503, 0x5b2e43a9b28d8c878eb0080a9989d4, 0⟩))
noncomputable def moves8_part_3027 : MoveTable := (.node moves8_part_3025 moves8_part_3026)
noncomputable def moves8_part_3028 : MoveTable := (.leaf (⟨11,
    12, (8, 0, 0), ((11, -12, -24), (-24, -16, -3), (-12, 21, -16)), 0xe4, 0x21685,
    0xabd23720d63b4179054464e2582e82, 0⟩))
noncomputable def moves8_part_3029 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, -12, 24), (-12,
    21,
    16), (-24, -16, 3)), 0x72, 0x545c, 0x35cac1c161758f3a8a49a114f6c408, 0⟩))
noncomputable def moves8_part_3030 : MoveTable := (.node moves8_part_3028 moves8_part_3029)
noncomputable def moves8_part_3031 : MoveTable := (.node moves8_part_3027 moves8_part_3030)
noncomputable def moves8_part_3032 : MoveTable := (.node moves8_part_3024 moves8_part_3031)
noncomputable def moves8_part_3033 : MoveTable := (.node moves8_part_3017 moves8_part_3032)
noncomputable def moves8_part_3034 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (12, 21, 16)), 0xe4,
    0xd898, 0x126807066580eaf458d15124c6acf7, 0⟩))
noncomputable def moves8_part_3035 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -12, -24),
    (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x8856d2299281dc01a4d52cd1715a8f, 0⟩))
noncomputable def moves8_part_3036 : MoveTable := (.node moves8_part_3034 moves8_part_3035)
noncomputable def moves8_part_3037 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, 24, -12), (-12,
    16, 21), (-24, 3, -16)), 0x4e, 0x282a3,
    0x8bd04051aa48a559d8ee8303759865, 0⟩))
noncomputable def moves8_part_3038 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3,
    16), (-12, 16, -21)), 0xd8, 0x14741, 0xb5df3a1448aa4c301dd0536416448b, 0⟩))
noncomputable def moves8_part_3039 : MoveTable := (.node moves8_part_3037 moves8_part_3038)
noncomputable def moves8_part_3040 : MoveTable := (.node moves8_part_3036 moves8_part_3039)
noncomputable def moves8_part_3041 : MoveTable := (.leaf (⟨6, 25, (18, 0, 0), ((21, -16, -12), (12,
    24, -11), (16, 3, 24)), 0x87, 0x232a8,
    0x706039466fab6f6124b45914041d86, 0⟩))
noncomputable def moves8_part_3042 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (16, 3, -24)), 0x78, 0x1d508, 0x541d1659b298a8f0806b2a48735517, 0⟩))
noncomputable def moves8_part_3043 : MoveTable := (.node moves8_part_3041 moves8_part_3042)
noncomputable def moves8_part_3044 : MoveTable := (.leaf (⟨6,
    25, (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x380c462d0aa24a2b36f588de19ba50, 0⟩))
noncomputable def moves8_part_3045 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, -12, 16), (-16,
    -24,
    3), (12, -11, -24)), 0x36, 0x2205d, 0xb520f68a409c6ac09ae852dc929c64, 0⟩))
noncomputable def moves8_part_3046 : MoveTable := (.node moves8_part_3044 moves8_part_3045)
noncomputable def moves8_part_3047 : MoveTable := (.node moves8_part_3043 moves8_part_3046)
noncomputable def moves8_part_3048 : MoveTable := (.node moves8_part_3040 moves8_part_3047)
noncomputable def moves8_part_3049 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, -12, 16), (-12,
    -11, -24), (16, -24, 3)), 0x6c,
    0x2b881, 0xa9ee9414c45806178a93b46506a98e, 0⟩))
noncomputable def moves8_part_3050 : MoveTable := (.leaf (⟨11, 27, (18, 0, 0), ((21, 12, 16),
    (16, -24, -3), (12, 11, -24)), 0xc9, 0x15843, 0x73d8bb52b2bc1a60092429d419a223, 0⟩))
noncomputable def moves8_part_3051 : MoveTable := (.node moves8_part_3049 moves8_part_3050)
noncomputable def moves8_part_3052 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, 16, -12), (-16,
    3, -24), (12, -24, -11)), 0x1e, 0x1422b,
    0x3a48b1a8ae41ae1646b313c14959b0, 0⟩))
noncomputable def moves8_part_3053 : MoveTable := (.leaf (⟨11, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24,
    11), (16, -3, -24)), 0xd2, 0x23151, 0x7ce321c02eb5db5a1522330e80288b, 0⟩))
noncomputable def moves8_part_3054 : MoveTable := (.node moves8_part_3052 moves8_part_3053)
noncomputable def moves8_part_3055 : MoveTable := (.node moves8_part_3051 moves8_part_3054)
noncomputable def moves8_part_3056 : MoveTable := (.leaf (⟨10, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    21), (0, 21, 20)), 0x4e, 0x2521a,
    0x3b98323da095a3531441bad53a2510, 0⟩))
noncomputable def moves8_part_3057 : MoveTable := (.leaf (⟨10, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20),
    (0, 20, 21)), 0x72, 0x2c053, 0x4ce0b45e8a09446ada3278c0e69c8c, 0⟩))
noncomputable def moves8_part_3058 : MoveTable := (.node moves8_part_3056 moves8_part_3057)
noncomputable def moves8_part_3059 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3061 : MoveTable := (.node moves8_part_3059 moves8_part_3060)
noncomputable def moves8_part_3062 : MoveTable := (.node moves8_part_3058 moves8_part_3061)
noncomputable def moves8_part_3063 : MoveTable := (.node moves8_part_3055 moves8_part_3062)
noncomputable def moves8_part_3064 : MoveTable := (.node moves8_part_3048 moves8_part_3063)
noncomputable def moves8_part_3065 : MoveTable := (.node moves8_part_3033 moves8_part_3064)
noncomputable def moves8_part_3066 : MoveTable := (.node moves8_part_3002 moves8_part_3065)
noncomputable def moves8_part_3067 : MoveTable := (.node moves8_part_2939 moves8_part_3066)
noncomputable def moves8_part_3068 : MoveTable := (.node moves8_part_2812 moves8_part_3067)
noncomputable def moves8_part_3069 : MoveTable := (.node moves8_part_2557 moves8_part_3068)
noncomputable def moves8_part_3070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3071 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3072 : MoveTable := (.node moves8_part_3070 moves8_part_3071)
noncomputable def moves8_part_3073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3075 : MoveTable := (.node moves8_part_3073 moves8_part_3074)
noncomputable def moves8_part_3076 : MoveTable := (.node moves8_part_3072 moves8_part_3075)
noncomputable def moves8_part_3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3079 : MoveTable := (.node moves8_part_3077 moves8_part_3078)
noncomputable def moves8_part_3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3082 : MoveTable := (.node moves8_part_3080 moves8_part_3081)
noncomputable def moves8_part_3083 : MoveTable := (.node moves8_part_3079 moves8_part_3082)
noncomputable def moves8_part_3084 : MoveTable := (.node moves8_part_3076 moves8_part_3083)
noncomputable def moves8_part_3085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3087 : MoveTable := (.node moves8_part_3085 moves8_part_3086)
noncomputable def moves8_part_3088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3090 : MoveTable := (.node moves8_part_3088 moves8_part_3089)
noncomputable def moves8_part_3091 : MoveTable := (.node moves8_part_3087 moves8_part_3090)
noncomputable def moves8_part_3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3094 : MoveTable := (.node moves8_part_3092 moves8_part_3093)
noncomputable def moves8_part_3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3097 : MoveTable := (.node moves8_part_3095 moves8_part_3096)
noncomputable def moves8_part_3098 : MoveTable := (.node moves8_part_3094 moves8_part_3097)
noncomputable def moves8_part_3099 : MoveTable := (.node moves8_part_3091 moves8_part_3098)
noncomputable def moves8_part_3100 : MoveTable := (.node moves8_part_3084 moves8_part_3099)
noncomputable def moves8_part_3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3103 : MoveTable := (.node moves8_part_3101 moves8_part_3102)
noncomputable def moves8_part_3104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3106 : MoveTable := (.node moves8_part_3104 moves8_part_3105)
noncomputable def moves8_part_3107 : MoveTable := (.node moves8_part_3103 moves8_part_3106)
noncomputable def moves8_part_3108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3110 : MoveTable := (.node moves8_part_3108 moves8_part_3109)
noncomputable def moves8_part_3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3113 : MoveTable := (.node moves8_part_3111 moves8_part_3112)
noncomputable def moves8_part_3114 : MoveTable := (.node moves8_part_3110 moves8_part_3113)
noncomputable def moves8_part_3115 : MoveTable := (.node moves8_part_3107 moves8_part_3114)
noncomputable def moves8_part_3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3118 : MoveTable := (.node moves8_part_3116 moves8_part_3117)
noncomputable def moves8_part_3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3120 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3121 : MoveTable := (.node moves8_part_3119 moves8_part_3120)
noncomputable def moves8_part_3122 : MoveTable := (.node moves8_part_3118 moves8_part_3121)
noncomputable def moves8_part_3123 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3125 : MoveTable := (.node moves8_part_3123 moves8_part_3124)
noncomputable def moves8_part_3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3128 : MoveTable := (.node moves8_part_3126 moves8_part_3127)
noncomputable def moves8_part_3129 : MoveTable := (.node moves8_part_3125 moves8_part_3128)
noncomputable def moves8_part_3130 : MoveTable := (.node moves8_part_3122 moves8_part_3129)
noncomputable def moves8_part_3131 : MoveTable := (.node moves8_part_3115 moves8_part_3130)
noncomputable def moves8_part_3132 : MoveTable := (.node moves8_part_3100 moves8_part_3131)
noncomputable def moves8_part_3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_3135 : MoveTable := (.node moves8_part_3133 moves8_part_3134)
noncomputable def moves8_part_3136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3138 : MoveTable := (.node moves8_part_3136 moves8_part_3137)
noncomputable def moves8_part_3139 : MoveTable := (.node moves8_part_3135 moves8_part_3138)
noncomputable def moves8_part_3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3141 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3142 : MoveTable := (.node moves8_part_3140 moves8_part_3141)
noncomputable def moves8_part_3143 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3145 : MoveTable := (.node moves8_part_3143 moves8_part_3144)
noncomputable def moves8_part_3146 : MoveTable := (.node moves8_part_3142 moves8_part_3145)
noncomputable def moves8_part_3147 : MoveTable := (.node moves8_part_3139 moves8_part_3146)
noncomputable def moves8_part_3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3150 : MoveTable := (.node moves8_part_3148 moves8_part_3149)
noncomputable def moves8_part_3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3153 : MoveTable := (.node moves8_part_3151 moves8_part_3152)
noncomputable def moves8_part_3154 : MoveTable := (.node moves8_part_3150 moves8_part_3153)
noncomputable def moves8_part_3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3156 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3157 : MoveTable := (.node moves8_part_3155 moves8_part_3156)
noncomputable def moves8_part_3158 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3160 : MoveTable := (.node moves8_part_3158 moves8_part_3159)
noncomputable def moves8_part_3161 : MoveTable := (.node moves8_part_3157 moves8_part_3160)
noncomputable def moves8_part_3162 : MoveTable := (.node moves8_part_3154 moves8_part_3161)
noncomputable def moves8_part_3163 : MoveTable := (.node moves8_part_3147 moves8_part_3162)
noncomputable def moves8_part_3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3166 : MoveTable := (.node moves8_part_3164 moves8_part_3165)
noncomputable def moves8_part_3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3169 : MoveTable := (.node moves8_part_3167 moves8_part_3168)
noncomputable def moves8_part_3170 : MoveTable := (.node moves8_part_3166 moves8_part_3169)
noncomputable def moves8_part_3171 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3172 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3173 : MoveTable := (.node moves8_part_3171 moves8_part_3172)
noncomputable def moves8_part_3174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3176 : MoveTable := (.node moves8_part_3174 moves8_part_3175)
noncomputable def moves8_part_3177 : MoveTable := (.node moves8_part_3173 moves8_part_3176)
noncomputable def moves8_part_3178 : MoveTable := (.node moves8_part_3170 moves8_part_3177)
noncomputable def moves8_part_3179 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3181 : MoveTable := (.node moves8_part_3179 moves8_part_3180)
noncomputable def moves8_part_3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3184 : MoveTable := (.node moves8_part_3182 moves8_part_3183)
noncomputable def moves8_part_3185 : MoveTable := (.node moves8_part_3181 moves8_part_3184)
noncomputable def moves8_part_3186 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3187 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3188 : MoveTable := (.node moves8_part_3186 moves8_part_3187)
noncomputable def moves8_part_3189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3191 : MoveTable := (.node moves8_part_3189 moves8_part_3190)
noncomputable def moves8_part_3192 : MoveTable := (.node moves8_part_3188 moves8_part_3191)
noncomputable def moves8_part_3193 : MoveTable := (.node moves8_part_3185 moves8_part_3192)
noncomputable def moves8_part_3194 : MoveTable := (.node moves8_part_3178 moves8_part_3193)
noncomputable def moves8_part_3195 : MoveTable := (.node moves8_part_3163 moves8_part_3194)
noncomputable def moves8_part_3196 : MoveTable := (.node moves8_part_3132 moves8_part_3195)
noncomputable def moves8_part_3197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3198 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3199 : MoveTable := (.node moves8_part_3197 moves8_part_3198)
noncomputable def moves8_part_3200 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3202 : MoveTable := (.node moves8_part_3200 moves8_part_3201)
noncomputable def moves8_part_3203 : MoveTable := (.node moves8_part_3199 moves8_part_3202)
noncomputable def moves8_part_3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3205 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3206 : MoveTable := (.node moves8_part_3204 moves8_part_3205)
noncomputable def moves8_part_3207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3208 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3209 : MoveTable := (.node moves8_part_3207 moves8_part_3208)
noncomputable def moves8_part_3210 : MoveTable := (.node moves8_part_3206 moves8_part_3209)
noncomputable def moves8_part_3211 : MoveTable := (.node moves8_part_3203 moves8_part_3210)
noncomputable def moves8_part_3212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3213 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3214 : MoveTable := (.node moves8_part_3212 moves8_part_3213)
noncomputable def moves8_part_3215 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3217 : MoveTable := (.node moves8_part_3215 moves8_part_3216)
noncomputable def moves8_part_3218 : MoveTable := (.node moves8_part_3214 moves8_part_3217)
noncomputable def moves8_part_3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3221 : MoveTable := (.node moves8_part_3219 moves8_part_3220)
noncomputable def moves8_part_3222 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3224 : MoveTable := (.node moves8_part_3222 moves8_part_3223)
noncomputable def moves8_part_3225 : MoveTable := (.node moves8_part_3221 moves8_part_3224)
noncomputable def moves8_part_3226 : MoveTable := (.node moves8_part_3218 moves8_part_3225)
noncomputable def moves8_part_3227 : MoveTable := (.node moves8_part_3211 moves8_part_3226)
noncomputable def moves8_part_3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3230 : MoveTable := (.node moves8_part_3228 moves8_part_3229)
noncomputable def moves8_part_3231 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3233 : MoveTable := (.node moves8_part_3231 moves8_part_3232)
noncomputable def moves8_part_3234 : MoveTable := (.node moves8_part_3230 moves8_part_3233)
noncomputable def moves8_part_3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3237 : MoveTable := (.node moves8_part_3235 moves8_part_3236)
noncomputable def moves8_part_3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3239 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3240 : MoveTable := (.node moves8_part_3238 moves8_part_3239)
noncomputable def moves8_part_3241 : MoveTable := (.node moves8_part_3237 moves8_part_3240)
noncomputable def moves8_part_3242 : MoveTable := (.node moves8_part_3234 moves8_part_3241)
noncomputable def moves8_part_3243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3245 : MoveTable := (.node moves8_part_3243 moves8_part_3244)
noncomputable def moves8_part_3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3248 : MoveTable := (.node moves8_part_3246 moves8_part_3247)
noncomputable def moves8_part_3249 : MoveTable := (.node moves8_part_3245 moves8_part_3248)
noncomputable def moves8_part_3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3252 : MoveTable := (.node moves8_part_3250 moves8_part_3251)
noncomputable def moves8_part_3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3254 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3255 : MoveTable := (.node moves8_part_3253 moves8_part_3254)
noncomputable def moves8_part_3256 : MoveTable := (.node moves8_part_3252 moves8_part_3255)
noncomputable def moves8_part_3257 : MoveTable := (.node moves8_part_3249 moves8_part_3256)
noncomputable def moves8_part_3258 : MoveTable := (.node moves8_part_3242 moves8_part_3257)
noncomputable def moves8_part_3259 : MoveTable := (.node moves8_part_3227 moves8_part_3258)
noncomputable def moves8_part_3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3261 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3262 : MoveTable := (.node moves8_part_3260 moves8_part_3261)
noncomputable def moves8_part_3263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3265 : MoveTable := (.node moves8_part_3263 moves8_part_3264)
noncomputable def moves8_part_3266 : MoveTable := (.node moves8_part_3262 moves8_part_3265)
noncomputable def moves8_part_3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3268 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3269 : MoveTable := (.node moves8_part_3267 moves8_part_3268)
noncomputable def moves8_part_3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3272 : MoveTable := (.node moves8_part_3270 moves8_part_3271)
noncomputable def moves8_part_3273 : MoveTable := (.node moves8_part_3269 moves8_part_3272)
noncomputable def moves8_part_3274 : MoveTable := (.node moves8_part_3266 moves8_part_3273)
noncomputable def moves8_part_3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3277 : MoveTable := (.node moves8_part_3275 moves8_part_3276)
noncomputable def moves8_part_3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3280 : MoveTable := (.node moves8_part_3278 moves8_part_3279)
noncomputable def moves8_part_3281 : MoveTable := (.node moves8_part_3277 moves8_part_3280)
noncomputable def moves8_part_3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3283 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3284 : MoveTable := (.node moves8_part_3282 moves8_part_3283)
noncomputable def moves8_part_3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3287 : MoveTable := (.node moves8_part_3285 moves8_part_3286)
noncomputable def moves8_part_3288 : MoveTable := (.node moves8_part_3284 moves8_part_3287)
noncomputable def moves8_part_3289 : MoveTable := (.node moves8_part_3281 moves8_part_3288)
noncomputable def moves8_part_3290 : MoveTable := (.node moves8_part_3274 moves8_part_3289)
noncomputable def moves8_part_3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3292 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3293 : MoveTable := (.node moves8_part_3291 moves8_part_3292)
noncomputable def moves8_part_3294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3295 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3296 : MoveTable := (.node moves8_part_3294 moves8_part_3295)
noncomputable def moves8_part_3297 : MoveTable := (.node moves8_part_3293 moves8_part_3296)
noncomputable def moves8_part_3298 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3299 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3300 : MoveTable := (.node moves8_part_3298 moves8_part_3299)
noncomputable def moves8_part_3301 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3303 : MoveTable := (.node moves8_part_3301 moves8_part_3302)
noncomputable def moves8_part_3304 : MoveTable := (.node moves8_part_3300 moves8_part_3303)
noncomputable def moves8_part_3305 : MoveTable := (.node moves8_part_3297 moves8_part_3304)
noncomputable def moves8_part_3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3307 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3308 : MoveTable := (.node moves8_part_3306 moves8_part_3307)
noncomputable def moves8_part_3309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3311 : MoveTable := (.node moves8_part_3309 moves8_part_3310)
noncomputable def moves8_part_3312 : MoveTable := (.node moves8_part_3308 moves8_part_3311)
noncomputable def moves8_part_3313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3314 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3315 : MoveTable := (.node moves8_part_3313 moves8_part_3314)
noncomputable def moves8_part_3316 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3318 : MoveTable := (.node moves8_part_3316 moves8_part_3317)
noncomputable def moves8_part_3319 : MoveTable := (.node moves8_part_3315 moves8_part_3318)
noncomputable def moves8_part_3320 : MoveTable := (.node moves8_part_3312 moves8_part_3319)
noncomputable def moves8_part_3321 : MoveTable := (.node moves8_part_3305 moves8_part_3320)
noncomputable def moves8_part_3322 : MoveTable := (.node moves8_part_3290 moves8_part_3321)
noncomputable def moves8_part_3323 : MoveTable := (.node moves8_part_3259 moves8_part_3322)
noncomputable def moves8_part_3324 : MoveTable := (.node moves8_part_3196 moves8_part_3323)
noncomputable def moves8_part_3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3326 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3327 : MoveTable := (.node moves8_part_3325 moves8_part_3326)
noncomputable def moves8_part_3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3330 : MoveTable := (.node moves8_part_3328 moves8_part_3329)
noncomputable def moves8_part_3331 : MoveTable := (.node moves8_part_3327 moves8_part_3330)
noncomputable def moves8_part_3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3334 : MoveTable := (.node moves8_part_3332 moves8_part_3333)
noncomputable def moves8_part_3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3337 : MoveTable := (.node moves8_part_3335 moves8_part_3336)
noncomputable def moves8_part_3338 : MoveTable := (.node moves8_part_3334 moves8_part_3337)
noncomputable def moves8_part_3339 : MoveTable := (.node moves8_part_3331 moves8_part_3338)
noncomputable def moves8_part_3340 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3341 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3342 : MoveTable := (.node moves8_part_3340 moves8_part_3341)
noncomputable def moves8_part_3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3345 : MoveTable := (.node moves8_part_3343 moves8_part_3344)
noncomputable def moves8_part_3346 : MoveTable := (.node moves8_part_3342 moves8_part_3345)
noncomputable def moves8_part_3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3349 : MoveTable := (.node moves8_part_3347 moves8_part_3348)
noncomputable def moves8_part_3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3352 : MoveTable := (.node moves8_part_3350 moves8_part_3351)
noncomputable def moves8_part_3353 : MoveTable := (.node moves8_part_3349 moves8_part_3352)
noncomputable def moves8_part_3354 : MoveTable := (.node moves8_part_3346 moves8_part_3353)
noncomputable def moves8_part_3355 : MoveTable := (.node moves8_part_3339 moves8_part_3354)
noncomputable def moves8_part_3356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3357 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3358 : MoveTable := (.node moves8_part_3356 moves8_part_3357)
noncomputable def moves8_part_3359 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3361 : MoveTable := (.node moves8_part_3359 moves8_part_3360)
noncomputable def moves8_part_3362 : MoveTable := (.node moves8_part_3358 moves8_part_3361)
noncomputable def moves8_part_3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3365 : MoveTable := (.node moves8_part_3363 moves8_part_3364)
noncomputable def moves8_part_3366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3368 : MoveTable := (.node moves8_part_3366 moves8_part_3367)
noncomputable def moves8_part_3369 : MoveTable := (.node moves8_part_3365 moves8_part_3368)
noncomputable def moves8_part_3370 : MoveTable := (.node moves8_part_3362 moves8_part_3369)
noncomputable def moves8_part_3371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3372 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3373 : MoveTable := (.node moves8_part_3371 moves8_part_3372)
noncomputable def moves8_part_3374 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3376 : MoveTable := (.node moves8_part_3374 moves8_part_3375)
noncomputable def moves8_part_3377 : MoveTable := (.node moves8_part_3373 moves8_part_3376)
noncomputable def moves8_part_3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3380 : MoveTable := (.node moves8_part_3378 moves8_part_3379)
noncomputable def moves8_part_3381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3383 : MoveTable := (.node moves8_part_3381 moves8_part_3382)
noncomputable def moves8_part_3384 : MoveTable := (.node moves8_part_3380 moves8_part_3383)
noncomputable def moves8_part_3385 : MoveTable := (.node moves8_part_3377 moves8_part_3384)
noncomputable def moves8_part_3386 : MoveTable := (.node moves8_part_3370 moves8_part_3385)
noncomputable def moves8_part_3387 : MoveTable := (.node moves8_part_3355 moves8_part_3386)
noncomputable def moves8_part_3388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3389 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3390 : MoveTable := (.node moves8_part_3388 moves8_part_3389)
noncomputable def moves8_part_3391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3393 : MoveTable := (.node moves8_part_3391 moves8_part_3392)
noncomputable def moves8_part_3394 : MoveTable := (.node moves8_part_3390 moves8_part_3393)
noncomputable def moves8_part_3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3397 : MoveTable := (.node moves8_part_3395 moves8_part_3396)
noncomputable def moves8_part_3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3400 : MoveTable := (.node moves8_part_3398 moves8_part_3399)
noncomputable def moves8_part_3401 : MoveTable := (.node moves8_part_3397 moves8_part_3400)
noncomputable def moves8_part_3402 : MoveTable := (.node moves8_part_3394 moves8_part_3401)
noncomputable def moves8_part_3403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3405 : MoveTable := (.node moves8_part_3403 moves8_part_3404)
noncomputable def moves8_part_3406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3407 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3408 : MoveTable := (.node moves8_part_3406 moves8_part_3407)
noncomputable def moves8_part_3409 : MoveTable := (.node moves8_part_3405 moves8_part_3408)
noncomputable def moves8_part_3410 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3412 : MoveTable := (.node moves8_part_3410 moves8_part_3411)
noncomputable def moves8_part_3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3415 : MoveTable := (.node moves8_part_3413 moves8_part_3414)
noncomputable def moves8_part_3416 : MoveTable := (.node moves8_part_3412 moves8_part_3415)
noncomputable def moves8_part_3417 : MoveTable := (.node moves8_part_3409 moves8_part_3416)
noncomputable def moves8_part_3418 : MoveTable := (.node moves8_part_3402 moves8_part_3417)
noncomputable def moves8_part_3419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3421 : MoveTable := (.node moves8_part_3419 moves8_part_3420)
noncomputable def moves8_part_3422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3423 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3424 : MoveTable := (.node moves8_part_3422 moves8_part_3423)
noncomputable def moves8_part_3425 : MoveTable := (.node moves8_part_3421 moves8_part_3424)
noncomputable def moves8_part_3426 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3428 : MoveTable := (.node moves8_part_3426 moves8_part_3427)
noncomputable def moves8_part_3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3430 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3431 : MoveTable := (.node moves8_part_3429 moves8_part_3430)
noncomputable def moves8_part_3432 : MoveTable := (.node moves8_part_3428 moves8_part_3431)
noncomputable def moves8_part_3433 : MoveTable := (.node moves8_part_3425 moves8_part_3432)
noncomputable def moves8_part_3434 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3436 : MoveTable := (.node moves8_part_3434 moves8_part_3435)
noncomputable def moves8_part_3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3438 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3439 : MoveTable := (.node moves8_part_3437 moves8_part_3438)
noncomputable def moves8_part_3440 : MoveTable := (.node moves8_part_3436 moves8_part_3439)
noncomputable def moves8_part_3441 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3443 : MoveTable := (.node moves8_part_3441 moves8_part_3442)
noncomputable def moves8_part_3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3445 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3446 : MoveTable := (.node moves8_part_3444 moves8_part_3445)
noncomputable def moves8_part_3447 : MoveTable := (.node moves8_part_3443 moves8_part_3446)
noncomputable def moves8_part_3448 : MoveTable := (.node moves8_part_3440 moves8_part_3447)
noncomputable def moves8_part_3449 : MoveTable := (.node moves8_part_3433 moves8_part_3448)
noncomputable def moves8_part_3450 : MoveTable := (.node moves8_part_3418 moves8_part_3449)
noncomputable def moves8_part_3451 : MoveTable := (.node moves8_part_3387 moves8_part_3450)
noncomputable def moves8_part_3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3454 : MoveTable := (.node moves8_part_3452 moves8_part_3453)
noncomputable def moves8_part_3455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3457 : MoveTable := (.node moves8_part_3455 moves8_part_3456)
noncomputable def moves8_part_3458 : MoveTable := (.node moves8_part_3454 moves8_part_3457)
noncomputable def moves8_part_3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3460 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3461 : MoveTable := (.node moves8_part_3459 moves8_part_3460)
noncomputable def moves8_part_3462 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3464 : MoveTable := (.node moves8_part_3462 moves8_part_3463)
noncomputable def moves8_part_3465 : MoveTable := (.node moves8_part_3461 moves8_part_3464)
noncomputable def moves8_part_3466 : MoveTable := (.node moves8_part_3458 moves8_part_3465)
noncomputable def moves8_part_3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3469 : MoveTable := (.node moves8_part_3467 moves8_part_3468)
noncomputable def moves8_part_3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3472 : MoveTable := (.node moves8_part_3470 moves8_part_3471)
noncomputable def moves8_part_3473 : MoveTable := (.node moves8_part_3469 moves8_part_3472)
noncomputable def moves8_part_3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3475 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3476 : MoveTable := (.node moves8_part_3474 moves8_part_3475)
noncomputable def moves8_part_3477 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3479 : MoveTable := (.node moves8_part_3477 moves8_part_3478)
noncomputable def moves8_part_3480 : MoveTable := (.node moves8_part_3476 moves8_part_3479)
noncomputable def moves8_part_3481 : MoveTable := (.node moves8_part_3473 moves8_part_3480)
noncomputable def moves8_part_3482 : MoveTable := (.node moves8_part_3466 moves8_part_3481)
noncomputable def moves8_part_3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3485 : MoveTable := (.node moves8_part_3483 moves8_part_3484)
noncomputable def moves8_part_3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3488 : MoveTable := (.node moves8_part_3486 moves8_part_3487)
noncomputable def moves8_part_3489 : MoveTable := (.node moves8_part_3485 moves8_part_3488)
noncomputable def moves8_part_3490 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3492 : MoveTable := (.node moves8_part_3490 moves8_part_3491)
noncomputable def moves8_part_3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3495 : MoveTable := (.node moves8_part_3493 moves8_part_3494)
noncomputable def moves8_part_3496 : MoveTable := (.node moves8_part_3492 moves8_part_3495)
noncomputable def moves8_part_3497 : MoveTable := (.node moves8_part_3489 moves8_part_3496)
noncomputable def moves8_part_3498 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3500 : MoveTable := (.node moves8_part_3498 moves8_part_3499)
noncomputable def moves8_part_3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3503 : MoveTable := (.node moves8_part_3501 moves8_part_3502)
noncomputable def moves8_part_3504 : MoveTable := (.node moves8_part_3500 moves8_part_3503)
noncomputable def moves8_part_3505 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3507 : MoveTable := (.node moves8_part_3505 moves8_part_3506)
noncomputable def moves8_part_3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3510 : MoveTable := (.node moves8_part_3508 moves8_part_3509)
noncomputable def moves8_part_3511 : MoveTable := (.node moves8_part_3507 moves8_part_3510)
noncomputable def moves8_part_3512 : MoveTable := (.node moves8_part_3504 moves8_part_3511)
noncomputable def moves8_part_3513 : MoveTable := (.node moves8_part_3497 moves8_part_3512)
noncomputable def moves8_part_3514 : MoveTable := (.node moves8_part_3482 moves8_part_3513)
noncomputable def moves8_part_3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3516 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3517 : MoveTable := (.node moves8_part_3515 moves8_part_3516)
noncomputable def moves8_part_3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3520 : MoveTable := (.node moves8_part_3518 moves8_part_3519)
noncomputable def moves8_part_3521 : MoveTable := (.node moves8_part_3517 moves8_part_3520)
noncomputable def moves8_part_3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3523 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3524 : MoveTable := (.node moves8_part_3522 moves8_part_3523)
noncomputable def moves8_part_3525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3527 : MoveTable := (.node moves8_part_3525 moves8_part_3526)
noncomputable def moves8_part_3528 : MoveTable := (.node moves8_part_3524 moves8_part_3527)
noncomputable def moves8_part_3529 : MoveTable := (.node moves8_part_3521 moves8_part_3528)
noncomputable def moves8_part_3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3531 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3532 : MoveTable := (.node moves8_part_3530 moves8_part_3531)
noncomputable def moves8_part_3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3535 : MoveTable := (.node moves8_part_3533 moves8_part_3534)
noncomputable def moves8_part_3536 : MoveTable := (.node moves8_part_3532 moves8_part_3535)
noncomputable def moves8_part_3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3539 : MoveTable := (.node moves8_part_3537 moves8_part_3538)
noncomputable def moves8_part_3540 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3542 : MoveTable := (.node moves8_part_3540 moves8_part_3541)
noncomputable def moves8_part_3543 : MoveTable := (.node moves8_part_3539 moves8_part_3542)
noncomputable def moves8_part_3544 : MoveTable := (.node moves8_part_3536 moves8_part_3543)
noncomputable def moves8_part_3545 : MoveTable := (.node moves8_part_3529 moves8_part_3544)
noncomputable def moves8_part_3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3547 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3548 : MoveTable := (.node moves8_part_3546 moves8_part_3547)
noncomputable def moves8_part_3549 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3551 : MoveTable := (.node moves8_part_3549 moves8_part_3550)
noncomputable def moves8_part_3552 : MoveTable := (.node moves8_part_3548 moves8_part_3551)
noncomputable def moves8_part_3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3555 : MoveTable := (.node moves8_part_3553 moves8_part_3554)
noncomputable def moves8_part_3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3558 : MoveTable := (.node moves8_part_3556 moves8_part_3557)
noncomputable def moves8_part_3559 : MoveTable := (.node moves8_part_3555 moves8_part_3558)
noncomputable def moves8_part_3560 : MoveTable := (.node moves8_part_3552 moves8_part_3559)
noncomputable def moves8_part_3561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3562 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3563 : MoveTable := (.node moves8_part_3561 moves8_part_3562)
noncomputable def moves8_part_3564 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3566 : MoveTable := (.node moves8_part_3564 moves8_part_3565)
noncomputable def moves8_part_3567 : MoveTable := (.node moves8_part_3563 moves8_part_3566)
noncomputable def moves8_part_3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3570 : MoveTable := (.node moves8_part_3568 moves8_part_3569)
noncomputable def moves8_part_3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3573 : MoveTable := (.node moves8_part_3571 moves8_part_3572)
noncomputable def moves8_part_3574 : MoveTable := (.node moves8_part_3570 moves8_part_3573)
noncomputable def moves8_part_3575 : MoveTable := (.node moves8_part_3567 moves8_part_3574)
noncomputable def moves8_part_3576 : MoveTable := (.node moves8_part_3560 moves8_part_3575)
noncomputable def moves8_part_3577 : MoveTable := (.node moves8_part_3545 moves8_part_3576)
noncomputable def moves8_part_3578 : MoveTable := (.node moves8_part_3514 moves8_part_3577)
noncomputable def moves8_part_3579 : MoveTable := (.node moves8_part_3451 moves8_part_3578)
noncomputable def moves8_part_3580 : MoveTable := (.node moves8_part_3324 moves8_part_3579)
noncomputable def moves8_part_3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3583 : MoveTable := (.node moves8_part_3581 moves8_part_3582)
noncomputable def moves8_part_3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3586 : MoveTable := (.node moves8_part_3584 moves8_part_3585)
noncomputable def moves8_part_3587 : MoveTable := (.node moves8_part_3583 moves8_part_3586)
noncomputable def moves8_part_3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3589 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3590 : MoveTable := (.node moves8_part_3588 moves8_part_3589)
noncomputable def moves8_part_3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3593 : MoveTable := (.node moves8_part_3591 moves8_part_3592)
noncomputable def moves8_part_3594 : MoveTable := (.node moves8_part_3590 moves8_part_3593)
noncomputable def moves8_part_3595 : MoveTable := (.node moves8_part_3587 moves8_part_3594)
noncomputable def moves8_part_3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3598 : MoveTable := (.node moves8_part_3596 moves8_part_3597)
noncomputable def moves8_part_3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3601 : MoveTable := (.node moves8_part_3599 moves8_part_3600)
noncomputable def moves8_part_3602 : MoveTable := (.node moves8_part_3598 moves8_part_3601)
noncomputable def moves8_part_3603 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3604 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3605 : MoveTable := (.node moves8_part_3603 moves8_part_3604)
noncomputable def moves8_part_3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3608 : MoveTable := (.node moves8_part_3606 moves8_part_3607)
noncomputable def moves8_part_3609 : MoveTable := (.node moves8_part_3605 moves8_part_3608)
noncomputable def moves8_part_3610 : MoveTable := (.node moves8_part_3602 moves8_part_3609)
noncomputable def moves8_part_3611 : MoveTable := (.node moves8_part_3595 moves8_part_3610)
noncomputable def moves8_part_3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3614 : MoveTable := (.node moves8_part_3612 moves8_part_3613)
noncomputable def moves8_part_3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3617 : MoveTable := (.node moves8_part_3615 moves8_part_3616)
noncomputable def moves8_part_3618 : MoveTable := (.node moves8_part_3614 moves8_part_3617)
noncomputable def moves8_part_3619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3621 : MoveTable := (.node moves8_part_3619 moves8_part_3620)
noncomputable def moves8_part_3622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3624 : MoveTable := (.node moves8_part_3622 moves8_part_3623)
noncomputable def moves8_part_3625 : MoveTable := (.node moves8_part_3621 moves8_part_3624)
noncomputable def moves8_part_3626 : MoveTable := (.node moves8_part_3618 moves8_part_3625)
noncomputable def moves8_part_3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3629 : MoveTable := (.node moves8_part_3627 moves8_part_3628)
noncomputable def moves8_part_3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3632 : MoveTable := (.node moves8_part_3630 moves8_part_3631)
noncomputable def moves8_part_3633 : MoveTable := (.node moves8_part_3629 moves8_part_3632)
noncomputable def moves8_part_3634 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3635 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3636 : MoveTable := (.node moves8_part_3634 moves8_part_3635)
noncomputable def moves8_part_3637 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3639 : MoveTable := (.node moves8_part_3637 moves8_part_3638)
noncomputable def moves8_part_3640 : MoveTable := (.node moves8_part_3636 moves8_part_3639)
noncomputable def moves8_part_3641 : MoveTable := (.node moves8_part_3633 moves8_part_3640)
noncomputable def moves8_part_3642 : MoveTable := (.node moves8_part_3626 moves8_part_3641)
noncomputable def moves8_part_3643 : MoveTable := (.node moves8_part_3611 moves8_part_3642)
noncomputable def moves8_part_3644 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3646 : MoveTable := (.node moves8_part_3644 moves8_part_3645)
noncomputable def moves8_part_3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3649 : MoveTable := (.node moves8_part_3647 moves8_part_3648)
noncomputable def moves8_part_3650 : MoveTable := (.node moves8_part_3646 moves8_part_3649)
noncomputable def moves8_part_3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3653 : MoveTable := (.node moves8_part_3651 moves8_part_3652)
noncomputable def moves8_part_3654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3656 : MoveTable := (.node moves8_part_3654 moves8_part_3655)
noncomputable def moves8_part_3657 : MoveTable := (.node moves8_part_3653 moves8_part_3656)
noncomputable def moves8_part_3658 : MoveTable := (.node moves8_part_3650 moves8_part_3657)
noncomputable def moves8_part_3659 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3661 : MoveTable := (.node moves8_part_3659 moves8_part_3660)
noncomputable def moves8_part_3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3664 : MoveTable := (.node moves8_part_3662 moves8_part_3663)
noncomputable def moves8_part_3665 : MoveTable := (.node moves8_part_3661 moves8_part_3664)
noncomputable def moves8_part_3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3668 : MoveTable := (.node moves8_part_3666 moves8_part_3667)
noncomputable def moves8_part_3669 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3671 : MoveTable := (.node moves8_part_3669 moves8_part_3670)
noncomputable def moves8_part_3672 : MoveTable := (.node moves8_part_3668 moves8_part_3671)
noncomputable def moves8_part_3673 : MoveTable := (.node moves8_part_3665 moves8_part_3672)
noncomputable def moves8_part_3674 : MoveTable := (.node moves8_part_3658 moves8_part_3673)
noncomputable def moves8_part_3675 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3677 : MoveTable := (.node moves8_part_3675 moves8_part_3676)
noncomputable def moves8_part_3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_3680 : MoveTable := (.node moves8_part_3678 moves8_part_3679)
noncomputable def moves8_part_3681 : MoveTable := (.node moves8_part_3677 moves8_part_3680)
noncomputable def moves8_part_3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3684 : MoveTable := (.node moves8_part_3682 moves8_part_3683)
noncomputable def moves8_part_3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3686 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3687 : MoveTable := (.node moves8_part_3685 moves8_part_3686)
noncomputable def moves8_part_3688 : MoveTable := (.node moves8_part_3684 moves8_part_3687)
noncomputable def moves8_part_3689 : MoveTable := (.node moves8_part_3681 moves8_part_3688)
noncomputable def moves8_part_3690 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3692 : MoveTable := (.node moves8_part_3690 moves8_part_3691)
noncomputable def moves8_part_3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3695 : MoveTable := (.node moves8_part_3693 moves8_part_3694)
noncomputable def moves8_part_3696 : MoveTable := (.node moves8_part_3692 moves8_part_3695)
noncomputable def moves8_part_3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3699 : MoveTable := (.node moves8_part_3697 moves8_part_3698)
noncomputable def moves8_part_3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3701 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3702 : MoveTable := (.node moves8_part_3700 moves8_part_3701)
noncomputable def moves8_part_3703 : MoveTable := (.node moves8_part_3699 moves8_part_3702)
noncomputable def moves8_part_3704 : MoveTable := (.node moves8_part_3696 moves8_part_3703)
noncomputable def moves8_part_3705 : MoveTable := (.node moves8_part_3689 moves8_part_3704)
noncomputable def moves8_part_3706 : MoveTable := (.node moves8_part_3674 moves8_part_3705)
noncomputable def moves8_part_3707 : MoveTable := (.node moves8_part_3643 moves8_part_3706)
noncomputable def moves8_part_3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3709 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3710 : MoveTable := (.node moves8_part_3708 moves8_part_3709)
noncomputable def moves8_part_3711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3713 : MoveTable := (.node moves8_part_3711 moves8_part_3712)
noncomputable def moves8_part_3714 : MoveTable := (.node moves8_part_3710 moves8_part_3713)
noncomputable def moves8_part_3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3717 : MoveTable := (.node moves8_part_3715 moves8_part_3716)
noncomputable def moves8_part_3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3720 : MoveTable := (.node moves8_part_3718 moves8_part_3719)
noncomputable def moves8_part_3721 : MoveTable := (.node moves8_part_3717 moves8_part_3720)
noncomputable def moves8_part_3722 : MoveTable := (.node moves8_part_3714 moves8_part_3721)
noncomputable def moves8_part_3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3725 : MoveTable := (.node moves8_part_3723 moves8_part_3724)
noncomputable def moves8_part_3726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3728 : MoveTable := (.node moves8_part_3726 moves8_part_3727)
noncomputable def moves8_part_3729 : MoveTable := (.node moves8_part_3725 moves8_part_3728)
noncomputable def moves8_part_3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3732 : MoveTable := (.node moves8_part_3730 moves8_part_3731)
noncomputable def moves8_part_3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3735 : MoveTable := (.node moves8_part_3733 moves8_part_3734)
noncomputable def moves8_part_3736 : MoveTable := (.node moves8_part_3732 moves8_part_3735)
noncomputable def moves8_part_3737 : MoveTable := (.node moves8_part_3729 moves8_part_3736)
noncomputable def moves8_part_3738 : MoveTable := (.node moves8_part_3722 moves8_part_3737)
noncomputable def moves8_part_3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3741 : MoveTable := (.node moves8_part_3739 moves8_part_3740)
noncomputable def moves8_part_3742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3743 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3744 : MoveTable := (.node moves8_part_3742 moves8_part_3743)
noncomputable def moves8_part_3745 : MoveTable := (.node moves8_part_3741 moves8_part_3744)
noncomputable def moves8_part_3746 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3748 : MoveTable := (.node moves8_part_3746 moves8_part_3747)
noncomputable def moves8_part_3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3751 : MoveTable := (.node moves8_part_3749 moves8_part_3750)
noncomputable def moves8_part_3752 : MoveTable := (.node moves8_part_3748 moves8_part_3751)
noncomputable def moves8_part_3753 : MoveTable := (.node moves8_part_3745 moves8_part_3752)
noncomputable def moves8_part_3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3756 : MoveTable := (.node moves8_part_3754 moves8_part_3755)
noncomputable def moves8_part_3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3758 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3759 : MoveTable := (.node moves8_part_3757 moves8_part_3758)
noncomputable def moves8_part_3760 : MoveTable := (.node moves8_part_3756 moves8_part_3759)
noncomputable def moves8_part_3761 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3763 : MoveTable := (.node moves8_part_3761 moves8_part_3762)
noncomputable def moves8_part_3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3766 : MoveTable := (.node moves8_part_3764 moves8_part_3765)
noncomputable def moves8_part_3767 : MoveTable := (.node moves8_part_3763 moves8_part_3766)
noncomputable def moves8_part_3768 : MoveTable := (.node moves8_part_3760 moves8_part_3767)
noncomputable def moves8_part_3769 : MoveTable := (.node moves8_part_3753 moves8_part_3768)
noncomputable def moves8_part_3770 : MoveTable := (.node moves8_part_3738 moves8_part_3769)
noncomputable def moves8_part_3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_3773 : MoveTable := (.node moves8_part_3771 moves8_part_3772)
noncomputable def moves8_part_3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3776 : MoveTable := (.node moves8_part_3774 moves8_part_3775)
noncomputable def moves8_part_3777 : MoveTable := (.node moves8_part_3773 moves8_part_3776)
noncomputable def moves8_part_3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3779 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3780 : MoveTable := (.node moves8_part_3778 moves8_part_3779)
noncomputable def moves8_part_3781 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3783 : MoveTable := (.node moves8_part_3781 moves8_part_3782)
noncomputable def moves8_part_3784 : MoveTable := (.node moves8_part_3780 moves8_part_3783)
noncomputable def moves8_part_3785 : MoveTable := (.node moves8_part_3777 moves8_part_3784)
noncomputable def moves8_part_3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3788 : MoveTable := (.node moves8_part_3786 moves8_part_3787)
noncomputable def moves8_part_3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3791 : MoveTable := (.node moves8_part_3789 moves8_part_3790)
noncomputable def moves8_part_3792 : MoveTable := (.node moves8_part_3788 moves8_part_3791)
noncomputable def moves8_part_3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3794 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3795 : MoveTable := (.node moves8_part_3793 moves8_part_3794)
noncomputable def moves8_part_3796 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3798 : MoveTable := (.node moves8_part_3796 moves8_part_3797)
noncomputable def moves8_part_3799 : MoveTable := (.node moves8_part_3795 moves8_part_3798)
noncomputable def moves8_part_3800 : MoveTable := (.node moves8_part_3792 moves8_part_3799)
noncomputable def moves8_part_3801 : MoveTable := (.node moves8_part_3785 moves8_part_3800)
noncomputable def moves8_part_3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3804 : MoveTable := (.node moves8_part_3802 moves8_part_3803)
noncomputable def moves8_part_3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3807 : MoveTable := (.node moves8_part_3805 moves8_part_3806)
noncomputable def moves8_part_3808 : MoveTable := (.node moves8_part_3804 moves8_part_3807)
noncomputable def moves8_part_3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3810 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3811 : MoveTable := (.node moves8_part_3809 moves8_part_3810)
noncomputable def moves8_part_3812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3814 : MoveTable := (.node moves8_part_3812 moves8_part_3813)
noncomputable def moves8_part_3815 : MoveTable := (.node moves8_part_3811 moves8_part_3814)
noncomputable def moves8_part_3816 : MoveTable := (.node moves8_part_3808 moves8_part_3815)
noncomputable def moves8_part_3817 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3819 : MoveTable := (.node moves8_part_3817 moves8_part_3818)
noncomputable def moves8_part_3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3822 : MoveTable := (.node moves8_part_3820 moves8_part_3821)
noncomputable def moves8_part_3823 : MoveTable := (.node moves8_part_3819 moves8_part_3822)
noncomputable def moves8_part_3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3825 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3826 : MoveTable := (.node moves8_part_3824 moves8_part_3825)
noncomputable def moves8_part_3827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3829 : MoveTable := (.node moves8_part_3827 moves8_part_3828)
noncomputable def moves8_part_3830 : MoveTable := (.node moves8_part_3826 moves8_part_3829)
noncomputable def moves8_part_3831 : MoveTable := (.node moves8_part_3823 moves8_part_3830)
noncomputable def moves8_part_3832 : MoveTable := (.node moves8_part_3816 moves8_part_3831)
noncomputable def moves8_part_3833 : MoveTable := (.node moves8_part_3801 moves8_part_3832)
noncomputable def moves8_part_3834 : MoveTable := (.node moves8_part_3770 moves8_part_3833)
noncomputable def moves8_part_3835 : MoveTable := (.node moves8_part_3707 moves8_part_3834)
noncomputable def moves8_part_3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3837 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3838 : MoveTable := (.node moves8_part_3836 moves8_part_3837)
noncomputable def moves8_part_3839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3841 : MoveTable := (.node moves8_part_3839 moves8_part_3840)
noncomputable def moves8_part_3842 : MoveTable := (.node moves8_part_3838 moves8_part_3841)
noncomputable def moves8_part_3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3845 : MoveTable := (.node moves8_part_3843 moves8_part_3844)
noncomputable def moves8_part_3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3848 : MoveTable := (.node moves8_part_3846 moves8_part_3847)
noncomputable def moves8_part_3849 : MoveTable := (.node moves8_part_3845 moves8_part_3848)
noncomputable def moves8_part_3850 : MoveTable := (.node moves8_part_3842 moves8_part_3849)
noncomputable def moves8_part_3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3853 : MoveTable := (.node moves8_part_3851 moves8_part_3852)
noncomputable def moves8_part_3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3856 : MoveTable := (.node moves8_part_3854 moves8_part_3855)
noncomputable def moves8_part_3857 : MoveTable := (.node moves8_part_3853 moves8_part_3856)
noncomputable def moves8_part_3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3860 : MoveTable := (.node moves8_part_3858 moves8_part_3859)
noncomputable def moves8_part_3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3863 : MoveTable := (.node moves8_part_3861 moves8_part_3862)
noncomputable def moves8_part_3864 : MoveTable := (.node moves8_part_3860 moves8_part_3863)
noncomputable def moves8_part_3865 : MoveTable := (.node moves8_part_3857 moves8_part_3864)
noncomputable def moves8_part_3866 : MoveTable := (.node moves8_part_3850 moves8_part_3865)
noncomputable def moves8_part_3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3869 : MoveTable := (.node moves8_part_3867 moves8_part_3868)
noncomputable def moves8_part_3870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3872 : MoveTable := (.node moves8_part_3870 moves8_part_3871)
noncomputable def moves8_part_3873 : MoveTable := (.node moves8_part_3869 moves8_part_3872)
noncomputable def moves8_part_3874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3876 : MoveTable := (.node moves8_part_3874 moves8_part_3875)
noncomputable def moves8_part_3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3879 : MoveTable := (.node moves8_part_3877 moves8_part_3878)
noncomputable def moves8_part_3880 : MoveTable := (.node moves8_part_3876 moves8_part_3879)
noncomputable def moves8_part_3881 : MoveTable := (.node moves8_part_3873 moves8_part_3880)
noncomputable def moves8_part_3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3884 : MoveTable := (.node moves8_part_3882 moves8_part_3883)
noncomputable def moves8_part_3885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3886 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3887 : MoveTable := (.node moves8_part_3885 moves8_part_3886)
noncomputable def moves8_part_3888 : MoveTable := (.node moves8_part_3884 moves8_part_3887)
noncomputable def moves8_part_3889 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3891 : MoveTable := (.node moves8_part_3889 moves8_part_3890)
noncomputable def moves8_part_3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3894 : MoveTable := (.node moves8_part_3892 moves8_part_3893)
noncomputable def moves8_part_3895 : MoveTable := (.node moves8_part_3891 moves8_part_3894)
noncomputable def moves8_part_3896 : MoveTable := (.node moves8_part_3888 moves8_part_3895)
noncomputable def moves8_part_3897 : MoveTable := (.node moves8_part_3881 moves8_part_3896)
noncomputable def moves8_part_3898 : MoveTable := (.node moves8_part_3866 moves8_part_3897)
noncomputable def moves8_part_3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
noncomputable def moves8_part_3901 : MoveTable := (.node moves8_part_3899 moves8_part_3900)
noncomputable def moves8_part_3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3904 : MoveTable := (.node moves8_part_3902 moves8_part_3903)
noncomputable def moves8_part_3905 : MoveTable := (.node moves8_part_3901 moves8_part_3904)
noncomputable def moves8_part_3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3908 : MoveTable := (.node moves8_part_3906 moves8_part_3907)
noncomputable def moves8_part_3909 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3911 : MoveTable := (.node moves8_part_3909 moves8_part_3910)
noncomputable def moves8_part_3912 : MoveTable := (.node moves8_part_3908 moves8_part_3911)
noncomputable def moves8_part_3913 : MoveTable := (.node moves8_part_3905 moves8_part_3912)
noncomputable def moves8_part_3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3916 : MoveTable := (.node moves8_part_3914 moves8_part_3915)
noncomputable def moves8_part_3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_3918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3919 : MoveTable := (.node moves8_part_3917 moves8_part_3918)
noncomputable def moves8_part_3920 : MoveTable := (.node moves8_part_3916 moves8_part_3919)
noncomputable def moves8_part_3921 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3922 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3923 : MoveTable := (.node moves8_part_3921 moves8_part_3922)
noncomputable def moves8_part_3924 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3926 : MoveTable := (.node moves8_part_3924 moves8_part_3925)
noncomputable def moves8_part_3927 : MoveTable := (.node moves8_part_3923 moves8_part_3926)
noncomputable def moves8_part_3928 : MoveTable := (.node moves8_part_3920 moves8_part_3927)
noncomputable def moves8_part_3929 : MoveTable := (.node moves8_part_3913 moves8_part_3928)
noncomputable def moves8_part_3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3932 : MoveTable := (.node moves8_part_3930 moves8_part_3931)
noncomputable def moves8_part_3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3935 : MoveTable := (.node moves8_part_3933 moves8_part_3934)
noncomputable def moves8_part_3936 : MoveTable := (.node moves8_part_3932 moves8_part_3935)
noncomputable def moves8_part_3937 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3939 : MoveTable := (.node moves8_part_3937 moves8_part_3938)
noncomputable def moves8_part_3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3942 : MoveTable := (.node moves8_part_3940 moves8_part_3941)
noncomputable def moves8_part_3943 : MoveTable := (.node moves8_part_3939 moves8_part_3942)
noncomputable def moves8_part_3944 : MoveTable := (.node moves8_part_3936 moves8_part_3943)
noncomputable def moves8_part_3945 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3947 : MoveTable := (.node moves8_part_3945 moves8_part_3946)
noncomputable def moves8_part_3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3950 : MoveTable := (.node moves8_part_3948 moves8_part_3949)
noncomputable def moves8_part_3951 : MoveTable := (.node moves8_part_3947 moves8_part_3950)
noncomputable def moves8_part_3952 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3954 : MoveTable := (.node moves8_part_3952 moves8_part_3953)
noncomputable def moves8_part_3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3957 : MoveTable := (.node moves8_part_3955 moves8_part_3956)
noncomputable def moves8_part_3958 : MoveTable := (.node moves8_part_3954 moves8_part_3957)
noncomputable def moves8_part_3959 : MoveTable := (.node moves8_part_3951 moves8_part_3958)
noncomputable def moves8_part_3960 : MoveTable := (.node moves8_part_3944 moves8_part_3959)
noncomputable def moves8_part_3961 : MoveTable := (.node moves8_part_3929 moves8_part_3960)
noncomputable def moves8_part_3962 : MoveTable := (.node moves8_part_3898 moves8_part_3961)
noncomputable def moves8_part_3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3964 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3965 : MoveTable := (.node moves8_part_3963 moves8_part_3964)
noncomputable def moves8_part_3966 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3968 : MoveTable := (.node moves8_part_3966 moves8_part_3967)
noncomputable def moves8_part_3969 : MoveTable := (.node moves8_part_3965 moves8_part_3968)
noncomputable def moves8_part_3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3971 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3972 : MoveTable := (.node moves8_part_3970 moves8_part_3971)
noncomputable def moves8_part_3973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3975 : MoveTable := (.node moves8_part_3973 moves8_part_3974)
noncomputable def moves8_part_3976 : MoveTable := (.node moves8_part_3972 moves8_part_3975)
noncomputable def moves8_part_3977 : MoveTable := (.node moves8_part_3969 moves8_part_3976)
noncomputable def moves8_part_3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3979 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3980 : MoveTable := (.node moves8_part_3978 moves8_part_3979)
noncomputable def moves8_part_3981 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3983 : MoveTable := (.node moves8_part_3981 moves8_part_3982)
noncomputable def moves8_part_3984 : MoveTable := (.node moves8_part_3980 moves8_part_3983)
noncomputable def moves8_part_3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_3987 : MoveTable := (.node moves8_part_3985 moves8_part_3986)
noncomputable def moves8_part_3988 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3990 : MoveTable := (.node moves8_part_3988 moves8_part_3989)
noncomputable def moves8_part_3991 : MoveTable := (.node moves8_part_3987 moves8_part_3990)
noncomputable def moves8_part_3992 : MoveTable := (.node moves8_part_3984 moves8_part_3991)
noncomputable def moves8_part_3993 : MoveTable := (.node moves8_part_3977 moves8_part_3992)
noncomputable def moves8_part_3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3996 : MoveTable := (.node moves8_part_3994 moves8_part_3995)
noncomputable def moves8_part_3997 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_3999 : MoveTable := (.node moves8_part_3997 moves8_part_3998)
noncomputable def moves8_part_4000 : MoveTable := (.node moves8_part_3996 moves8_part_3999)
noncomputable def moves8_part_4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4003 : MoveTable := (.node moves8_part_4001 moves8_part_4002)
noncomputable def moves8_part_4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4006 : MoveTable := (.node moves8_part_4004 moves8_part_4005)
noncomputable def moves8_part_4007 : MoveTable := (.node moves8_part_4003 moves8_part_4006)
noncomputable def moves8_part_4008 : MoveTable := (.node moves8_part_4000 moves8_part_4007)
noncomputable def moves8_part_4009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4011 : MoveTable := (.node moves8_part_4009 moves8_part_4010)
noncomputable def moves8_part_4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4014 : MoveTable := (.node moves8_part_4012 moves8_part_4013)
noncomputable def moves8_part_4015 : MoveTable := (.node moves8_part_4011 moves8_part_4014)
noncomputable def moves8_part_4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4018 : MoveTable := (.node moves8_part_4016 moves8_part_4017)
noncomputable def moves8_part_4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
noncomputable def moves8_part_4021 : MoveTable := (.node moves8_part_4019 moves8_part_4020)
noncomputable def moves8_part_4022 : MoveTable := (.node moves8_part_4018 moves8_part_4021)
noncomputable def moves8_part_4023 : MoveTable := (.node moves8_part_4015 moves8_part_4022)
noncomputable def moves8_part_4024 : MoveTable := (.node moves8_part_4008 moves8_part_4023)
noncomputable def moves8_part_4025 : MoveTable := (.node moves8_part_3993 moves8_part_4024)
noncomputable def moves8_part_4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4027 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_4028 : MoveTable := (.node moves8_part_4026 moves8_part_4027)
noncomputable def moves8_part_4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4031 : MoveTable := (.node moves8_part_4029 moves8_part_4030)
noncomputable def moves8_part_4032 : MoveTable := (.node moves8_part_4028 moves8_part_4031)
noncomputable def moves8_part_4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4034 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4035 : MoveTable := (.node moves8_part_4033 moves8_part_4034)
noncomputable def moves8_part_4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4038 : MoveTable := (.node moves8_part_4036 moves8_part_4037)
noncomputable def moves8_part_4039 : MoveTable := (.node moves8_part_4035 moves8_part_4038)
noncomputable def moves8_part_4040 : MoveTable := (.node moves8_part_4032 moves8_part_4039)
noncomputable def moves8_part_4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_4043 : MoveTable := (.node moves8_part_4041 moves8_part_4042)
noncomputable def moves8_part_4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4046 : MoveTable := (.node moves8_part_4044 moves8_part_4045)
noncomputable def moves8_part_4047 : MoveTable := (.node moves8_part_4043 moves8_part_4046)
noncomputable def moves8_part_4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4049 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4050 : MoveTable := (.node moves8_part_4048 moves8_part_4049)
noncomputable def moves8_part_4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4053 : MoveTable := (.node moves8_part_4051 moves8_part_4052)
noncomputable def moves8_part_4054 : MoveTable := (.node moves8_part_4050 moves8_part_4053)
noncomputable def moves8_part_4055 : MoveTable := (.node moves8_part_4047 moves8_part_4054)
noncomputable def moves8_part_4056 : MoveTable := (.node moves8_part_4040 moves8_part_4055)
noncomputable def moves8_part_4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4059 : MoveTable := (.node moves8_part_4057 moves8_part_4058)
noncomputable def moves8_part_4060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
noncomputable def moves8_part_4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4062 : MoveTable := (.node moves8_part_4060 moves8_part_4061)
noncomputable def moves8_part_4063 : MoveTable := (.node moves8_part_4059 moves8_part_4062)
noncomputable def moves8_part_4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4065 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4066 : MoveTable := (.node moves8_part_4064 moves8_part_4065)
noncomputable def moves8_part_4067 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4069 : MoveTable := (.node moves8_part_4067 moves8_part_4068)
noncomputable def moves8_part_4070 : MoveTable := (.node moves8_part_4066 moves8_part_4069)
noncomputable def moves8_part_4071 : MoveTable := (.node moves8_part_4063 moves8_part_4070)
noncomputable def moves8_part_4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4074 : MoveTable := (.node moves8_part_4072 moves8_part_4073)
noncomputable def moves8_part_4075 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
noncomputable def moves8_part_4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4077 : MoveTable := (.node moves8_part_4075 moves8_part_4076)
noncomputable def moves8_part_4078 : MoveTable := (.node moves8_part_4074 moves8_part_4077)
noncomputable def moves8_part_4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4080 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4081 : MoveTable := (.node moves8_part_4079 moves8_part_4080)
noncomputable def moves8_part_4082 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
noncomputable def moves8_part_4084 : MoveTable := (.node moves8_part_4082 moves8_part_4083)
noncomputable def moves8_part_4085 : MoveTable := (.node moves8_part_4081 moves8_part_4084)
noncomputable def moves8_part_4086 : MoveTable := (.node moves8_part_4078 moves8_part_4085)
noncomputable def moves8_part_4087 : MoveTable := (.node moves8_part_4071 moves8_part_4086)
noncomputable def moves8_part_4088 : MoveTable := (.node moves8_part_4056 moves8_part_4087)
noncomputable def moves8_part_4089 : MoveTable := (.node moves8_part_4025 moves8_part_4088)
noncomputable def moves8_part_4090 : MoveTable := (.node moves8_part_3962 moves8_part_4089)
noncomputable def moves8_part_4091 : MoveTable := (.node moves8_part_3835 moves8_part_4090)
noncomputable def moves8_part_4092 : MoveTable := (.node moves8_part_3580 moves8_part_4091)
noncomputable def moves8_part_4093 : MoveTable := (.node moves8_part_3069 moves8_part_4092)
noncomputable def moves8_part_4094 : MoveTable := (.node moves8_part_2046 moves8_part_4093)

noncomputable def moves : MoveTable := moves8_part_4094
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
