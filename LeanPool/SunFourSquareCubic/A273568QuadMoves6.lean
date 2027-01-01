/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568Field19
public import LeanPool.SunFourSquareCubic.A273568Field29

/-! # Quad Moves6 -/

@[expose] public section

namespace Sun273568.Quad.Prune6
open Sun273568.Quad Sun273568.Quad.Lite Sun273568.Field



/-- The moves data for the quad moves6 construction. -/
noncomputable def moves6Part0000 : MoveTable := (.leaf (⟨3, 0, (1,
    0, 0), ((1, -2, -2), (-2, 1, -2), (-2, -2, 1)), 0, 0x14e5, 0x98d45338e94458b6be0291001,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0001 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -2, 2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x270d, 0x5b08231d129a54d73c31040a3,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0002 : MoveTable := (.node moves6Part0000 moves6Part0001)
/-- Generated certificate helper. -/
noncomputable def moves6Part0003 : MoveTable := (.leaf (⟨10, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1118b920e66a93319600885ee,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0004 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((-1, -2, -2), (2, 1,
    -2), (2, -2, 1)), 0, 0x1b1a, 0x2a87349dc65b22808092141ed,
    0x31537090ebdb276999b8b63b26815940851e33⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0005 : MoveTable := (.node moves6Part0003 moves6Part0004)
/-- Generated certificate helper. -/
noncomputable def moves6Part0006 : MoveTable := (.node moves6Part0002 moves6Part0005)
/-- Generated certificate helper. -/
noncomputable def moves6Part0007 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0008 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0009 : MoveTable := (.node moves6Part0007 moves6Part0008)
/-- Generated certificate helper. -/
noncomputable def moves6Part0010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0011 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0012 : MoveTable := (.node moves6Part0010 moves6Part0011)
/-- Generated certificate helper. -/
noncomputable def moves6Part0013 : MoveTable := (.node moves6Part0009 moves6Part0012)
/-- Generated certificate helper. -/
noncomputable def moves6Part0014 : MoveTable := (.node moves6Part0006 moves6Part0013)
/-- Generated certificate helper. -/
noncomputable def moves6Part0015 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0017 : MoveTable := (.node moves6Part0015 moves6Part0016)
/-- Generated certificate helper. -/
noncomputable def moves6Part0018 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0020 : MoveTable := (.node moves6Part0018 moves6Part0019)
/-- Generated certificate helper. -/
noncomputable def moves6Part0021 : MoveTable := (.node moves6Part0017 moves6Part0020)
/-- Generated certificate helper. -/
noncomputable def moves6Part0022 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0023 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0024 : MoveTable := (.node moves6Part0022 moves6Part0023)
/-- Generated certificate helper. -/
noncomputable def moves6Part0025 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0027 : MoveTable := (.node moves6Part0025 moves6Part0026)
/-- Generated certificate helper. -/
noncomputable def moves6Part0028 : MoveTable := (.node moves6Part0024 moves6Part0027)
/-- Generated certificate helper. -/
noncomputable def moves6Part0029 : MoveTable := (.node moves6Part0021 moves6Part0028)
/-- Generated certificate helper. -/
noncomputable def moves6Part0030 : MoveTable := (.node moves6Part0014 moves6Part0029)
/-- Generated certificate helper. -/
noncomputable def moves6Part0031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0032 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0033 : MoveTable := (.node moves6Part0031 moves6Part0032)
/-- Generated certificate helper. -/
noncomputable def moves6Part0034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0035 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0036 : MoveTable := (.node moves6Part0034 moves6Part0035)
/-- Generated certificate helper. -/
noncomputable def moves6Part0037 : MoveTable := (.node moves6Part0033 moves6Part0036)
/-- Generated certificate helper. -/
noncomputable def moves6Part0038 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0040 : MoveTable := (.node moves6Part0038 moves6Part0039)
/-- Generated certificate helper. -/
noncomputable def moves6Part0041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0043 : MoveTable := (.node moves6Part0041 moves6Part0042)
/-- Generated certificate helper. -/
noncomputable def moves6Part0044 : MoveTable := (.node moves6Part0040 moves6Part0043)
/-- Generated certificate helper. -/
noncomputable def moves6Part0045 : MoveTable := (.node moves6Part0037 moves6Part0044)
/-- Generated certificate helper. -/
noncomputable def moves6Part0046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0047 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0048 : MoveTable := (.node moves6Part0046 moves6Part0047)
/-- Generated certificate helper. -/
noncomputable def moves6Part0049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0050 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0051 : MoveTable := (.node moves6Part0049 moves6Part0050)
/-- Generated certificate helper. -/
noncomputable def moves6Part0052 : MoveTable := (.node moves6Part0048 moves6Part0051)
/-- Generated certificate helper. -/
noncomputable def moves6Part0053 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0055 : MoveTable := (.node moves6Part0053 moves6Part0054)
/-- Generated certificate helper. -/
noncomputable def moves6Part0056 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0058 : MoveTable := (.node moves6Part0056 moves6Part0057)
/-- Generated certificate helper. -/
noncomputable def moves6Part0059 : MoveTable := (.node moves6Part0055 moves6Part0058)
/-- Generated certificate helper. -/
noncomputable def moves6Part0060 : MoveTable := (.node moves6Part0052 moves6Part0059)
/-- Generated certificate helper. -/
noncomputable def moves6Part0061 : MoveTable := (.node moves6Part0045 moves6Part0060)
/-- Generated certificate helper. -/
noncomputable def moves6Part0062 : MoveTable := (.node moves6Part0030 moves6Part0061)
/-- Generated certificate helper. -/
noncomputable def moves6Part0063 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0064 : MoveTable := (.leaf (⟨4, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x1152022c66706274324f6cd50,
    0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0065 : MoveTable := (.node moves6Part0063 moves6Part0064)
/-- Generated certificate helper. -/
noncomputable def moves6Part0066 : MoveTable := (.leaf (⟨4, 1, (2, 0, 0), ((3, 0, -4), (0,
    5, 0), (4, 0, 3)), 0x39, 0, 0x24a230d643c42e82a6d7c988,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0067 : MoveTable := (.leaf (⟨7, 2, (3, 0, 0), ((-3, 4, 0), (0, 0, 5),
    (4, 3, 0)), 0xd2, 0, 0x2046851ca201a4d8326f4add1,
    0x106a6927be71600c8a74192dd4ab6cf9d0be22⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0068 : MoveTable := (.node moves6Part0066 moves6Part0067)
/-- Generated certificate helper. -/
noncomputable def moves6Part0069 : MoveTable := (.node moves6Part0065 moves6Part0068)
/-- Generated certificate helper. -/
noncomputable def moves6Part0070 : MoveTable := (.leaf (⟨0, 4, (0, 1, 0), ((-5, 0,
    0), (0, -4, 3), (0, 3, 4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0071 : MoveTable := (.leaf (⟨1, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0072 : MoveTable := (.node moves6Part0070 moves6Part0071)
/-- Generated certificate helper. -/
noncomputable def moves6Part0073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0075 : MoveTable := (.node moves6Part0073 moves6Part0074)
/-- Generated certificate helper. -/
noncomputable def moves6Part0076 : MoveTable := (.node moves6Part0072 moves6Part0075)
/-- Generated certificate helper. -/
noncomputable def moves6Part0077 : MoveTable := (.node moves6Part0069 moves6Part0076)
/-- Generated certificate helper. -/
noncomputable def moves6Part0078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0080 : MoveTable := (.node moves6Part0078 moves6Part0079)
/-- Generated certificate helper. -/
noncomputable def moves6Part0081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0083 : MoveTable := (.node moves6Part0081 moves6Part0082)
/-- Generated certificate helper. -/
noncomputable def moves6Part0084 : MoveTable := (.node moves6Part0080 moves6Part0083)
/-- Generated certificate helper. -/
noncomputable def moves6Part0085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0087 : MoveTable := (.node moves6Part0085 moves6Part0086)
/-- Generated certificate helper. -/
noncomputable def moves6Part0088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0090 : MoveTable := (.node moves6Part0088 moves6Part0089)
/-- Generated certificate helper. -/
noncomputable def moves6Part0091 : MoveTable := (.node moves6Part0087 moves6Part0090)
/-- Generated certificate helper. -/
noncomputable def moves6Part0092 : MoveTable := (.node moves6Part0084 moves6Part0091)
/-- Generated certificate helper. -/
noncomputable def moves6Part0093 : MoveTable := (.node moves6Part0077 moves6Part0092)
/-- Generated certificate helper. -/
noncomputable def moves6Part0094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0096 : MoveTable := (.node moves6Part0094 moves6Part0095)
/-- Generated certificate helper. -/
noncomputable def moves6Part0097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0098 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0099 : MoveTable := (.node moves6Part0097 moves6Part0098)
/-- Generated certificate helper. -/
noncomputable def moves6Part0100 : MoveTable := (.node moves6Part0096 moves6Part0099)
/-- Generated certificate helper. -/
noncomputable def moves6Part0101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0102 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0103 : MoveTable := (.node moves6Part0101 moves6Part0102)
/-- Generated certificate helper. -/
noncomputable def moves6Part0104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0106 : MoveTable := (.node moves6Part0104 moves6Part0105)
/-- Generated certificate helper. -/
noncomputable def moves6Part0107 : MoveTable := (.node moves6Part0103 moves6Part0106)
/-- Generated certificate helper. -/
noncomputable def moves6Part0108 : MoveTable := (.node moves6Part0100 moves6Part0107)
/-- Generated certificate helper. -/
noncomputable def moves6Part0109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0110 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0111 : MoveTable := (.node moves6Part0109 moves6Part0110)
/-- Generated certificate helper. -/
noncomputable def moves6Part0112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0113 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0114 : MoveTable := (.node moves6Part0112 moves6Part0113)
/-- Generated certificate helper. -/
noncomputable def moves6Part0115 : MoveTable := (.node moves6Part0111 moves6Part0114)
/-- Generated certificate helper. -/
noncomputable def moves6Part0116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0117 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0118 : MoveTable := (.node moves6Part0116 moves6Part0117)
/-- Generated certificate helper. -/
noncomputable def moves6Part0119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0121 : MoveTable := (.node moves6Part0119 moves6Part0120)
/-- Generated certificate helper. -/
noncomputable def moves6Part0122 : MoveTable := (.node moves6Part0118 moves6Part0121)
/-- Generated certificate helper. -/
noncomputable def moves6Part0123 : MoveTable := (.node moves6Part0115 moves6Part0122)
/-- Generated certificate helper. -/
noncomputable def moves6Part0124 : MoveTable := (.node moves6Part0108 moves6Part0123)
/-- Generated certificate helper. -/
noncomputable def moves6Part0125 : MoveTable := (.node moves6Part0093 moves6Part0124)
/-- Generated certificate helper. -/
noncomputable def moves6Part0126 : MoveTable := (.node moves6Part0062 moves6Part0125)
/-- Generated certificate helper. -/
noncomputable def moves6Part0127 : MoveTable := (.leaf (⟨3, 1, (1,
    0, 0), ((1, -18, -6), (-18, 1, -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x248c0b457106ae1da9b31f0a87b104ef9a2f66⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0128 : MoveTable := (.leaf (⟨0, 6, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6), (6, 6, 17)), 0x4e, 0x4ad1, 0, 0xed0dd555c4a0470d29e5f0169dd60ed8dd089⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0129 : MoveTable := (.node moves6Part0127 moves6Part0128)
/-- Generated certificate helper. -/
noncomputable def moves6Part0130 : MoveTable := (.leaf (⟨4, 7, (18, 0, 0), ((-1, 6, 18), (-18, -6,
    1), (-6, 17, -6)), 0x72, 0x5313, 0,
    0xcca42c01116a9e3b14b8f2e0f790dded2e915⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0131 : MoveTable := (.leaf (⟨11, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x186850162094bc4e3d726471f33bb85af2a355⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0132 : MoveTable := (.node moves6Part0130 moves6Part0131)
/-- Generated certificate helper. -/
noncomputable def moves6Part0133 : MoveTable := (.node moves6Part0129 moves6Part0132)
/-- Generated certificate helper. -/
noncomputable def moves6Part0134 : MoveTable := (.leaf (⟨11, 7, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (6, 17, 6)), 0x27, 0x28711, 0,
    0x1865a844b02903c92eec6787b437de783ae905⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0135 : MoveTable := (.leaf (⟨4, 7, (1, 0, 0), ((1, 6, 18), (18, -6,
    1), (6, 17, -6)), 0x8d, 0x56a1, 0, 0xcc52c8205a1491dc98f7136bee1cec7caa345⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0136 : MoveTable := (.node moves6Part0134 moves6Part0135)
/-- Generated certificate helper. -/
noncomputable def moves6Part0137 : MoveTable := (.leaf (⟨0, 1, (18, 0, 0), ((-1, -18, 6), (18, 1,
    6), (-6, 6, 17)), 0x4e, 0x1c445, 0,
    0x1121a9c4d17027c2cc6a787be413ec6a132f74⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0138 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((-1, -18, -6), (18, 1,
    -6), (-6, 6, -17)), 0x1b, 0x2340d, 0, 0x24850c8e2e85883d964b4fccde608f43536d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0139 : MoveTable := (.node moves6Part0137 moves6Part0138)
/-- Generated certificate helper. -/
noncomputable def moves6Part0140 : MoveTable := (.node moves6Part0136 moves6Part0139)
/-- Generated certificate helper. -/
noncomputable def moves6Part0141 : MoveTable := (.node moves6Part0133 moves6Part0140)
/-- Generated certificate helper. -/
noncomputable def moves6Part0142 : MoveTable := (.leaf (⟨7, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4,
    0x8953, 0, 0x1cc4c56299468e07a7055583648fdd256836fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0143 : MoveTable := (.leaf (⟨8, 8, (10, 0, 0), ((-17, 6,
    -6), (6, -1, -18), (6, 18, 1)), 0x4e, 0x1a868, 0, 0x27171824530e01711dd0ee5b260bdd32d7e255⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0144 : MoveTable := (.node moves6Part0142 moves6Part0143)
/-- Generated certificate helper. -/
noncomputable def moves6Part0145 : MoveTable := (.leaf (⟨8, 8, (9, 0, 0), ((17, 6, -6), (-6, -1,
    -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0,
    0x27101d8a204ce2dc7aea3826e69b5c136acb0f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0146 : MoveTable := (.leaf (⟨7, 11, (9, 0, 0), ((17, 6, 6), (6, 1,
    -18), (6, -18, 1)), 0x1b, 0x86ac, 0, 0x1cc40cb312e29c2aa03f43cb4a9b79326d5db0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0147 : MoveTable := (.node moves6Part0145 moves6Part0146)
/-- Generated certificate helper. -/
noncomputable def moves6Part0148 : MoveTable := (.node moves6Part0144 moves6Part0147)
/-- Generated certificate helper. -/
noncomputable def moves6Part0149 : MoveTable := (.leaf (⟨5, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)), 0xb4,
    0x18a54, 0, 0x28ac897c0b701e8d4515275bdbc645d99dba0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0150 : MoveTable := (.leaf (⟨6, 17, (5, 0, 0), ((-15, -6,
    10), (-6, -10, -15), (-10, 15, -6)), 0x93, 0x11163, 0,
    0x5a9b386bc7a3916255d1674189dca7da063c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0151 : MoveTable := (.node moves6Part0149 moves6Part0150)
/-- Generated certificate helper. -/
noncomputable def moves6Part0152 : MoveTable := (.leaf (⟨6, 17, (14, 0, 0), ((15, -6, 10),
    (6, -10, -15), (10, 15, -6)), 0xc6, 0x11728, 0, 0x5d0dedc64d5b22ea12c87ece5b4b20ee4434⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0153 : MoveTable := (.leaf (⟨5, 12, (14, 0, 0), ((15, -10, -6), (10,
    6, 15), (6, 15, -10)), 0x1e, 0x1888d, 0,
    0x2886c58b92553a4aaa1b43cba2ce35eb076d3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0154 : MoveTable := (.node moves6Part0152 moves6Part0153)
/-- Generated certificate helper. -/
noncomputable def moves6Part0155 : MoveTable := (.node moves6Part0151 moves6Part0154)
/-- Generated certificate helper. -/
noncomputable def moves6Part0156 : MoveTable := (.node moves6Part0148 moves6Part0155)
/-- Generated certificate helper. -/
noncomputable def moves6Part0157 : MoveTable := (.node moves6Part0141 moves6Part0156)
/-- Generated certificate helper. -/
noncomputable def moves6Part0158 : MoveTable := (.leaf (⟨3, 19,
    (14, 0, 0), ((15, -10, 6), (10, 6, -15), (-6, -15, -10)), 0x1e, 0x3a8c, 0,
    0x122d47212da93419643d47b7e1b06754e05f92⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0159 : MoveTable := (.leaf (⟨2, 16, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6), (-6, -10, 15)), 0x36, 0x1832a, 0, 0xc155b7563b2241007a274b9c8b08dfafc347c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0160 : MoveTable := (.node moves6Part0158 moves6Part0159)
/-- Generated certificate helper. -/
noncomputable def moves6Part0161 : MoveTable := (.leaf (⟨2, 16, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0xc1165ccaeeca5e934380887f6f181653e0db8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0162 : MoveTable := (.leaf (⟨3, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6,
    -15), (6, -15, -10)), 0xb4, 0x3855, 0, 0x1229d2c50e63ad8ea722cc872bac8370f972e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0163 : MoveTable := (.node moves6Part0161 moves6Part0162)
/-- Generated certificate helper. -/
noncomputable def moves6Part0164 : MoveTable := (.node moves6Part0160 moves6Part0163)
/-- Generated certificate helper. -/
noncomputable def moves6Part0165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0166 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0167 : MoveTable := (.node moves6Part0165 moves6Part0166)
/-- Generated certificate helper. -/
noncomputable def moves6Part0168 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0169 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0170 : MoveTable := (.node moves6Part0168 moves6Part0169)
/-- Generated certificate helper. -/
noncomputable def moves6Part0171 : MoveTable := (.node moves6Part0167 moves6Part0170)
/-- Generated certificate helper. -/
noncomputable def moves6Part0172 : MoveTable := (.node moves6Part0164 moves6Part0171)
/-- Generated certificate helper. -/
noncomputable def moves6Part0173 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0174 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0175 : MoveTable := (.node moves6Part0173 moves6Part0174)
/-- Generated certificate helper. -/
noncomputable def moves6Part0176 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0177 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0178 : MoveTable := (.node moves6Part0176 moves6Part0177)
/-- Generated certificate helper. -/
noncomputable def moves6Part0179 : MoveTable := (.node moves6Part0175 moves6Part0178)
/-- Generated certificate helper. -/
noncomputable def moves6Part0180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0181 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0182 : MoveTable := (.node moves6Part0180 moves6Part0181)
/-- Generated certificate helper. -/
noncomputable def moves6Part0183 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0184 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0185 : MoveTable := (.node moves6Part0183 moves6Part0184)
/-- Generated certificate helper. -/
noncomputable def moves6Part0186 : MoveTable := (.node moves6Part0182 moves6Part0185)
/-- Generated certificate helper. -/
noncomputable def moves6Part0187 : MoveTable := (.node moves6Part0179 moves6Part0186)
/-- Generated certificate helper. -/
noncomputable def moves6Part0188 : MoveTable := (.node moves6Part0172 moves6Part0187)
/-- Generated certificate helper. -/
noncomputable def moves6Part0189 : MoveTable := (.node moves6Part0157 moves6Part0188)
/-- Generated certificate helper. -/
noncomputable def moves6Part0190 : MoveTable := (.leaf (⟨11, 1, (11,
    0, 0), ((-21, -20, 0), (0, 0, 29), (-20, 21, 0)), 0xd2, 0x2c2c2, 0x7020b499916c8a3520829bce1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0191 : MoveTable := (.leaf (⟨9, 2, (11, 0, 0), ((-21, 0, -20), (0, 29,
    0), (20, 0, -21)), 0x93, 0x2c688,
    0x3a1b30c94f891c22b16648070, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0192 : MoveTable := (.node moves6Part0190 moves6Part0191)
/-- Generated certificate helper. -/
noncomputable def moves6Part0193 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6, 0x2c053, 0x9b5077aa411389180c0932d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0194 : MoveTable := (.leaf (⟨11, 1, (18, 0,
    0), ((21, -20, 0), (0, 0, 29), (20, 21, 0)), 0x87, 0x2c419, 0x5c00e8b0c91964d09df31110a,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0195 : MoveTable := (.node moves6Part0193 moves6Part0194)
/-- Generated certificate helper. -/
noncomputable def moves6Part0196 : MoveTable := (.node moves6Part0192 moves6Part0195)
/-- Generated certificate helper. -/
noncomputable def moves6Part0197 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (24, -11, 12)),
    0x36, 0x851d, 0x920d1480236926a71d857c04b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0198 : MoveTable := (.leaf (⟨10, 4, (19, 0, 0), ((-3, -24, 16),
    (-24, 11, 12), (-16, -12, -21)), 0x93, 0x10665, 0x38cab9a45003d12230cd8b941, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0199 : MoveTable := (.node moves6Part0197 moves6Part0198)
/-- Generated certificate helper. -/
noncomputable def moves6Part0200 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((3, 16, 24), (-16, 21,
    -12), (-24, -12, 11)), 0x4b, 0x2a63,
    0xa0404b9a78b0ab9c2433288f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0201 : MoveTable := (.leaf (⟨7, 11, (10, 0, 0), ((3, 16, -24), (-24,
    -12, -11),
    (-16, 21, 12)), 0x2d, 0x19942, 0x2ce0a120048b1676b8cf48e41, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0202 : MoveTable := (.node moves6Part0200 moves6Part0201)
/-- Generated certificate helper. -/
noncomputable def moves6Part0203 : MoveTable := (.node moves6Part0199 moves6Part0202)
/-- Generated certificate helper. -/
noncomputable def moves6Part0204 : MoveTable := (.node moves6Part0196 moves6Part0203)
/-- Generated certificate helper. -/
noncomputable def moves6Part0205 : MoveTable := (.leaf (⟨7, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78, 0x1942c,
    0x54265201023ad910c869799cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0206 : MoveTable := (.leaf (⟨0, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12),
    (24, -12, 11)), 0x1e, 0x19115, 0x39566039aa409f260d2124670, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0207 : MoveTable := (.node moves6Part0205 moves6Part0206)
/-- Generated certificate helper. -/
noncomputable def moves6Part0208 : MoveTable := (.leaf (⟨10, 4, (10,
    0, 0), ((3, -24, 16), (24, 11, 12), (16, -12, -21)), 0xc6, 0x10b0b,
    0x5946780933921e00a9d169984, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0209 : MoveTable := (.leaf (⟨9, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21),
    (-24, -11, 12)), 0x9c, 0x8ae2, 0x899121840954c8d58a0f2b0ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0210 : MoveTable := (.node moves6Part0208 moves6Part0209)
/-- Generated certificate helper. -/
noncomputable def moves6Part0211 : MoveTable := (.node moves6Part0207 moves6Part0210)
/-- Generated certificate helper. -/
noncomputable def moves6Part0212 : MoveTable := (.leaf (⟨9,
    18, (8, 0, 0), ((11, -24, -12), (24, 3, 16), (-12, -16, 21)), 0x72, 0xd423,
    0x5822a438450cdec4b4d2810e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0213 : MoveTable := (.leaf (⟨7, 12, (21, 0, 0), ((-11, 24, -12), (24,
    3, -16),
    (12, 16, 21)), 0x72, 0x21558, 0x1c48a419c979e1392da0130a1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0214 : MoveTable := (.node moves6Part0212 moves6Part0213)
/-- Generated certificate helper. -/
noncomputable def moves6Part0215 : MoveTable := (.leaf (⟨3, 13, (21,
    0, 0), ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x6ac453a1323320f0cd4071223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0216 : MoveTable := (.leaf (⟨9, 13, (21, 0, 0), ((-11, 12, -24), (24,
    16, -3),
    (-12, 21, 16)), 0xe4, 0x1560c, 0x921272ac4d619f09840a23871, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0217 : MoveTable := (.node moves6Part0215 moves6Part0216)
/-- Generated certificate helper. -/
noncomputable def moves6Part0218 : MoveTable := (.node moves6Part0214 moves6Part0217)
/-- Generated certificate helper. -/
noncomputable def moves6Part0219 : MoveTable := (.node moves6Part0211 moves6Part0218)
/-- Generated certificate helper. -/
noncomputable def moves6Part0220 : MoveTable := (.node moves6Part0204 moves6Part0219)
/-- Generated certificate helper. -/
noncomputable def moves6Part0221 : MoveTable := (.leaf (⟨9, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b, 0x15843,
    0x3a5126896583ccc88dc450033, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0222 : MoveTable := (.leaf (⟨3, 13, (8, 0, 0), ((11, 12, 24), (-24,
    16, 3), (12,
    21, -16)), 0x4e, 0x2a80b, 0x2896d925077c1861c48e02a61, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0223 : MoveTable := (.node moves6Part0221 moves6Part0222)
/-- Generated certificate helper. -/
noncomputable def moves6Part0224 : MoveTable := (.leaf (⟨7, 12, (8, 0, 0),
    ((11, 24, -12), (-24, 3, -16), (-12, 16, 21)), 0x8d, 0x210ea, 0x512234b8c89c0ef0958203572,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0225 : MoveTable := (.leaf (⟨9, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16), (12, -16, 21)), 0x8d, 0xd702,
    0x5440b289c863e6119c90919a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0226 : MoveTable := (.node moves6Part0224 moves6Part0225)
/-- Generated certificate helper. -/
noncomputable def moves6Part0227 : MoveTable := (.node moves6Part0223 moves6Part0226)
/-- Generated certificate helper. -/
noncomputable def moves6Part0228 : MoveTable := (.leaf (⟨5, 24, (18, 0, 0), ((21, -16, -12),
    (12, 24, -11), (-16, -3, -24)), 0xd2, 0x2b460, 0x690ab88c274c8407c18e51913, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0229 : MoveTable := (.leaf (⟨10,
    26, (11, 0, 0), ((-21, 16, -12), (-16, -3, 24), (12, 24, 11)), 0x4b, 0xc15a,
    0x1046f41813624a774612229ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0230 : MoveTable := (.node moves6Part0228 moves6Part0229)
/-- Generated certificate helper. -/
noncomputable def moves6Part0231 : MoveTable := (.leaf (⟨8, 27, (18, 0, 0), ((21, -12, -16), (16,
    24, 3), (12, -11, 24)), 0x63, 0x1560c, 0x40623b12141a6472daa945e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0232 : MoveTable := (.leaf (⟨4, 20, (18,
    0, 0), ((21, -12, 16), (-16, -24, 3), (-12, 11, 24)), 0x63, 0x2909c,
    0x33d402cc870ac704352e9444c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0233 : MoveTable := (.node moves6Part0231 moves6Part0232)
/-- Generated certificate helper. -/
noncomputable def moves6Part0234 : MoveTable := (.node moves6Part0230 moves6Part0233)
/-- Generated certificate helper. -/
noncomputable def moves6Part0235 : MoveTable := (.node moves6Part0227 moves6Part0234)
/-- Generated certificate helper. -/
noncomputable def moves6Part0236 : MoveTable := (.leaf (⟨4, 20, (11, 0, 0), ((-21,
    -12, 16), (16, -24, 3), (12, 11, 24)), 0xc9, 0x298d0, 0x29e63926580d6160a32725a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0237 : MoveTable := (.leaf (⟨8, 27, (11, 0, 0), ((-21, -12, -16),
    (-16, 24, 3), (-12, -11, 24)), 0xc9, 0x15843,
    0x10e000a58724cc82be325356e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0238 : MoveTable := (.node moves6Part0236 moves6Part0237)
/-- Generated certificate helper. -/
noncomputable def moves6Part0239 : MoveTable := (.leaf (⟨10, 26, (18, 0, 0), ((21, 16, -12), (16,
    -3, 24), (-12, 24, 11)), 0xe1, 0xc4e8, 0x78c22980c83952c5b5449422e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0240 : MoveTable := (.leaf (⟨5, 24, (11,
    0, 0), ((-21, -16, -12), (-12, 24, -11), (16, -3, -24)), 0x87, 0x2b10a,
    0x5948d3847100a499a0ca7320f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0241 : MoveTable := (.node moves6Part0239 moves6Part0240)
/-- Generated certificate helper. -/
noncomputable def moves6Part0242 : MoveTable := (.node moves6Part0238 moves6Part0241)
/-- Generated certificate helper. -/
noncomputable def moves6Part0243 : MoveTable := (.leaf (⟨0, 28, (0, 11, 0), ((-29, 0, 0),
    (0, -21, -20), (0, -20, 21)), 0xd8, 0x2508b, 0x84a33180e4088a66a12c7a96e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0244 : MoveTable := (.leaf (⟨1, 28,
    (0, 16, 0), ((-29, 0, 0), (0, 20, 21), (0, -21, 20)), 0x1b, 0x2c2c2,
    0x390608ce12308a1531c85b5e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0245 : MoveTable := (.node moves6Part0243 moves6Part0244)
/-- Generated certificate helper. -/
noncomputable def moves6Part0246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0248 : MoveTable := (.node moves6Part0246 moves6Part0247)
/-- Generated certificate helper. -/
noncomputable def moves6Part0249 : MoveTable := (.node moves6Part0245 moves6Part0248)
/-- Generated certificate helper. -/
noncomputable def moves6Part0250 : MoveTable := (.node moves6Part0242 moves6Part0249)
/-- Generated certificate helper. -/
noncomputable def moves6Part0251 : MoveTable := (.node moves6Part0235 moves6Part0250)
/-- Generated certificate helper. -/
noncomputable def moves6Part0252 : MoveTable := (.node moves6Part0220 moves6Part0251)
/-- Generated certificate helper. -/
noncomputable def moves6Part0253 : MoveTable := (.node moves6Part0189 moves6Part0252)
/-- Generated certificate helper. -/
noncomputable def moves6Part0254 : MoveTable := (.node moves6Part0126 moves6Part0253)
/-- Generated certificate helper. -/
noncomputable def moves6Part0255 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1,
    -2, -2), (2, 2, -1), (2, -1, 2)), 0, 0x1306c, 0x68540240495be489c5c7618a3,
    0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0256 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((-1, 2, -2), (2, 2, 1),
    (-2, 1, 2)), 0, 0x270d, 0x5b08231d129a54d73c31040a3,
    0x3348bbb33b0bcc07637e9b611109b82aa82e46⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0257 : MoveTable := (.node moves6Part0255 moves6Part0256)
/-- Generated certificate helper. -/
noncomputable def moves6Part0258 : MoveTable := (.leaf (⟨1, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x28de88ac017255020a679198d,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0259 : MoveTable := (.leaf (⟨5, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0260 : MoveTable := (.node moves6Part0258 moves6Part0259)
/-- Generated certificate helper. -/
noncomputable def moves6Part0261 : MoveTable := (.node moves6Part0257 moves6Part0260)
/-- Generated certificate helper. -/
noncomputable def moves6Part0262 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0263 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0264 : MoveTable := (.node moves6Part0262 moves6Part0263)
/-- Generated certificate helper. -/
noncomputable def moves6Part0265 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0266 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0267 : MoveTable := (.node moves6Part0265 moves6Part0266)
/-- Generated certificate helper. -/
noncomputable def moves6Part0268 : MoveTable := (.node moves6Part0264 moves6Part0267)
/-- Generated certificate helper. -/
noncomputable def moves6Part0269 : MoveTable := (.node moves6Part0261 moves6Part0268)
/-- Generated certificate helper. -/
noncomputable def moves6Part0270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0272 : MoveTable := (.node moves6Part0270 moves6Part0271)
/-- Generated certificate helper. -/
noncomputable def moves6Part0273 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0274 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0275 : MoveTable := (.node moves6Part0273 moves6Part0274)
/-- Generated certificate helper. -/
noncomputable def moves6Part0276 : MoveTable := (.node moves6Part0272 moves6Part0275)
/-- Generated certificate helper. -/
noncomputable def moves6Part0277 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0279 : MoveTable := (.node moves6Part0277 moves6Part0278)
/-- Generated certificate helper. -/
noncomputable def moves6Part0280 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0281 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0282 : MoveTable := (.node moves6Part0280 moves6Part0281)
/-- Generated certificate helper. -/
noncomputable def moves6Part0283 : MoveTable := (.node moves6Part0279 moves6Part0282)
/-- Generated certificate helper. -/
noncomputable def moves6Part0284 : MoveTable := (.node moves6Part0276 moves6Part0283)
/-- Generated certificate helper. -/
noncomputable def moves6Part0285 : MoveTable := (.node moves6Part0269 moves6Part0284)
/-- Generated certificate helper. -/
noncomputable def moves6Part0286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0287 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0288 : MoveTable := (.node moves6Part0286 moves6Part0287)
/-- Generated certificate helper. -/
noncomputable def moves6Part0289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0290 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0291 : MoveTable := (.node moves6Part0289 moves6Part0290)
/-- Generated certificate helper. -/
noncomputable def moves6Part0292 : MoveTable := (.node moves6Part0288 moves6Part0291)
/-- Generated certificate helper. -/
noncomputable def moves6Part0293 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0295 : MoveTable := (.node moves6Part0293 moves6Part0294)
/-- Generated certificate helper. -/
noncomputable def moves6Part0296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0298 : MoveTable := (.node moves6Part0296 moves6Part0297)
/-- Generated certificate helper. -/
noncomputable def moves6Part0299 : MoveTable := (.node moves6Part0295 moves6Part0298)
/-- Generated certificate helper. -/
noncomputable def moves6Part0300 : MoveTable := (.node moves6Part0292 moves6Part0299)
/-- Generated certificate helper. -/
noncomputable def moves6Part0301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0303 : MoveTable := (.node moves6Part0301 moves6Part0302)
/-- Generated certificate helper. -/
noncomputable def moves6Part0304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0305 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0306 : MoveTable := (.node moves6Part0304 moves6Part0305)
/-- Generated certificate helper. -/
noncomputable def moves6Part0307 : MoveTable := (.node moves6Part0303 moves6Part0306)
/-- Generated certificate helper. -/
noncomputable def moves6Part0308 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0310 : MoveTable := (.node moves6Part0308 moves6Part0309)
/-- Generated certificate helper. -/
noncomputable def moves6Part0311 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0313 : MoveTable := (.node moves6Part0311 moves6Part0312)
/-- Generated certificate helper. -/
noncomputable def moves6Part0314 : MoveTable := (.node moves6Part0310 moves6Part0313)
/-- Generated certificate helper. -/
noncomputable def moves6Part0315 : MoveTable := (.node moves6Part0307 moves6Part0314)
/-- Generated certificate helper. -/
noncomputable def moves6Part0316 : MoveTable := (.node moves6Part0300 moves6Part0315)
/-- Generated certificate helper. -/
noncomputable def moves6Part0317 : MoveTable := (.node moves6Part0285 moves6Part0316)
/-- Generated certificate helper. -/
noncomputable def moves6Part0318 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0319 : MoveTable := (.leaf (⟨3, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0320 : MoveTable := (.node moves6Part0318 moves6Part0319)
/-- Generated certificate helper. -/
noncomputable def moves6Part0321 : MoveTable := (.leaf (⟨3, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0,
    0x1acc111d4024cac8a24f741a9, 0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0322 : MoveTable := (.leaf (⟨3, 0, (3, 0,
    0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0323 : MoveTable := (.node moves6Part0321 moves6Part0322)
/-- Generated certificate helper. -/
noncomputable def moves6Part0324 : MoveTable := (.node moves6Part0320 moves6Part0323)
/-- Generated certificate helper. -/
noncomputable def moves6Part0325 : MoveTable := (.leaf (⟨0, 5, (0, 3, 0), ((-5, 0,
    0), (0, -3, -4), (0, 4, -3)), 0x72, 0, 0x104c55a92894271690ef6006e,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0326 : MoveTable := (.leaf (⟨0, 5, (0, 1, 0), ((-5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0327 : MoveTable := (.node moves6Part0325 moves6Part0326)
/-- Generated certificate helper. -/
noncomputable def moves6Part0328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0330 : MoveTable := (.node moves6Part0328 moves6Part0329)
/-- Generated certificate helper. -/
noncomputable def moves6Part0331 : MoveTable := (.node moves6Part0327 moves6Part0330)
/-- Generated certificate helper. -/
noncomputable def moves6Part0332 : MoveTable := (.node moves6Part0324 moves6Part0331)
/-- Generated certificate helper. -/
noncomputable def moves6Part0333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0335 : MoveTable := (.node moves6Part0333 moves6Part0334)
/-- Generated certificate helper. -/
noncomputable def moves6Part0336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0338 : MoveTable := (.node moves6Part0336 moves6Part0337)
/-- Generated certificate helper. -/
noncomputable def moves6Part0339 : MoveTable := (.node moves6Part0335 moves6Part0338)
/-- Generated certificate helper. -/
noncomputable def moves6Part0340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0342 : MoveTable := (.node moves6Part0340 moves6Part0341)
/-- Generated certificate helper. -/
noncomputable def moves6Part0343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0345 : MoveTable := (.node moves6Part0343 moves6Part0344)
/-- Generated certificate helper. -/
noncomputable def moves6Part0346 : MoveTable := (.node moves6Part0342 moves6Part0345)
/-- Generated certificate helper. -/
noncomputable def moves6Part0347 : MoveTable := (.node moves6Part0339 moves6Part0346)
/-- Generated certificate helper. -/
noncomputable def moves6Part0348 : MoveTable := (.node moves6Part0332 moves6Part0347)
/-- Generated certificate helper. -/
noncomputable def moves6Part0349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0351 : MoveTable := (.node moves6Part0349 moves6Part0350)
/-- Generated certificate helper. -/
noncomputable def moves6Part0352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0353 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0354 : MoveTable := (.node moves6Part0352 moves6Part0353)
/-- Generated certificate helper. -/
noncomputable def moves6Part0355 : MoveTable := (.node moves6Part0351 moves6Part0354)
/-- Generated certificate helper. -/
noncomputable def moves6Part0356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0357 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0358 : MoveTable := (.node moves6Part0356 moves6Part0357)
/-- Generated certificate helper. -/
noncomputable def moves6Part0359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0361 : MoveTable := (.node moves6Part0359 moves6Part0360)
/-- Generated certificate helper. -/
noncomputable def moves6Part0362 : MoveTable := (.node moves6Part0358 moves6Part0361)
/-- Generated certificate helper. -/
noncomputable def moves6Part0363 : MoveTable := (.node moves6Part0355 moves6Part0362)
/-- Generated certificate helper. -/
noncomputable def moves6Part0364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0365 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0366 : MoveTable := (.node moves6Part0364 moves6Part0365)
/-- Generated certificate helper. -/
noncomputable def moves6Part0367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0368 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0369 : MoveTable := (.node moves6Part0367 moves6Part0368)
/-- Generated certificate helper. -/
noncomputable def moves6Part0370 : MoveTable := (.node moves6Part0366 moves6Part0369)
/-- Generated certificate helper. -/
noncomputable def moves6Part0371 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0372 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0373 : MoveTable := (.node moves6Part0371 moves6Part0372)
/-- Generated certificate helper. -/
noncomputable def moves6Part0374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0376 : MoveTable := (.node moves6Part0374 moves6Part0375)
/-- Generated certificate helper. -/
noncomputable def moves6Part0377 : MoveTable := (.node moves6Part0373 moves6Part0376)
/-- Generated certificate helper. -/
noncomputable def moves6Part0378 : MoveTable := (.node moves6Part0370 moves6Part0377)
/-- Generated certificate helper. -/
noncomputable def moves6Part0379 : MoveTable := (.node moves6Part0363 moves6Part0378)
/-- Generated certificate helper. -/
noncomputable def moves6Part0380 : MoveTable := (.node moves6Part0348 moves6Part0379)
/-- Generated certificate helper. -/
noncomputable def moves6Part0381 : MoveTable := (.node moves6Part0317 moves6Part0380)
/-- Generated certificate helper. -/
noncomputable def moves6Part0382 : MoveTable := (.leaf (⟨2, 3, (18,
    0, 0), ((-1, 18, 6), (6, 6, -17), (-18, 1, -6)), 0x27, 0x298d0, 0,
    0x20ad03079a428e95e4dc5b2b8f8c13ab4c9acb⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0383 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (-6, -6, -17)), 0x4e, 0x4ad1, 0, 0xed0dd555c4a0470d29e5f0169dd60ed8dd089⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0384 : MoveTable := (.node moves6Part0382 moves6Part0383)
/-- Generated certificate helper. -/
noncomputable def moves6Part0385 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0), ((-1, 6, 18), (6, -17,
    6), (-18, -6, 1)), 0x1b, 0xd702, 0,
    0x150c4f41020e97efad2c891e0af51d18e36576⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0386 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (6, -17, -6)), 0x8d, 0x2046b, 0, 0x1a78d4172856acca1c7a2661f71ab098e22774⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0387 : MoveTable := (.node moves6Part0385 moves6Part0386)
/-- Generated certificate helper. -/
noncomputable def moves6Part0388 : MoveTable := (.node moves6Part0384 moves6Part0387)
/-- Generated certificate helper. -/
noncomputable def moves6Part0389 : MoveTable := (.leaf (⟨10, 6, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (-6, -17, -6)), 0x72, 0x2074a,
    0, 0x1a752c25b82b134d0fe425973056d63a3a6d24⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0390 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 6, 18), (-6,
    -17, 6), (18, -6, 1)), 0xe4, 0xd423, 0, 0x15049d000ea78892456f76f73283adc5cb2f26⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0391 : MoveTable := (.node moves6Part0389 moves6Part0390)
/-- Generated certificate helper. -/
noncomputable def moves6Part0392 : MoveTable := (.leaf (⟨10, 6, (18, 0, 0), ((-1, -18, 6), (-18,
    -1, -6), (6, -6, -17)), 0xb1, 0x429d, 0,
    0xed0162baaae183f3391b88c586cebb424929b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0393 : MoveTable := (.leaf (⟨2, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18, 1, -6)), 0xd8, 0x2909c, 0, 0x20a405333e01a9363b23cbda55c2670775d8d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0394 : MoveTable := (.node moves6Part0392 moves6Part0393)
/-- Generated certificate helper. -/
noncomputable def moves6Part0395 : MoveTable := (.node moves6Part0391 moves6Part0394)
/-- Generated certificate helper. -/
noncomputable def moves6Part0396 : MoveTable := (.node moves6Part0388 moves6Part0395)
/-- Generated certificate helper. -/
noncomputable def moves6Part0397 : MoveTable := (.leaf (⟨11, 11, (9, 0, 0), ((17, -6, -6), (6, 18,
    -1), (6, -1, 18)), 0xd8,
    0x1b1a, 0, 0x18e5cd238a045e838a0e0f526cd2cd9f46c357⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0398 : MoveTable := (.leaf (⟨1, 9, (10, 0, 0), ((-17, 6,
    -6), (6, 18, 1), (-6, 1, 18)), 0xd8, 0xb82a, 0, 0x2126940733d621f09db0769aa988c5f519d1d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0399 : MoveTable := (.node moves6Part0397 moves6Part0398)
/-- Generated certificate helper. -/
noncomputable def moves6Part0400 : MoveTable := (.leaf (⟨1, 10, (10, 0, 0), ((-17, -6, 6), (-6,
    18, 1), (6, 1, 18)), 0xd8, 0x1035c, 0,
    0x1ed0920940d5235059eaf80757173ccbab476c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0401 : MoveTable := (.leaf (⟨11, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (-6, -1, 18)), 0x27, 0x14e5, 0, 0x18e289111a66ba9f015701da3ed991b64bea0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0402 : MoveTable := (.node moves6Part0400 moves6Part0401)
/-- Generated certificate helper. -/
noncomputable def moves6Part0403 : MoveTable := (.node moves6Part0399 moves6Part0402)
/-- Generated certificate helper. -/
noncomputable def moves6Part0404 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2, 0x11ac4,
    0, 0x6bb4514d82f316558498a43b1dc836557eba1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0405 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, -6, 10), (10,
    -15, 6), (-6, -10, -15)), 0xc9, 0x3362, 0, 0x26b2abb73059220e04d17a94e05bc5fdc0dbc⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0406 : MoveTable := (.node moves6Part0404 moves6Part0405)
/-- Generated certificate helper. -/
noncomputable def moves6Part0407 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0), ((15, -6, 10), (-10,
    -15, 6), (6, -10, -15)), 0x63, 0x3529, 0,
    0x26c898edd556d2e8901d04ebe372c272e3478⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0408 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -10, -6), (-6,
    -15, 10), (10, 6, 15)), 0x87, 0x1181d, 0, 0x6b9dc1ba2236214c9c2b22ac9b0e39870f74f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0409 : MoveTable := (.node moves6Part0407 moves6Part0408)
/-- Generated certificate helper. -/
noncomputable def moves6Part0410 : MoveTable := (.node moves6Part0406 moves6Part0409)
/-- Generated certificate helper. -/
noncomputable def moves6Part0411 : MoveTable := (.node moves6Part0403 moves6Part0410)
/-- Generated certificate helper. -/
noncomputable def moves6Part0412 : MoveTable := (.node moves6Part0396 moves6Part0411)
/-- Generated certificate helper. -/
noncomputable def moves6Part0413 : MoveTable := (.leaf (⟨4, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15), (-6, -15,
    -10)), 0xe1, 0x18a54, 0, 0xc1abac25676c3a48b4681485e4f9f4b11e38d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0414 : MoveTable := (.leaf (⟨7, 14, (5, 0, 0),
    ((-15, -6, -10), (6, 10, -15), (-10, 15, 6)), 0xc6, 0xa760, 0,
    0x16346ed78ce8052445c9306740f26578dd3c3d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0415 : MoveTable := (.node moves6Part0413 moves6Part0414)
/-- Generated certificate helper. -/
noncomputable def moves6Part0416 : MoveTable := (.leaf (⟨7, 14, (14, 0, 0), ((15, -6,
    -10), (-6, 10, -15), (10, 15, 6)), 0x93, 0xa12b, 0,
    0x16305271bdb68360992892a6f2ac91e0ee85fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0417 : MoveTable := (.leaf (⟨4, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15), (6, -15, -10)), 0x4b, 0x1888d, 0, 0xc166f2a159d5a034859127897b37caf06f303⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0418 : MoveTable := (.node moves6Part0416 moves6Part0417)
/-- Generated certificate helper. -/
noncomputable def moves6Part0419 : MoveTable := (.node moves6Part0415 moves6Part0418)
/-- Generated certificate helper. -/
noncomputable def moves6Part0420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0421 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0422 : MoveTable := (.node moves6Part0420 moves6Part0421)
/-- Generated certificate helper. -/
noncomputable def moves6Part0423 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0424 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0425 : MoveTable := (.node moves6Part0423 moves6Part0424)
/-- Generated certificate helper. -/
noncomputable def moves6Part0426 : MoveTable := (.node moves6Part0422 moves6Part0425)
/-- Generated certificate helper. -/
noncomputable def moves6Part0427 : MoveTable := (.node moves6Part0419 moves6Part0426)
/-- Generated certificate helper. -/
noncomputable def moves6Part0428 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0430 : MoveTable := (.node moves6Part0428 moves6Part0429)
/-- Generated certificate helper. -/
noncomputable def moves6Part0431 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0432 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0433 : MoveTable := (.node moves6Part0431 moves6Part0432)
/-- Generated certificate helper. -/
noncomputable def moves6Part0434 : MoveTable := (.node moves6Part0430 moves6Part0433)
/-- Generated certificate helper. -/
noncomputable def moves6Part0435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0436 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0437 : MoveTable := (.node moves6Part0435 moves6Part0436)
/-- Generated certificate helper. -/
noncomputable def moves6Part0438 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0439 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0440 : MoveTable := (.node moves6Part0438 moves6Part0439)
/-- Generated certificate helper. -/
noncomputable def moves6Part0441 : MoveTable := (.node moves6Part0437 moves6Part0440)
/-- Generated certificate helper. -/
noncomputable def moves6Part0442 : MoveTable := (.node moves6Part0434 moves6Part0441)
/-- Generated certificate helper. -/
noncomputable def moves6Part0443 : MoveTable := (.node moves6Part0427 moves6Part0442)
/-- Generated certificate helper. -/
noncomputable def moves6Part0444 : MoveTable := (.node moves6Part0412 moves6Part0443)
/-- Generated certificate helper. -/
noncomputable def moves6Part0445 : MoveTable := (.leaf (⟨4, 3, (18,
    0, 0), ((21, 20, 0), (-20, 21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x815c84924f9b00152cc76c443,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0446 : MoveTable := (.leaf (⟨4, 3, (18, 0, 0), ((21, 0, 20), (-20, 0,
    21), (0, 29, 0)), 0x36, 0x2c2c2,
    0x225f22c10e981813354258cf1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0447 : MoveTable := (.node moves6Part0445 moves6Part0446)
/-- Generated certificate helper. -/
noncomputable def moves6Part0448 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c, 0x2c419, 0x93d24722050b01389c6b129a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0449 : MoveTable := (.leaf (⟨4, 3, (11, 0, 0),
    ((-21, 20, 0), (20, 21, 0), (0, 0, 29)), 0xb4, 0x2508b, 0x438b07c8890819318a2d3996a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0450 : MoveTable := (.node moves6Part0448 moves6Part0449)
/-- Generated certificate helper. -/
noncomputable def moves6Part0451 : MoveTable := (.node moves6Part0447 moves6Part0450)
/-- Generated certificate helper. -/
noncomputable def moves6Part0452 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (-16, -12, 21)), 0x93,
    0x19115, 0x9a8b04104061e2b78dc16c8c9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0453 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, 24, -16), (-16,
    -12, -21), (24, -11, -12)), 0xc9, 0x14e5, 0x180298a0d2235533b8ac83d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0454 : MoveTable := (.node moves6Part0452 moves6Part0453)
/-- Generated certificate helper. -/
noncomputable def moves6Part0455 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((3, 16, 24), (-24,
    -12, 11), (-16, 21, -12)), 0x87, 0xb82a,
    0x2200254e05644eb735e61a432, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0456 : MoveTable := (.leaf (⟨6, 8, (19, 0, 0), ((-3, -16, 24), (16,
    -21, -12),
    (-24, -12, -11)), 0x4b, 0x8953, 0x34a280a4609b5447b04e59e05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0457 : MoveTable := (.node moves6Part0455 moves6Part0456)
/-- Generated certificate helper. -/
noncomputable def moves6Part0458 : MoveTable := (.node moves6Part0454 moves6Part0457)
/-- Generated certificate helper. -/
noncomputable def moves6Part0459 : MoveTable := (.node moves6Part0451 moves6Part0458)
/-- Generated certificate helper. -/
noncomputable def moves6Part0460 : MoveTable := (.leaf (⟨6, 8, (10, 0, 0), ((3, -16, 24), (-16,
    -21, -12), (24, -12, -11)), 0xe1, 0x86ac,
    0x4464600d21229b32c0eb7098f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0461 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11),
    (16, 21, -12)), 0xd2, 0xb544, 0x101042c26a59e2c9052333dae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0462 : MoveTable := (.node moves6Part0460 moves6Part0461)
/-- Generated certificate helper. -/
noncomputable def moves6Part0463 : MoveTable := (.leaf (⟨6, 8, (19, 0,
    0), ((-3, 24, -16), (16, -12, -21), (-24, -11, -12)), 0x63, 0x1b1a,
    0x48403919119a9a412df0615c7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0464 : MoveTable := (.leaf (⟨9, 11, (19, 0, 0), ((-3, 24, 16), (24,
    11, -12),
    (16, -12, 21)), 0xc6, 0x19aa0, 0x81553008885c4ec49a4d0b86f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0465 : MoveTable := (.node moves6Part0463 moves6Part0464)
/-- Generated certificate helper. -/
noncomputable def moves6Part0466 : MoveTable := (.node moves6Part0462 moves6Part0465)
/-- Generated certificate helper. -/
noncomputable def moves6Part0467 : MoveTable := (.leaf (⟨7,
    19, (8, 0, 0), ((11, -24, -12), (24, 3, 16), (12, 16, -21)), 0x27, 0x1422b,
    0x505ab4c86403213444ee794c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0468 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, -24, 12), (24, 3,
    -16),
    (-12, -16, -21)), 0xd8, 0x29503, 0x2b8485022b9858f6a64624067, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0469 : MoveTable := (.node moves6Part0467 moves6Part0468)
/-- Generated certificate helper. -/
noncomputable def moves6Part0470 : MoveTable := (.leaf (⟨7, 19, (8,
    0, 0), ((11, -12, -24), (24, 16, 3), (12, -21, 16)), 0x1b, 0x2205d,
    0x924830a96d041933bd06889c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0471 : MoveTable := (.leaf (⟨3, 18, (21, 0, 0), ((-11, 12, -24), (-24,
    -16, 3),
    (12, -21, -16)), 0x1b, 0xd0d4, 0x8ad40120ae78593818e91b492, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0472 : MoveTable := (.node moves6Part0470 moves6Part0471)
/-- Generated certificate helper. -/
noncomputable def moves6Part0473 : MoveTable := (.node moves6Part0469 moves6Part0472)
/-- Generated certificate helper. -/
noncomputable def moves6Part0474 : MoveTable := (.node moves6Part0466 moves6Part0473)
/-- Generated certificate helper. -/
noncomputable def moves6Part0475 : MoveTable := (.node moves6Part0459 moves6Part0474)
/-- Generated certificate helper. -/
noncomputable def moves6Part0476 : MoveTable := (.leaf (⟨3, 18, (8, 0, 0), ((11, 12, -24), (24,
    -16, 3), (-12, -21, -16)), 0xe4,
    0xd898, 0x2971715029b02f911a349cd0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0477 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -12, -24),
    (-24,
    16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x191326ad419b2002b851321e7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0478 : MoveTable := (.node moves6Part0476 moves6Part0477)
/-- Generated certificate helper. -/
noncomputable def moves6Part0479 : MoveTable := (.leaf (⟨3,
    18, (21, 0, 0), ((-11, -24, 12), (-24, 3, -16), (12, -16, -21)), 0x27, 0x29622,
    0x409c55c40a7b03338e043492d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0480 : MoveTable := (.leaf (⟨7, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (-12, 16, -21)), 0xd8, 0x14741, 0x5b42a20e499c180118af71e28, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0481 : MoveTable := (.node moves6Part0479 moves6Part0480)
/-- Generated certificate helper. -/
noncomputable def moves6Part0482 : MoveTable := (.node moves6Part0478 moves6Part0481)
/-- Generated certificate helper. -/
noncomputable def moves6Part0483 : MoveTable := (.leaf (⟨10,
    25, (11, 0, 0), ((-21, 16, 12), (-12, -24, 11), (-16, -3, -24)), 0x87, 0x232a8,
    0x8948a688064386183e7259d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0484 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, -16, 12), (-16,
    -3, 24),
    (-12, -24, -11)), 0xe1, 0xd702, 0x21cb3500cf82c618b98d12249, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0485 : MoveTable := (.node moves6Part0483 moves6Part0484)
/-- Generated certificate helper. -/
noncomputable def moves6Part0486 : MoveTable := (.leaf (⟨10, 25,
    (11, 0, 0), ((-21, 12, 16), (-12, 11, -24), (-16, -24, -3)), 0x93, 0x1c445,
    0x134c02c54440dc19ae097b247, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0487 : MoveTable := (.leaf (⟨9, 20, (11, 0, 0), ((-21, 12, -16), (16,
    24, -3),
    (12, -11, -24)), 0x63, 0x2909c, 0x33d402cc870ac704352e9444c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0488 : MoveTable := (.node moves6Part0486 moves6Part0487)
/-- Generated certificate helper. -/
noncomputable def moves6Part0489 : MoveTable := (.node moves6Part0485 moves6Part0488)
/-- Generated certificate helper. -/
noncomputable def moves6Part0490 : MoveTable := (.node moves6Part0482 moves6Part0489)
/-- Generated certificate helper. -/
noncomputable def moves6Part0491 : MoveTable := (.leaf (⟨9, 20, (18, 0, 0), ((21, 12, -16), (-16,
    24, -3), (-12, -11, -24)), 0xc9, 0x298d0,
    0x29e63926580d6160a32725a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0492 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 12, 16), (12,
    11, -24),
    (16, -24, -3)), 0xc6, 0x1ca0a, 0x19a222a250b8683c98f4c173, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0493 : MoveTable := (.node moves6Part0491 moves6Part0492)
/-- Generated certificate helper. -/
noncomputable def moves6Part0494 : MoveTable := (.leaf (⟨9, 20, (11,
    0, 0), ((-21, -16, 12), (16, -3, 24), (12, -24, -11)), 0x4b, 0xd423,
    0x994e47980a08d704c9026b1d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0495 : MoveTable := (.leaf (⟨10, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24, 11),
    (16, -3, -24)), 0xd2, 0x23151, 0x510b13004d08dc8624eb94df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0496 : MoveTable := (.node moves6Part0494 moves6Part0495)
/-- Generated certificate helper. -/
noncomputable def moves6Part0497 : MoveTable := (.node moves6Part0493 moves6Part0496)
/-- Generated certificate helper. -/
noncomputable def moves6Part0498 : MoveTable := (.leaf (⟨0,
    29, (0, 16, 0), ((-29, 0, 0), (0, 20, -21), (0, 21, 20)), 0x1b, 0x2c419,
    0x731ed0944619c049ad328a910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0499 : MoveTable := (.leaf (⟨0, 29, (0, 11, 0), ((-29, 0, 0), (0, -21,
    20), (0,
    20, 21)), 0x27, 0x2508b, 0x284c2639af180e44c6685c24a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0500 : MoveTable := (.node moves6Part0498 moves6Part0499)
/-- Generated certificate helper. -/
noncomputable def moves6Part0501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0503 : MoveTable := (.node moves6Part0501 moves6Part0502)
/-- Generated certificate helper. -/
noncomputable def moves6Part0504 : MoveTable := (.node moves6Part0500 moves6Part0503)
/-- Generated certificate helper. -/
noncomputable def moves6Part0505 : MoveTable := (.node moves6Part0497 moves6Part0504)
/-- Generated certificate helper. -/
noncomputable def moves6Part0506 : MoveTable := (.node moves6Part0490 moves6Part0505)
/-- Generated certificate helper. -/
noncomputable def moves6Part0507 : MoveTable := (.node moves6Part0475 moves6Part0506)
/-- Generated certificate helper. -/
noncomputable def moves6Part0508 : MoveTable := (.node moves6Part0444 moves6Part0507)
/-- Generated certificate helper. -/
noncomputable def moves6Part0509 : MoveTable := (.node moves6Part0381 moves6Part0508)
/-- Generated certificate helper. -/
noncomputable def moves6Part0510 : MoveTable := (.node moves6Part0254 moves6Part0509)
/-- Generated certificate helper. -/
noncomputable def moves6Part0511 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x14e5,
    0x98d45338e94458b6be0291001, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0512 : MoveTable := (.leaf (⟨10, 3, (2,
    0, 0), ((-1, 2, -2), (-2, -2, -1), (-2, 1, 2)), 0, 0x1a14c, 0x4c0440054d7ad128ccee33065,
    0x2fa7c38d4c97db06a08d278128c7c8f6471588⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0513 : MoveTable := (.node moves6Part0511 moves6Part0512)
/-- Generated certificate helper. -/
noncomputable def moves6Part0514 : MoveTable := (.leaf (⟨4, 0, (1, 0, 0), ((1, 2, -2),
    (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x31dc99a86562d1100644809af,
    0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0515 : MoveTable := (.leaf (⟨10, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0516 : MoveTable := (.node moves6Part0514 moves6Part0515)
/-- Generated certificate helper. -/
noncomputable def moves6Part0517 : MoveTable := (.node moves6Part0513 moves6Part0516)
/-- Generated certificate helper. -/
noncomputable def moves6Part0518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0520 : MoveTable := (.node moves6Part0518 moves6Part0519)
/-- Generated certificate helper. -/
noncomputable def moves6Part0521 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0523 : MoveTable := (.node moves6Part0521 moves6Part0522)
/-- Generated certificate helper. -/
noncomputable def moves6Part0524 : MoveTable := (.node moves6Part0520 moves6Part0523)
/-- Generated certificate helper. -/
noncomputable def moves6Part0525 : MoveTable := (.node moves6Part0517 moves6Part0524)
/-- Generated certificate helper. -/
noncomputable def moves6Part0526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0527 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0528 : MoveTable := (.node moves6Part0526 moves6Part0527)
/-- Generated certificate helper. -/
noncomputable def moves6Part0529 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0531 : MoveTable := (.node moves6Part0529 moves6Part0530)
/-- Generated certificate helper. -/
noncomputable def moves6Part0532 : MoveTable := (.node moves6Part0528 moves6Part0531)
/-- Generated certificate helper. -/
noncomputable def moves6Part0533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0535 : MoveTable := (.node moves6Part0533 moves6Part0534)
/-- Generated certificate helper. -/
noncomputable def moves6Part0536 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0538 : MoveTable := (.node moves6Part0536 moves6Part0537)
/-- Generated certificate helper. -/
noncomputable def moves6Part0539 : MoveTable := (.node moves6Part0535 moves6Part0538)
/-- Generated certificate helper. -/
noncomputable def moves6Part0540 : MoveTable := (.node moves6Part0532 moves6Part0539)
/-- Generated certificate helper. -/
noncomputable def moves6Part0541 : MoveTable := (.node moves6Part0525 moves6Part0540)
/-- Generated certificate helper. -/
noncomputable def moves6Part0542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0543 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0544 : MoveTable := (.node moves6Part0542 moves6Part0543)
/-- Generated certificate helper. -/
noncomputable def moves6Part0545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0546 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0547 : MoveTable := (.node moves6Part0545 moves6Part0546)
/-- Generated certificate helper. -/
noncomputable def moves6Part0548 : MoveTable := (.node moves6Part0544 moves6Part0547)
/-- Generated certificate helper. -/
noncomputable def moves6Part0549 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0551 : MoveTable := (.node moves6Part0549 moves6Part0550)
/-- Generated certificate helper. -/
noncomputable def moves6Part0552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0554 : MoveTable := (.node moves6Part0552 moves6Part0553)
/-- Generated certificate helper. -/
noncomputable def moves6Part0555 : MoveTable := (.node moves6Part0551 moves6Part0554)
/-- Generated certificate helper. -/
noncomputable def moves6Part0556 : MoveTable := (.node moves6Part0548 moves6Part0555)
/-- Generated certificate helper. -/
noncomputable def moves6Part0557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0558 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0559 : MoveTable := (.node moves6Part0557 moves6Part0558)
/-- Generated certificate helper. -/
noncomputable def moves6Part0560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0561 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0562 : MoveTable := (.node moves6Part0560 moves6Part0561)
/-- Generated certificate helper. -/
noncomputable def moves6Part0563 : MoveTable := (.node moves6Part0559 moves6Part0562)
/-- Generated certificate helper. -/
noncomputable def moves6Part0564 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0566 : MoveTable := (.node moves6Part0564 moves6Part0565)
/-- Generated certificate helper. -/
noncomputable def moves6Part0567 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0569 : MoveTable := (.node moves6Part0567 moves6Part0568)
/-- Generated certificate helper. -/
noncomputable def moves6Part0570 : MoveTable := (.node moves6Part0566 moves6Part0569)
/-- Generated certificate helper. -/
noncomputable def moves6Part0571 : MoveTable := (.node moves6Part0563 moves6Part0570)
/-- Generated certificate helper. -/
noncomputable def moves6Part0572 : MoveTable := (.node moves6Part0556 moves6Part0571)
/-- Generated certificate helper. -/
noncomputable def moves6Part0573 : MoveTable := (.node moves6Part0541 moves6Part0572)
/-- Generated certificate helper. -/
noncomputable def moves6Part0574 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0575 : MoveTable := (.leaf (⟨6, 2, (2, 0, 0), ((3, 0, 4), (0, -5, 0),
    (-4, 0, 3)), 0x39, 0, 0x191012a847901a64cdd08b16f,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0576 : MoveTable := (.node moves6Part0574 moves6Part0575)
/-- Generated certificate helper. -/
noncomputable def moves6Part0577 : MoveTable := (.leaf (⟨8, 1, (3, 0, 0), ((-3, 0, 4), (0,
    -5, 0), (-4, 0, -3)), 0x39, 0, 0x24a230d643c42e82a6d7c988,
    0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0578 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (4, 3, 0)), 0x2d, 0, 0x1988b480453862e9be0c521b2, 0xe9dd4c8c5af9181658be6da69449339d141c1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0579 : MoveTable := (.node moves6Part0577 moves6Part0578)
/-- Generated certificate helper. -/
noncomputable def moves6Part0580 : MoveTable := (.node moves6Part0576 moves6Part0579)
/-- Generated certificate helper. -/
noncomputable def moves6Part0581 : MoveTable := (.leaf (⟨3, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x21c034a16a6b1ee90833818b1, 0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0582 : MoveTable := (.leaf (⟨3, 4, (0, 2,
    0), ((5, 0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x4ad0a200e37b9ac2c6060ce42,
    0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0583 : MoveTable := (.node moves6Part0581 moves6Part0582)
/-- Generated certificate helper. -/
noncomputable def moves6Part0584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0586 : MoveTable := (.node moves6Part0584 moves6Part0585)
/-- Generated certificate helper. -/
noncomputable def moves6Part0587 : MoveTable := (.node moves6Part0583 moves6Part0586)
/-- Generated certificate helper. -/
noncomputable def moves6Part0588 : MoveTable := (.node moves6Part0580 moves6Part0587)
/-- Generated certificate helper. -/
noncomputable def moves6Part0589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0591 : MoveTable := (.node moves6Part0589 moves6Part0590)
/-- Generated certificate helper. -/
noncomputable def moves6Part0592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0594 : MoveTable := (.node moves6Part0592 moves6Part0593)
/-- Generated certificate helper. -/
noncomputable def moves6Part0595 : MoveTable := (.node moves6Part0591 moves6Part0594)
/-- Generated certificate helper. -/
noncomputable def moves6Part0596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0598 : MoveTable := (.node moves6Part0596 moves6Part0597)
/-- Generated certificate helper. -/
noncomputable def moves6Part0599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0601 : MoveTable := (.node moves6Part0599 moves6Part0600)
/-- Generated certificate helper. -/
noncomputable def moves6Part0602 : MoveTable := (.node moves6Part0598 moves6Part0601)
/-- Generated certificate helper. -/
noncomputable def moves6Part0603 : MoveTable := (.node moves6Part0595 moves6Part0602)
/-- Generated certificate helper. -/
noncomputable def moves6Part0604 : MoveTable := (.node moves6Part0588 moves6Part0603)
/-- Generated certificate helper. -/
noncomputable def moves6Part0605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0607 : MoveTable := (.node moves6Part0605 moves6Part0606)
/-- Generated certificate helper. -/
noncomputable def moves6Part0608 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0609 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0610 : MoveTable := (.node moves6Part0608 moves6Part0609)
/-- Generated certificate helper. -/
noncomputable def moves6Part0611 : MoveTable := (.node moves6Part0607 moves6Part0610)
/-- Generated certificate helper. -/
noncomputable def moves6Part0612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0613 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0614 : MoveTable := (.node moves6Part0612 moves6Part0613)
/-- Generated certificate helper. -/
noncomputable def moves6Part0615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0617 : MoveTable := (.node moves6Part0615 moves6Part0616)
/-- Generated certificate helper. -/
noncomputable def moves6Part0618 : MoveTable := (.node moves6Part0614 moves6Part0617)
/-- Generated certificate helper. -/
noncomputable def moves6Part0619 : MoveTable := (.node moves6Part0611 moves6Part0618)
/-- Generated certificate helper. -/
noncomputable def moves6Part0620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0621 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0622 : MoveTable := (.node moves6Part0620 moves6Part0621)
/-- Generated certificate helper. -/
noncomputable def moves6Part0623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0624 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0625 : MoveTable := (.node moves6Part0623 moves6Part0624)
/-- Generated certificate helper. -/
noncomputable def moves6Part0626 : MoveTable := (.node moves6Part0622 moves6Part0625)
/-- Generated certificate helper. -/
noncomputable def moves6Part0627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0628 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0629 : MoveTable := (.node moves6Part0627 moves6Part0628)
/-- Generated certificate helper. -/
noncomputable def moves6Part0630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0632 : MoveTable := (.node moves6Part0630 moves6Part0631)
/-- Generated certificate helper. -/
noncomputable def moves6Part0633 : MoveTable := (.node moves6Part0629 moves6Part0632)
/-- Generated certificate helper. -/
noncomputable def moves6Part0634 : MoveTable := (.node moves6Part0626 moves6Part0633)
/-- Generated certificate helper. -/
noncomputable def moves6Part0635 : MoveTable := (.node moves6Part0619 moves6Part0634)
/-- Generated certificate helper. -/
noncomputable def moves6Part0636 : MoveTable := (.node moves6Part0604 moves6Part0635)
/-- Generated certificate helper. -/
noncomputable def moves6Part0637 : MoveTable := (.node moves6Part0573 moves6Part0636)
/-- Generated certificate helper. -/
noncomputable def moves6Part0638 : MoveTable := (.leaf (⟨4, 1, (1,
    0, 0), ((1, -18, -6), (-18, 1, -6), (6, 6, -17)), 0xe4, 0x23a42, 0,
    0x248c0b457106ae1da9b31f0a87b104ef9a2f66⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0639 : MoveTable := (.leaf (⟨2, 7, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (6, 6, 17)), 0x1b, 0x58ca, 0, 0xcc15974540804f4f3961d10edfc68ef9d54a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0640 : MoveTable := (.node moves6Part0638 moves6Part0639)
/-- Generated certificate helper. -/
noncomputable def moves6Part0641 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0xafbb2a219d06853b25356ee071a06e714d899⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0642 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6, -17, -6)), 0x27, 0x2b460, 0, 0x2697ec79584a4bb1dd899a8072d4c0a5051eba⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0643 : MoveTable := (.node moves6Part0641 moves6Part0642)
/-- Generated certificate helper. -/
noncomputable def moves6Part0644 : MoveTable := (.node moves6Part0640 moves6Part0643)
/-- Generated certificate helper. -/
noncomputable def moves6Part0645 : MoveTable := (.leaf (⟨7, 4, (1, 0, 0), ((1, 6, -18), (6, 17,
    6), (-18, 6, 1)), 0x4e, 0x2a318, 0,
    0x1e541867a8aec5b94deca149c41bc6b81cd889⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0646 : MoveTable := (.leaf (⟨1, 0, (18, 0, 0), ((-1, -6, -18), (18,
    -6, 1), (6, 17, -6)), 0x72, 0x1d062, 0, 0x133291611e5fb6a226776ec94302b501cd1eaa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0647 : MoveTable := (.node moves6Part0645 moves6Part0646)
/-- Generated certificate helper. -/
noncomputable def moves6Part0648 : MoveTable := (.leaf (⟨4, 1, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (6, -6, -17)), 0x4e, 0x1c445, 0,
    0x1121a9c4d17027c2cc6a787be413ec6a132f74⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0649 : MoveTable := (.leaf (⟨2, 1, (1, 0, 0), ((1, 18, 6), (-18, -1,
    6), (6, -6, 17)), 0x1b, 0x2340d, 0, 0x24850c8e2e85883d964b4fccde608f43536d74⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0650 : MoveTable := (.node moves6Part0648 moves6Part0649)
/-- Generated certificate helper. -/
noncomputable def moves6Part0651 : MoveTable := (.node moves6Part0647 moves6Part0650)
/-- Generated certificate helper. -/
noncomputable def moves6Part0652 : MoveTable := (.node moves6Part0644 moves6Part0651)
/-- Generated certificate helper. -/
noncomputable def moves6Part0653 : MoveTable := (.leaf (⟨9, 9, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (6, -1, 18)), 0x72,
    0x19942, 0, 0x2502b4e07984be0fa40d93b5550cbe23a9ba99⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0654 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, -6,
    6), (-6, -18, -1), (6, -1, -18)), 0xd8, 0xb82a, 0,
    0x2126940733d621f09db0769aa988c5f519d1d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0655 : MoveTable := (.node moves6Part0653 moves6Part0654)
/-- Generated certificate helper. -/
noncomputable def moves6Part0656 : MoveTable := (.leaf (⟨9, 9, (9, 0, 0), ((17, 6, -6),
    (-6, 18, 1), (6, 1, 18)), 0x27, 0xb544, 0, 0x21212de6380ad4ec36e93838eaf843155cba93⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0657 : MoveTable := (.leaf (⟨7, 9, (9, 0, 0), ((17, 6, 6), (-6, 18,
    -1), (6, 1, -18)), 0x8d, 0x1942c, 0,
    0x250588cf01da5da6c12747cd4717622aacd1d3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0658 : MoveTable := (.node moves6Part0656 moves6Part0657)
/-- Generated certificate helper. -/
noncomputable def moves6Part0659 : MoveTable := (.node moves6Part0655 moves6Part0658)
/-- Generated certificate helper. -/
noncomputable def moves6Part0660 : MoveTable := (.leaf (⟨0, 18, (14, 0, 0), ((15,
    10, 6), (-6, 15, -10), (-10, 6, 15)), 0x87, 0xa8c5, 0,
    0x6abc135d02d20e17941c85335fd8b27476f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0661 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, 6, -10), (-10,
    15, -6), (6, 10, 15)), 0xc9, 0x3362, 0, 0x26b2abb73059220e04d17a94e05bc5fdc0dbc⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0662 : MoveTable := (.node moves6Part0660 moves6Part0661)
/-- Generated certificate helper. -/
noncomputable def moves6Part0663 : MoveTable := (.leaf (⟨9, 19, (5, 0, 0), ((-15, 6, -10), (-10,
    -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0,
    0x49b0671a68b9a93661a0ebec1d853d8de4817⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0664 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x477d037c2dba41945da6a0b45d3e4a041f72c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0665 : MoveTable := (.node moves6Part0663 moves6Part0664)
/-- Generated certificate helper. -/
noncomputable def moves6Part0666 : MoveTable := (.node moves6Part0662 moves6Part0665)
/-- Generated certificate helper. -/
noncomputable def moves6Part0667 : MoveTable := (.node moves6Part0659 moves6Part0666)
/-- Generated certificate helper. -/
noncomputable def moves6Part0668 : MoveTable := (.node moves6Part0652 moves6Part0667)
/-- Generated certificate helper. -/
noncomputable def moves6Part0669 : MoveTable := (.leaf (⟨0, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10,
    -6, 15)), 0x87, 0xaa1c, 0, 0xa0cb6a336b0f5a8e82585766dd3875320d391⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0670 : MoveTable := (.leaf (⟨9, 19, (5, 0,
    0), ((-15, -6, -10), (-10, 15, 6), (6, 10, -15)), 0xc9, 0x3529, 0,
    0x1222e69a9c6c13ac68d9aa46354f763b0bc81c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0671 : MoveTable := (.node moves6Part0669 moves6Part0670)
/-- Generated certificate helper. -/
noncomputable def moves6Part0672 : MoveTable := (.leaf (⟨10, 16, (14, 0, 0), ((15, -6,
    -10), (-10, -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0xc1165ccaeeca5e934380887f6f181653e0db8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0673 : MoveTable := (.leaf (⟨2, 15, (14, 0, 0), ((15, 10, -6), (-10,
    6,
    -15), (-6, 15, 10)), 0x1e, 0x18a54, 0, 0xe26eb0b0ddf4a8369515068139274ed167723⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0674 : MoveTable := (.node moves6Part0672 moves6Part0673)
/-- Generated certificate helper. -/
noncomputable def moves6Part0675 : MoveTable := (.node moves6Part0671 moves6Part0674)
/-- Generated certificate helper. -/
noncomputable def moves6Part0676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0677 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0678 : MoveTable := (.node moves6Part0676 moves6Part0677)
/-- Generated certificate helper. -/
noncomputable def moves6Part0679 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0680 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0681 : MoveTable := (.node moves6Part0679 moves6Part0680)
/-- Generated certificate helper. -/
noncomputable def moves6Part0682 : MoveTable := (.node moves6Part0678 moves6Part0681)
/-- Generated certificate helper. -/
noncomputable def moves6Part0683 : MoveTable := (.node moves6Part0675 moves6Part0682)
/-- Generated certificate helper. -/
noncomputable def moves6Part0684 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0686 : MoveTable := (.node moves6Part0684 moves6Part0685)
/-- Generated certificate helper. -/
noncomputable def moves6Part0687 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0688 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0689 : MoveTable := (.node moves6Part0687 moves6Part0688)
/-- Generated certificate helper. -/
noncomputable def moves6Part0690 : MoveTable := (.node moves6Part0686 moves6Part0689)
/-- Generated certificate helper. -/
noncomputable def moves6Part0691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0692 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0693 : MoveTable := (.node moves6Part0691 moves6Part0692)
/-- Generated certificate helper. -/
noncomputable def moves6Part0694 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0695 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0696 : MoveTable := (.node moves6Part0694 moves6Part0695)
/-- Generated certificate helper. -/
noncomputable def moves6Part0697 : MoveTable := (.node moves6Part0693 moves6Part0696)
/-- Generated certificate helper. -/
noncomputable def moves6Part0698 : MoveTable := (.node moves6Part0690 moves6Part0697)
/-- Generated certificate helper. -/
noncomputable def moves6Part0699 : MoveTable := (.node moves6Part0683 moves6Part0698)
/-- Generated certificate helper. -/
noncomputable def moves6Part0700 : MoveTable := (.node moves6Part0668 moves6Part0699)
/-- Generated certificate helper. -/
noncomputable def moves6Part0701 : MoveTable := (.leaf (⟨7, 2, (18,
    0, 0), ((21, 20, 0), (0, 0, 29), (-20, 21, 0)), 0x2d, 0x2c419, 0x69e68505f2744444ac6583006,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0702 : MoveTable := (.leaf (⟨2, 1, (11, 0, 0), ((-21, 0, -20), (0,
    -29, 0), (-20, 0, 21)), 0x6c, 0x2c053,
    0x2dd03452c90da513d0151c93, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0703 : MoveTable := (.node moves6Part0701 moves6Part0702)
/-- Generated certificate helper. -/
noncomputable def moves6Part0704 : MoveTable := (.leaf (⟨8, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6, 0x2c053, 0x9b5077aa411389180c0932d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0705 : MoveTable := (.leaf (⟨7, 2, (18, 0, 0),
    ((21, -20, 0), (0, 0, 29), (-20, -21, 0)), 0xd2, 0x2521a, 0x53c326cce8111d101a0c1952b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0706 : MoveTable := (.node moves6Part0704 moves6Part0705)
/-- Generated certificate helper. -/
noncomputable def moves6Part0707 : MoveTable := (.node moves6Part0703 moves6Part0706)
/-- Generated certificate helper. -/
noncomputable def moves6Part0708 : MoveTable := (.leaf (⟨3, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63,
    0x1035c, 0x724ed404028958b91a6483c6a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0709 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11,
    -12), (16, 12, 21)), 0x93, 0x10665, 0x38cab9a45003d12230cd8b941, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0710 : MoveTable := (.node moves6Part0708 moves6Part0709)
/-- Generated certificate helper. -/
noncomputable def moves6Part0711 : MoveTable := (.leaf (⟨10, 7,
    (19, 0, 0), ((-3, -16, -24), (-16, 21, -12), (24, 12, -11)), 0xe1, 0x1a868,
    0x3a8865c641740697b1a502053, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0712 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, -16, 24), (24,
    12, 11),
    (16, -21, -12)), 0x2d, 0x19942, 0x2ce0a120048b1676b8cf48e41, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0713 : MoveTable := (.node moves6Part0711 moves6Part0712)
/-- Generated certificate helper. -/
noncomputable def moves6Part0714 : MoveTable := (.node moves6Part0710 moves6Part0713)
/-- Generated certificate helper. -/
noncomputable def moves6Part0715 : MoveTable := (.node moves6Part0707 moves6Part0714)
/-- Generated certificate helper. -/
noncomputable def moves6Part0716 : MoveTable := (.leaf (⟨10, 7, (19, 0, 0), ((-3, 16, -24), (-16,
    -21, -12), (24, -12, -11)), 0x1e, 0x1306c,
    0x5ca21391461a5d014c08695ec, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0717 : MoveTable := (.leaf (⟨5, 11, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11),
    (16, 21, -12)), 0xd2, 0xb544, 0x101042c26a59e2c9052333dae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0718 : MoveTable := (.node moves6Part0716 moves6Part0717)
/-- Generated certificate helper. -/
noncomputable def moves6Part0719 : MoveTable := (.leaf (⟨3, 9, (10, 0,
    0), ((3, -24, 16), (-16, 12, 21), (-24, -11, -12)), 0x36, 0x2959, 0x4002271d2d62e251aa0f99246,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0720 : MoveTable := (.leaf (⟨7, 4, (10, 0, 0), ((3, -24, -16), (24,
    11, -12), (16, -12, 21)), 0x39, 0x2a63,
    0x989303946b4480f5062e3348c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0721 : MoveTable := (.node moves6Part0719 moves6Part0720)
/-- Generated certificate helper. -/
noncomputable def moves6Part0722 : MoveTable := (.node moves6Part0718 moves6Part0721)
/-- Generated certificate helper. -/
noncomputable def moves6Part0723 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, 24, 12),
    (-12, -16, 21), (24, 3, 16)), 0x4e, 0x1c0a9, 0x415ea5c0e01b6324cc8c71841, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0724 : MoveTable := (.leaf (⟨5, 14,
    (8, 0, 0), ((11, -24, 12), (-12, -16, -21), (-24, -3, 16)), 0xb1, 0x28711,
    0x3302940e6a915ae7ae02044e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0725 : MoveTable := (.node moves6Part0723 moves6Part0724)
/-- Generated certificate helper. -/
noncomputable def moves6Part0726 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, 12, 24), (24,
    16,
    3), (-12, 21, -16)), 0xb1, 0x2a644, 0x6ac453a1323320f0cd4071223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0727 : MoveTable := (.leaf (⟨9, 12, (8, 0,
    0), ((11, -12, 24), (-24, -16, 3), (-12, 21, 16)), 0xb1, 0xc615, 0x725062287199e0f6002b2c84d,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0728 : MoveTable := (.node moves6Part0726 moves6Part0727)
/-- Generated certificate helper. -/
noncomputable def moves6Part0729 : MoveTable := (.node moves6Part0725 moves6Part0728)
/-- Generated certificate helper. -/
noncomputable def moves6Part0730 : MoveTable := (.node moves6Part0722 moves6Part0729)
/-- Generated certificate helper. -/
noncomputable def moves6Part0731 : MoveTable := (.node moves6Part0715 moves6Part0730)
/-- Generated certificate helper. -/
noncomputable def moves6Part0732 : MoveTable := (.leaf (⟨8, 13, (21, 0, 0), ((-11, -12, 24), (24,
    -16,
    3), (-12, -21, -16)), 0x1b, 0x15843, 0x3a5126896583ccc88dc450033, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0733 : MoveTable := (.leaf (⟨9, 12, (8, 0,
    0), ((11, 12, 24), (-24, 16, 3), (-12, -21, 16)), 0x1b, 0x21a13, 0x20d517212683e67134b20ad80,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0734 : MoveTable := (.node moves6Part0732 moves6Part0733)
/-- Generated certificate helper. -/
noncomputable def moves6Part0735 : MoveTable := (.leaf (⟨4, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16, 21), (24, -3, 16)), 0xe4,
    0x232a8, 0x59e0043caa8c86d105c623133, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0736 : MoveTable := (.leaf (⟨5, 14, (8, 0, 0), ((11, 24, 12), (-12,
    16,
    -21), (-24, 3, 16)), 0x1b, 0x5313, 0x44c6a305896ba4539011809eb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0737 : MoveTable := (.node moves6Part0735 moves6Part0736)
/-- Generated certificate helper. -/
noncomputable def moves6Part0738 : MoveTable := (.node moves6Part0734 moves6Part0737)
/-- Generated certificate helper. -/
noncomputable def moves6Part0739 : MoveTable := (.leaf (⟨2, 26, (18, 0, 0), ((21, -16, -12), (16,
    3, 24), (-12, -24, 11)), 0x1e, 0x210ea,
    0x99808784624b0e58ba505116d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0740 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, -16, 12), (-12,
    -24,
    -11), (16, 3, -24)), 0x87, 0x5313, 0x10d240c4e8a8e59b1af0a60b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0741 : MoveTable := (.node moves6Part0739 moves6Part0740)
/-- Generated certificate helper. -/
noncomputable def moves6Part0742 : MoveTable := (.leaf (⟨9, 25,
    (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x134c02c54440dc19ae097b247, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0743 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, -12, 16), (16,
    24, -3),
    (12, -11, -24)), 0x9c, 0x2a644, 0xb12714060320935b94d8c8af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0744 : MoveTable := (.node moves6Part0742 moves6Part0743)
/-- Generated certificate helper. -/
noncomputable def moves6Part0745 : MoveTable := (.node moves6Part0741 moves6Part0744)
/-- Generated certificate helper. -/
noncomputable def moves6Part0746 : MoveTable := (.node moves6Part0738 moves6Part0745)
/-- Generated certificate helper. -/
noncomputable def moves6Part0747 : MoveTable := (.leaf (⟨9, 25, (18, 0, 0), ((21, 12, -16), (12,
    11, 24), (16, -24, 3)), 0x39, 0x23a42,
    0x2aa24119a07050391dec8266b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0748 : MoveTable := (.leaf (⟨4, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3),
    (12, 11, -24)), 0xc9, 0x15843, 0x10e000a58724cc82be325356e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0749 : MoveTable := (.node moves6Part0747 moves6Part0748)
/-- Generated certificate helper. -/
noncomputable def moves6Part0750 : MoveTable := (.leaf (⟨2, 20, (18,
    0, 0), ((21, 16, -12), (-16, 3, -24), (-12, 24, 11)), 0x4b, 0xd423,
    0x994e47980a08d704c9026b1d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0751 : MoveTable := (.leaf (⟨11, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11),
    (16, -3, -24)), 0x78, 0x28711, 0x4086e018923962a82c296be6c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0752 : MoveTable := (.node moves6Part0750 moves6Part0751)
/-- Generated certificate helper. -/
noncomputable def moves6Part0753 : MoveTable := (.node moves6Part0749 moves6Part0752)
/-- Generated certificate helper. -/
noncomputable def moves6Part0754 : MoveTable := (.leaf (⟨3,
    28, (0, 16, 0), ((29, 0, 0), (0, 20, -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x8c27238c80284c27a56d7214c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0755 : MoveTable := (.leaf (⟨3, 28, (0, 13, 0), ((29, 0, 0), (0, -20,
    -21), (0,
    21, -20)), 0x1b, 0x2c2c2, 0x390608ce12308a1531c85b5e9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0756 : MoveTable := (.node moves6Part0754 moves6Part0755)
/-- Generated certificate helper. -/
noncomputable def moves6Part0757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0758 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0759 : MoveTable := (.node moves6Part0757 moves6Part0758)
/-- Generated certificate helper. -/
noncomputable def moves6Part0760 : MoveTable := (.node moves6Part0756 moves6Part0759)
/-- Generated certificate helper. -/
noncomputable def moves6Part0761 : MoveTable := (.node moves6Part0753 moves6Part0760)
/-- Generated certificate helper. -/
noncomputable def moves6Part0762 : MoveTable := (.node moves6Part0746 moves6Part0761)
/-- Generated certificate helper. -/
noncomputable def moves6Part0763 : MoveTable := (.node moves6Part0731 moves6Part0762)
/-- Generated certificate helper. -/
noncomputable def moves6Part0764 : MoveTable := (.node moves6Part0700 moves6Part0763)
/-- Generated certificate helper. -/
noncomputable def moves6Part0765 : MoveTable := (.node moves6Part0637 moves6Part0764)
/-- Generated certificate helper. -/
noncomputable def moves6Part0766 : MoveTable := (.leaf (⟨0, 3, (2, 0, 0), ((-1, 2, 2), (-2, 1,
    -2), (-2, -2, 1)), 0, 0x1a225,
    0x811220b40a5c9e87326588ce6, 0x2fa6ca1d7af8905038b4eb138d4416cd963905⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0767 : MoveTable := (.leaf (⟨4, 1, (2, 0,
    0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0768 : MoveTable := (.node moves6Part0766 moves6Part0767)
/-- Generated certificate helper. -/
noncomputable def moves6Part0769 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, 2, 1), (2, 1, 2)), 0, 0x19aa0, 0x28de88ac017255020a679198d,
    0x2dbe2a686762eccab0050572e87831d614b48f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0770 : MoveTable := (.leaf (⟨7, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0771 : MoveTable := (.node moves6Part0769 moves6Part0770)
/-- Generated certificate helper. -/
noncomputable def moves6Part0772 : MoveTable := (.node moves6Part0768 moves6Part0771)
/-- Generated certificate helper. -/
noncomputable def moves6Part0773 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0775 : MoveTable := (.node moves6Part0773 moves6Part0774)
/-- Generated certificate helper. -/
noncomputable def moves6Part0776 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0777 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0778 : MoveTable := (.node moves6Part0776 moves6Part0777)
/-- Generated certificate helper. -/
noncomputable def moves6Part0779 : MoveTable := (.node moves6Part0775 moves6Part0778)
/-- Generated certificate helper. -/
noncomputable def moves6Part0780 : MoveTable := (.node moves6Part0772 moves6Part0779)
/-- Generated certificate helper. -/
noncomputable def moves6Part0781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0783 : MoveTable := (.node moves6Part0781 moves6Part0782)
/-- Generated certificate helper. -/
noncomputable def moves6Part0784 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0785 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0786 : MoveTable := (.node moves6Part0784 moves6Part0785)
/-- Generated certificate helper. -/
noncomputable def moves6Part0787 : MoveTable := (.node moves6Part0783 moves6Part0786)
/-- Generated certificate helper. -/
noncomputable def moves6Part0788 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0790 : MoveTable := (.node moves6Part0788 moves6Part0789)
/-- Generated certificate helper. -/
noncomputable def moves6Part0791 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0792 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0793 : MoveTable := (.node moves6Part0791 moves6Part0792)
/-- Generated certificate helper. -/
noncomputable def moves6Part0794 : MoveTable := (.node moves6Part0790 moves6Part0793)
/-- Generated certificate helper. -/
noncomputable def moves6Part0795 : MoveTable := (.node moves6Part0787 moves6Part0794)
/-- Generated certificate helper. -/
noncomputable def moves6Part0796 : MoveTable := (.node moves6Part0780 moves6Part0795)
/-- Generated certificate helper. -/
noncomputable def moves6Part0797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0798 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0799 : MoveTable := (.node moves6Part0797 moves6Part0798)
/-- Generated certificate helper. -/
noncomputable def moves6Part0800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0801 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0802 : MoveTable := (.node moves6Part0800 moves6Part0801)
/-- Generated certificate helper. -/
noncomputable def moves6Part0803 : MoveTable := (.node moves6Part0799 moves6Part0802)
/-- Generated certificate helper. -/
noncomputable def moves6Part0804 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0806 : MoveTable := (.node moves6Part0804 moves6Part0805)
/-- Generated certificate helper. -/
noncomputable def moves6Part0807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0809 : MoveTable := (.node moves6Part0807 moves6Part0808)
/-- Generated certificate helper. -/
noncomputable def moves6Part0810 : MoveTable := (.node moves6Part0806 moves6Part0809)
/-- Generated certificate helper. -/
noncomputable def moves6Part0811 : MoveTable := (.node moves6Part0803 moves6Part0810)
/-- Generated certificate helper. -/
noncomputable def moves6Part0812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0814 : MoveTable := (.node moves6Part0812 moves6Part0813)
/-- Generated certificate helper. -/
noncomputable def moves6Part0815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0816 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0817 : MoveTable := (.node moves6Part0815 moves6Part0816)
/-- Generated certificate helper. -/
noncomputable def moves6Part0818 : MoveTable := (.node moves6Part0814 moves6Part0817)
/-- Generated certificate helper. -/
noncomputable def moves6Part0819 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0821 : MoveTable := (.node moves6Part0819 moves6Part0820)
/-- Generated certificate helper. -/
noncomputable def moves6Part0822 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0824 : MoveTable := (.node moves6Part0822 moves6Part0823)
/-- Generated certificate helper. -/
noncomputable def moves6Part0825 : MoveTable := (.node moves6Part0821 moves6Part0824)
/-- Generated certificate helper. -/
noncomputable def moves6Part0826 : MoveTable := (.node moves6Part0818 moves6Part0825)
/-- Generated certificate helper. -/
noncomputable def moves6Part0827 : MoveTable := (.node moves6Part0811 moves6Part0826)
/-- Generated certificate helper. -/
noncomputable def moves6Part0828 : MoveTable := (.node moves6Part0796 moves6Part0827)
/-- Generated certificate helper. -/
noncomputable def moves6Part0829 : MoveTable := (.leaf (⟨1, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0830 : MoveTable := (.leaf (⟨10, 2, (3, 0, 0), ((-3, 0, -4), (0, 5,
    0), (4, 0, -3)), 0x39, 0, 0x191012a847901a64cdd08b16f,
    0x106ba714b6b277118090e0a6979bed66b78831⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0831 : MoveTable := (.node moves6Part0829 moves6Part0830)
/-- Generated certificate helper. -/
noncomputable def moves6Part0832 : MoveTable := (.leaf (⟨9, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0x128e0199612b0936a5d093e28,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0833 : MoveTable := (.leaf (⟨3, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0834 : MoveTable := (.node moves6Part0832 moves6Part0833)
/-- Generated certificate helper. -/
noncomputable def moves6Part0835 : MoveTable := (.node moves6Part0831 moves6Part0834)
/-- Generated certificate helper. -/
noncomputable def moves6Part0836 : MoveTable := (.leaf (⟨2, 5, (0, 2, 0), ((5, 0, 0), (0, 3, 4),
    (0, -4, 3)), 0x72, 0,
    0x104c55a92894271690ef6006e, 0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0837 : MoveTable := (.leaf (⟨3, 5, (0, 3,
    0), ((5, 0, 0), (0, -3, 4), (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4,
    0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0838 : MoveTable := (.node moves6Part0836 moves6Part0837)
/-- Generated certificate helper. -/
noncomputable def moves6Part0839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0841 : MoveTable := (.node moves6Part0839 moves6Part0840)
/-- Generated certificate helper. -/
noncomputable def moves6Part0842 : MoveTable := (.node moves6Part0838 moves6Part0841)
/-- Generated certificate helper. -/
noncomputable def moves6Part0843 : MoveTable := (.node moves6Part0835 moves6Part0842)
/-- Generated certificate helper. -/
noncomputable def moves6Part0844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0846 : MoveTable := (.node moves6Part0844 moves6Part0845)
/-- Generated certificate helper. -/
noncomputable def moves6Part0847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0849 : MoveTable := (.node moves6Part0847 moves6Part0848)
/-- Generated certificate helper. -/
noncomputable def moves6Part0850 : MoveTable := (.node moves6Part0846 moves6Part0849)
/-- Generated certificate helper. -/
noncomputable def moves6Part0851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0853 : MoveTable := (.node moves6Part0851 moves6Part0852)
/-- Generated certificate helper. -/
noncomputable def moves6Part0854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0856 : MoveTable := (.node moves6Part0854 moves6Part0855)
/-- Generated certificate helper. -/
noncomputable def moves6Part0857 : MoveTable := (.node moves6Part0853 moves6Part0856)
/-- Generated certificate helper. -/
noncomputable def moves6Part0858 : MoveTable := (.node moves6Part0850 moves6Part0857)
/-- Generated certificate helper. -/
noncomputable def moves6Part0859 : MoveTable := (.node moves6Part0843 moves6Part0858)
/-- Generated certificate helper. -/
noncomputable def moves6Part0860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0862 : MoveTable := (.node moves6Part0860 moves6Part0861)
/-- Generated certificate helper. -/
noncomputable def moves6Part0863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0864 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0865 : MoveTable := (.node moves6Part0863 moves6Part0864)
/-- Generated certificate helper. -/
noncomputable def moves6Part0866 : MoveTable := (.node moves6Part0862 moves6Part0865)
/-- Generated certificate helper. -/
noncomputable def moves6Part0867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0868 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0869 : MoveTable := (.node moves6Part0867 moves6Part0868)
/-- Generated certificate helper. -/
noncomputable def moves6Part0870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0871 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0872 : MoveTable := (.node moves6Part0870 moves6Part0871)
/-- Generated certificate helper. -/
noncomputable def moves6Part0873 : MoveTable := (.node moves6Part0869 moves6Part0872)
/-- Generated certificate helper. -/
noncomputable def moves6Part0874 : MoveTable := (.node moves6Part0866 moves6Part0873)
/-- Generated certificate helper. -/
noncomputable def moves6Part0875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0876 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0877 : MoveTable := (.node moves6Part0875 moves6Part0876)
/-- Generated certificate helper. -/
noncomputable def moves6Part0878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0879 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0880 : MoveTable := (.node moves6Part0878 moves6Part0879)
/-- Generated certificate helper. -/
noncomputable def moves6Part0881 : MoveTable := (.node moves6Part0877 moves6Part0880)
/-- Generated certificate helper. -/
noncomputable def moves6Part0882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0883 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0884 : MoveTable := (.node moves6Part0882 moves6Part0883)
/-- Generated certificate helper. -/
noncomputable def moves6Part0885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0887 : MoveTable := (.node moves6Part0885 moves6Part0886)
/-- Generated certificate helper. -/
noncomputable def moves6Part0888 : MoveTable := (.node moves6Part0884 moves6Part0887)
/-- Generated certificate helper. -/
noncomputable def moves6Part0889 : MoveTable := (.node moves6Part0881 moves6Part0888)
/-- Generated certificate helper. -/
noncomputable def moves6Part0890 : MoveTable := (.node moves6Part0874 moves6Part0889)
/-- Generated certificate helper. -/
noncomputable def moves6Part0891 : MoveTable := (.node moves6Part0859 moves6Part0890)
/-- Generated certificate helper. -/
noncomputable def moves6Part0892 : MoveTable := (.node moves6Part0828 moves6Part0891)
/-- Generated certificate helper. -/
noncomputable def moves6Part0893 : MoveTable := (.leaf (⟨10, 5, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (18, -1, 6)), 0x8d, 0x21a13, 0,
    0x1c4a0ec969c26e2e2aabe6cc83b21437aba305⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0894 : MoveTable := (.leaf (⟨0, 7, (18, 0, 0), ((-1, 18, -6), (-18, 1,
    6), (-6, -6, -17)), 0x1b, 0x58ca, 0, 0xcc15974540804f4f3961d10edfc68ef9d54a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0895 : MoveTable := (.node moves6Part0893 moves6Part0894)
/-- Generated certificate helper. -/
noncomputable def moves6Part0896 : MoveTable := (.leaf (⟨5, 1, (1, 0, 0), ((1, -6, -18), (-18, -6,
    1), (6, -17, 6)), 0xd8, 0x1c350, 0,
    0x112d3b03128a46db8f3c12ce82b70e6335d0db⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0897 : MoveTable := (.leaf (⟨4, 5, (18, 0, 0), ((-1, 6, -18), (-6, 17,
    6), (-18, -6, -1)), 0xe4, 0x210ea, 0, 0x1c46d83430ce9ac67c62dea17779d0212416f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0898 : MoveTable := (.node moves6Part0896 moves6Part0897)
/-- Generated certificate helper. -/
noncomputable def moves6Part0899 : MoveTable := (.node moves6Part0895 moves6Part0898)
/-- Generated certificate helper. -/
noncomputable def moves6Part0900 : MoveTable := (.leaf (⟨11, 6, (1, 0, 0), ((1, 6, -18), (18, -6,
    -1), (-6, -17, -6)), 0x72, 0x2074a,
    0, 0x1a752c25b82b134d0fe425973056d63a3a6d24⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0901 : MoveTable := (.leaf (⟨3, 5, (1, 0, 0), ((1, 6, 18), (6, 17,
    -6), (18, -6, 1)), 0x4e, 0xc4e8, 0, 0x8e3a4c30d1b67a98b9f2b184b40de45dc16e8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0902 : MoveTable := (.node moves6Part0900 moves6Part0901)
/-- Generated certificate helper. -/
noncomputable def moves6Part0903 : MoveTable := (.leaf (⟨6, 0, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (-6, 6, 17)), 0x1b, 0x1d284, 0,
    0x1331ade5d9321746ed623a6b6012e42823ab55⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0904 : MoveTable := (.leaf (⟨5, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (18, 1, -6)), 0x8d, 0x2205d, 0, 0x22b489123641b9b21a2b89cad1e16f47655cf8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0905 : MoveTable := (.node moves6Part0903 moves6Part0904)
/-- Generated certificate helper. -/
noncomputable def moves6Part0906 : MoveTable := (.node moves6Part0902 moves6Part0905)
/-- Generated certificate helper. -/
noncomputable def moves6Part0907 : MoveTable := (.node moves6Part0899 moves6Part0906)
/-- Generated certificate helper. -/
noncomputable def moves6Part0908 : MoveTable := (.leaf (⟨3, 8, (10, 0, 0), ((-17, 6, 6), (6, 18,
    -1), (6, -1, 18)), 0x27,
    0x1ab01, 0, 0x271230c071c2ae8f8515d1a5d12db661b93eb8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0909 : MoveTable := (.leaf (⟨11, 10, (9, 0, 0), ((17, -6,
    6), (6, 18, 1), (-6, 1, 18)), 0x27, 0x108e9, 0, 0x1ed928684c0810717dc8a86d1667be2ae66e36⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0910 : MoveTable := (.node moves6Part0908 moves6Part0909)
/-- Generated certificate helper. -/
noncomputable def moves6Part0911 : MoveTable := (.leaf (⟨4, 9, (9, 0, 0), ((17, 6, -6), (-6, -1,
    -18), (6, -18, -1)), 0xe4, 0x19115, 0,
    0x250019ab288ef2587be27a1662ba54517a4f2e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0912 : MoveTable := (.leaf (⟨7, 8, (10, 0, 0), ((-17, -6, -6), (6, 1,
    -18), (6, -18, 1)), 0xe4, 0x1306c, 0, 0x2333814c091c6b97434745ccb77482ec9ae24f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0913 : MoveTable := (.node moves6Part0911 moves6Part0912)
/-- Generated certificate helper. -/
noncomputable def moves6Part0914 : MoveTable := (.node moves6Part0910 moves6Part0913)
/-- Generated certificate helper. -/
noncomputable def moves6Part0915 : MoveTable := (.leaf (⟨10, 14, (5, 0, 0), ((-15, -10, -6), (6,
    -15, 10), (-10, 6, 15)), 0xd2,
    0x11ac4, 0, 0x6bb4514d82f316558498a43b1dc836557eba1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0916 : MoveTable := (.leaf (⟨7, 17, (5, 0, 0), ((-15, -6,
    10), (-6, -10, -15), (-10, 15, -6)), 0x93, 0x11163, 0,
    0x5a9b386bc7a3916255d1674189dca7da063c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0917 : MoveTable := (.node moves6Part0915 moves6Part0916)
/-- Generated certificate helper. -/
noncomputable def moves6Part0918 : MoveTable := (.leaf (⟨9, 14, (14, 0, 0), ((15, -6, 10),
    (-6, 10, 15), (10, 15, -6)), 0x6c, 0x11163, 0, 0x6ba0233b5d1bc1b2411549e35953c9d0ebc3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0919 : MoveTable := (.leaf (⟨10, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6, 15, -10)), 0xe1, 0x3855, 0,
    0x477d037c2dba41945da6a0b45d3e4a041f72c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0920 : MoveTable := (.node moves6Part0918 moves6Part0919)
/-- Generated certificate helper. -/
noncomputable def moves6Part0921 : MoveTable := (.node moves6Part0917 moves6Part0920)
/-- Generated certificate helper. -/
noncomputable def moves6Part0922 : MoveTable := (.node moves6Part0914 moves6Part0921)
/-- Generated certificate helper. -/
noncomputable def moves6Part0923 : MoveTable := (.node moves6Part0907 moves6Part0922)
/-- Generated certificate helper. -/
noncomputable def moves6Part0924 : MoveTable := (.leaf (⟨3, 16,
    (14, 0, 0), ((15, -10, 6), (-10, -6, 15), (6, 15, 10)), 0xe1, 0x18a54, 0,
    0xc1abac25676c3a48b4681485e4f9f4b11e38d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0925 : MoveTable := (.leaf (⟨8, 15, (5, 0, 0), ((-15, -6, -10), (10,
    -15, -6), (6, 10, -15)), 0x63, 0x18561, 0, 0xe25df546bf0149406aa36a94c9185b8ecb07d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0926 : MoveTable := (.node moves6Part0924 moves6Part0925)
/-- Generated certificate helper. -/
noncomputable def moves6Part0927 : MoveTable := (.leaf (⟨11, 13, (14, 0, 0), ((15, -6, -10), (6,
    -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0,
    0x801ed8ec66874dd76504c5973536a1f1e8a15⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0928 : MoveTable := (.leaf (⟨0, 19, (5, 0, 0), ((-15, -10, 6), (-10,
    6,
    -15), (6, -15, -10)), 0xb4, 0x3855, 0, 0x1229d2c50e63ad8ea722cc872bac8370f972e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0929 : MoveTable := (.node moves6Part0927 moves6Part0928)
/-- Generated certificate helper. -/
noncomputable def moves6Part0930 : MoveTable := (.node moves6Part0926 moves6Part0929)
/-- Generated certificate helper. -/
noncomputable def moves6Part0931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0932 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0933 : MoveTable := (.node moves6Part0931 moves6Part0932)
/-- Generated certificate helper. -/
noncomputable def moves6Part0934 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0935 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0936 : MoveTable := (.node moves6Part0934 moves6Part0935)
/-- Generated certificate helper. -/
noncomputable def moves6Part0937 : MoveTable := (.node moves6Part0933 moves6Part0936)
/-- Generated certificate helper. -/
noncomputable def moves6Part0938 : MoveTable := (.node moves6Part0930 moves6Part0937)
/-- Generated certificate helper. -/
noncomputable def moves6Part0939 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0941 : MoveTable := (.node moves6Part0939 moves6Part0940)
/-- Generated certificate helper. -/
noncomputable def moves6Part0942 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0943 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0944 : MoveTable := (.node moves6Part0942 moves6Part0943)
/-- Generated certificate helper. -/
noncomputable def moves6Part0945 : MoveTable := (.node moves6Part0941 moves6Part0944)
/-- Generated certificate helper. -/
noncomputable def moves6Part0946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0947 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0948 : MoveTable := (.node moves6Part0946 moves6Part0947)
/-- Generated certificate helper. -/
noncomputable def moves6Part0949 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0950 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0951 : MoveTable := (.node moves6Part0949 moves6Part0950)
/-- Generated certificate helper. -/
noncomputable def moves6Part0952 : MoveTable := (.node moves6Part0948 moves6Part0951)
/-- Generated certificate helper. -/
noncomputable def moves6Part0953 : MoveTable := (.node moves6Part0945 moves6Part0952)
/-- Generated certificate helper. -/
noncomputable def moves6Part0954 : MoveTable := (.node moves6Part0938 moves6Part0953)
/-- Generated certificate helper. -/
noncomputable def moves6Part0955 : MoveTable := (.node moves6Part0923 moves6Part0954)
/-- Generated certificate helper. -/
noncomputable def moves6Part0956 : MoveTable := (.leaf (⟨8, 0, (18,
    0, 0), ((21, 20, 0), (20, -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x60e2a589b37c0c74240193885,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0957 : MoveTable := (.leaf (⟨10, 1, (18, 0, 0), ((21, 0, 20), (0, 29,
    0), (20, 0, -21)), 0x6c, 0x2c053,
    0x2dd03452c90da513d0151c93, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0958 : MoveTable := (.node moves6Part0956 moves6Part0957)
/-- Generated certificate helper. -/
noncomputable def moves6Part0959 : MoveTable := (.leaf (⟨3, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0),
    (-20, 0, -21)), 0xc6, 0x2c053, 0x9b5077aa411389180c0932d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0960 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0),
    ((21, -20, 0), (20, 21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x5b4536446a31df02164e00509, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0961 : MoveTable := (.node moves6Part0959 moves6Part0960)
/-- Generated certificate helper. -/
noncomputable def moves6Part0962 : MoveTable := (.node moves6Part0958 moves6Part0961)
/-- Generated certificate helper. -/
noncomputable def moves6Part0963 : MoveTable := (.leaf (⟨8, 9, (19, 0, 0), ((-3, -24, -16), (16,
    12, -21), (24, -11, 12)), 0x63,
    0x1035c, 0x724ed404028958b91a6483c6a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0964 : MoveTable := (.leaf (⟨10, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12, 21), (-24, 11, 12)), 0xc9, 0x14e5, 0x180298a0d2235533b8ac83d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0965 : MoveTable := (.node moves6Part0963 moves6Part0964)
/-- Generated certificate helper. -/
noncomputable def moves6Part0966 : MoveTable := (.leaf (⟨6,
    7, (10, 0, 0), ((3, 16, 24), (16, -21, 12), (-24, -12, 11)), 0xe1, 0x1a868,
    0x3a8865c641740697b1a502053, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0967 : MoveTable := (.leaf (⟨9, 5, (19, 0, 0), ((-3, -16, 24), (-24,
    -12, -11),
    (16, -21, -12)), 0x87, 0x1b1a, 0x1bd88228c27412194413595a7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0968 : MoveTable := (.node moves6Part0966 moves6Part0967)
/-- Generated certificate helper. -/
noncomputable def moves6Part0969 : MoveTable := (.node moves6Part0965 moves6Part0968)
/-- Generated certificate helper. -/
noncomputable def moves6Part0970 : MoveTable := (.node moves6Part0962 moves6Part0969)
/-- Generated certificate helper. -/
noncomputable def moves6Part0971 : MoveTable := (.leaf (⟨6, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78, 0x1942c,
    0x54265201023ad910c869799cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0972 : MoveTable := (.leaf (⟨2, 10, (10, 0, 0), ((3, -16, -24), (-24,
    12, -11),
    (16, 21, -12)), 0x87, 0x13305, 0x1852523d8b519b3701023c232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0973 : MoveTable := (.node moves6Part0971 moves6Part0972)
/-- Generated certificate helper. -/
noncomputable def moves6Part0974 : MoveTable := (.leaf (⟨4, 9, (19,
    0, 0), ((-3, 24, -16), (16, -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x4002271d2d62e251aa0f99246, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0975 : MoveTable := (.leaf (⟨7, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21),
    (-24, -11, 12)), 0x9c, 0x8ae2, 0x899121840954c8d58a0f2b0ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0976 : MoveTable := (.node moves6Part0974 moves6Part0975)
/-- Generated certificate helper. -/
noncomputable def moves6Part0977 : MoveTable := (.node moves6Part0973 moves6Part0976)
/-- Generated certificate helper. -/
noncomputable def moves6Part0978 : MoveTable := (.leaf (⟨4,
    15, (8, 0, 0), ((11, -24, -12), (-12, -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x5898944c0723a515406f684a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0979 : MoveTable := (.leaf (⟨0, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21),
    (24, 3, -16)), 0xb1, 0x28711, 0x3302940e6a915ae7ae02044e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0980 : MoveTable := (.node moves6Part0978 moves6Part0979)
/-- Generated certificate helper. -/
noncomputable def moves6Part0981 : MoveTable := (.leaf (⟨7, 16, (21,
    0, 0), ((-11, 12, 24), (-12, 21, -16), (24, 16, 3)), 0x72, 0x2340d,
    0x82c072a14f1c5b22392298586, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0982 : MoveTable := (.leaf (⟨8, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16, 3),
    (-12, 21, 16)), 0xb1, 0xc615, 0x725062287199e0f6002b2c84d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0983 : MoveTable := (.node moves6Part0981 moves6Part0982)
/-- Generated certificate helper. -/
noncomputable def moves6Part0984 : MoveTable := (.node moves6Part0980 moves6Part0983)
/-- Generated certificate helper. -/
noncomputable def moves6Part0985 : MoveTable := (.node moves6Part0977 moves6Part0984)
/-- Generated certificate helper. -/
noncomputable def moves6Part0986 : MoveTable := (.node moves6Part0970 moves6Part0985)
/-- Generated certificate helper. -/
noncomputable def moves6Part0987 : MoveTable := (.leaf (⟨9, 19, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (-12, -21, -16)), 0xb1,
    0x14a58, 0xad4d9112364c1071622418ef, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0988 : MoveTable := (.leaf (⟨7, 15, (8, 0, 0), ((11, 12, 24), (-12,
    -21,
    16), (24, -16, -3)), 0x72, 0x20a99, 0x1d13625628ba440bcd02a9a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0989 : MoveTable := (.node moves6Part0987 moves6Part0988)
/-- Generated certificate helper. -/
noncomputable def moves6Part0990 : MoveTable := (.leaf (⟨1, 15,
    (21, 0, 0), ((-11, -24, 12), (12, -16, -21), (-24, 3, -16)), 0x1b, 0x2046b,
    0x402675b0499448e299a11bd50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0991 : MoveTable := (.leaf (⟨5, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x5c089099ea7362200cf299588, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0992 : MoveTable := (.node moves6Part0990 moves6Part0991)
/-- Generated certificate helper. -/
noncomputable def moves6Part0993 : MoveTable := (.node moves6Part0989 moves6Part0992)
/-- Generated certificate helper. -/
noncomputable def moves6Part0994 : MoveTable := (.leaf (⟨3, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x780ca99ca45c023745ac40932, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0995 : MoveTable := (.leaf (⟨3, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3, -24),
    (-12, -24, -11)), 0xb4, 0x14741, 0x2988c584f07a8406ca711a5c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0996 : MoveTable := (.node moves6Part0994 moves6Part0995)
/-- Generated certificate helper. -/
noncomputable def moves6Part0997 : MoveTable := (.leaf (⟨7, 26,
    (18, 0, 0), ((21, -12, -16), (16, 24, 3), (-12, 11, -24)), 0x36, 0xc615,
    0xbc4334d0049d8592a2b73604, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0998 : MoveTable := (.leaf (⟨9, 22, (18, 0, 0), ((21, -12, 16), (-12,
    11, 24),
    (-16, -24, 3)), 0x93, 0x202d5, 0x1c9223b82522ccd441537b011, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part0999 : MoveTable := (.node moves6Part0997 moves6Part0998)
/-- Generated certificate helper. -/
noncomputable def moves6Part1000 : MoveTable := (.node moves6Part0996 moves6Part0999)
/-- Generated certificate helper. -/
noncomputable def moves6Part1001 : MoveTable := (.node moves6Part0993 moves6Part1000)
/-- Generated certificate helper. -/
noncomputable def moves6Part1002 : MoveTable := (.leaf (⟨5, 26, (18, 0, 0), ((21, 12, -16), (16,
    -24, 3), (-12, -11, -24)), 0x63, 0x21a13,
    0x32260089e361527811cd8ae4a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1003 : MoveTable := (.leaf (⟨6, 20, (18, 0, 0), ((21, 12, 16), (-16,
    24, 3),
    (-12, -11, 24)), 0x36, 0xd898, 0x29267329e01c02b132514b90d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1004 : MoveTable := (.node moves6Part1002 moves6Part1003)
/-- Generated certificate helper. -/
noncomputable def moves6Part1005 : MoveTable := (.leaf (⟨9, 21, (11,
    0, 0), ((-21, -16, 12), (16, -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x610c581c2b0094f439238ce4d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1006 : MoveTable := (.leaf (⟨10, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11),
    (16, -3, -24)), 0x78, 0x28711, 0x4086e018923962a82c296be6c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1007 : MoveTable := (.node moves6Part1005 moves6Part1006)
/-- Generated certificate helper. -/
noncomputable def moves6Part1008 : MoveTable := (.node moves6Part1004 moves6Part1007)
/-- Generated certificate helper. -/
noncomputable def moves6Part1009 : MoveTable := (.leaf (⟨2,
    28, (0, 16, 0), ((29, 0, 0), (0, 20, -21), (0, -21, -20)), 0xb1, 0x254c1,
    0x8c27238c80284c27a56d7214c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1010 : MoveTable := (.leaf (⟨3, 29, (0, 16, 0), ((29, 0, 0), (0, 20,
    21), (0,
    21, -20)), 0xb1, 0x2521a, 0x88a673d8d010674422a4ca6b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1011 : MoveTable := (.node moves6Part1009 moves6Part1010)
/-- Generated certificate helper. -/
noncomputable def moves6Part1012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1014 : MoveTable := (.node moves6Part1012 moves6Part1013)
/-- Generated certificate helper. -/
noncomputable def moves6Part1015 : MoveTable := (.node moves6Part1011 moves6Part1014)
/-- Generated certificate helper. -/
noncomputable def moves6Part1016 : MoveTable := (.node moves6Part1008 moves6Part1015)
/-- Generated certificate helper. -/
noncomputable def moves6Part1017 : MoveTable := (.node moves6Part1001 moves6Part1016)
/-- Generated certificate helper. -/
noncomputable def moves6Part1018 : MoveTable := (.node moves6Part0986 moves6Part1017)
/-- Generated certificate helper. -/
noncomputable def moves6Part1019 : MoveTable := (.node moves6Part0955 moves6Part1018)
/-- Generated certificate helper. -/
noncomputable def moves6Part1020 : MoveTable := (.node moves6Part0892 moves6Part1019)
/-- Generated certificate helper. -/
noncomputable def moves6Part1021 : MoveTable := (.node moves6Part0765 moves6Part1020)
/-- Generated certificate helper. -/
noncomputable def moves6Part1022 : MoveTable := (.node moves6Part0510 moves6Part1021)
/-- Generated certificate helper. -/
noncomputable def moves6Part1023 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, -2, -2), (2, -1,
    2), (-2, -2, 1)), 0, 0x1942c,
    0x795030442b53a0994d84688c7, 0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1024 : MoveTable := (.leaf (⟨3, 1, (2, 0,
    0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1025 : MoveTable := (.node moves6Part1023 moves6Part1024)
/-- Generated certificate helper. -/
noncomputable def moves6Part1026 : MoveTable := (.leaf (⟨11, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1118b920e66a93319600885ee,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1027 : MoveTable := (.leaf (⟨9, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959, 0x22c4c41a4754da9004ae1be11,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1028 : MoveTable := (.node moves6Part1026 moves6Part1027)
/-- Generated certificate helper. -/
noncomputable def moves6Part1029 : MoveTable := (.node moves6Part1025 moves6Part1028)
/-- Generated certificate helper. -/
noncomputable def moves6Part1030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1031 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1032 : MoveTable := (.node moves6Part1030 moves6Part1031)
/-- Generated certificate helper. -/
noncomputable def moves6Part1033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1034 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1035 : MoveTable := (.node moves6Part1033 moves6Part1034)
/-- Generated certificate helper. -/
noncomputable def moves6Part1036 : MoveTable := (.node moves6Part1032 moves6Part1035)
/-- Generated certificate helper. -/
noncomputable def moves6Part1037 : MoveTable := (.node moves6Part1029 moves6Part1036)
/-- Generated certificate helper. -/
noncomputable def moves6Part1038 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1039 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1040 : MoveTable := (.node moves6Part1038 moves6Part1039)
/-- Generated certificate helper. -/
noncomputable def moves6Part1041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1043 : MoveTable := (.node moves6Part1041 moves6Part1042)
/-- Generated certificate helper. -/
noncomputable def moves6Part1044 : MoveTable := (.node moves6Part1040 moves6Part1043)
/-- Generated certificate helper. -/
noncomputable def moves6Part1045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1046 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1047 : MoveTable := (.node moves6Part1045 moves6Part1046)
/-- Generated certificate helper. -/
noncomputable def moves6Part1048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1049 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1050 : MoveTable := (.node moves6Part1048 moves6Part1049)
/-- Generated certificate helper. -/
noncomputable def moves6Part1051 : MoveTable := (.node moves6Part1047 moves6Part1050)
/-- Generated certificate helper. -/
noncomputable def moves6Part1052 : MoveTable := (.node moves6Part1044 moves6Part1051)
/-- Generated certificate helper. -/
noncomputable def moves6Part1053 : MoveTable := (.node moves6Part1037 moves6Part1052)
/-- Generated certificate helper. -/
noncomputable def moves6Part1054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1056 : MoveTable := (.node moves6Part1054 moves6Part1055)
/-- Generated certificate helper. -/
noncomputable def moves6Part1057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1058 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1059 : MoveTable := (.node moves6Part1057 moves6Part1058)
/-- Generated certificate helper. -/
noncomputable def moves6Part1060 : MoveTable := (.node moves6Part1056 moves6Part1059)
/-- Generated certificate helper. -/
noncomputable def moves6Part1061 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1063 : MoveTable := (.node moves6Part1061 moves6Part1062)
/-- Generated certificate helper. -/
noncomputable def moves6Part1064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1066 : MoveTable := (.node moves6Part1064 moves6Part1065)
/-- Generated certificate helper. -/
noncomputable def moves6Part1067 : MoveTable := (.node moves6Part1063 moves6Part1066)
/-- Generated certificate helper. -/
noncomputable def moves6Part1068 : MoveTable := (.node moves6Part1060 moves6Part1067)
/-- Generated certificate helper. -/
noncomputable def moves6Part1069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1071 : MoveTable := (.node moves6Part1069 moves6Part1070)
/-- Generated certificate helper. -/
noncomputable def moves6Part1072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1073 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1074 : MoveTable := (.node moves6Part1072 moves6Part1073)
/-- Generated certificate helper. -/
noncomputable def moves6Part1075 : MoveTable := (.node moves6Part1071 moves6Part1074)
/-- Generated certificate helper. -/
noncomputable def moves6Part1076 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1078 : MoveTable := (.node moves6Part1076 moves6Part1077)
/-- Generated certificate helper. -/
noncomputable def moves6Part1079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1081 : MoveTable := (.node moves6Part1079 moves6Part1080)
/-- Generated certificate helper. -/
noncomputable def moves6Part1082 : MoveTable := (.node moves6Part1078 moves6Part1081)
/-- Generated certificate helper. -/
noncomputable def moves6Part1083 : MoveTable := (.node moves6Part1075 moves6Part1082)
/-- Generated certificate helper. -/
noncomputable def moves6Part1084 : MoveTable := (.node moves6Part1068 moves6Part1083)
/-- Generated certificate helper. -/
noncomputable def moves6Part1085 : MoveTable := (.node moves6Part1053 moves6Part1084)
/-- Generated certificate helper. -/
noncomputable def moves6Part1086 : MoveTable := (.leaf (⟨4, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1087 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (-4, 0, 3)), 0x93, 0, 0x289471a08169a405be2c74133, 0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1088 : MoveTable := (.node moves6Part1086 moves6Part1087)
/-- Generated certificate helper. -/
noncomputable def moves6Part1089 : MoveTable := (.leaf (⟨4, 2, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (4, 0, 3)), 0xc6, 0,
    0x3a84509103048cd9a60e645eb, 0xc84de98d58f92380c1c9502b77caf57378451⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1090 : MoveTable := (.leaf (⟨8, 0, (3, 0,
    0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1091 : MoveTable := (.node moves6Part1089 moves6Part1090)
/-- Generated certificate helper. -/
noncomputable def moves6Part1092 : MoveTable := (.node moves6Part1088 moves6Part1091)
/-- Generated certificate helper. -/
noncomputable def moves6Part1093 : MoveTable := (.leaf (⟨5, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1094 : MoveTable := (.leaf (⟨4, 5, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, 3, -4)), 0x4e, 0, 0x52d09088a694e113b1a3239e0,
    0x39d010e1121634c645535c6abe76cb21aa5f1b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1095 : MoveTable := (.node moves6Part1093 moves6Part1094)
/-- Generated certificate helper. -/
noncomputable def moves6Part1096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1097 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1098 : MoveTable := (.node moves6Part1096 moves6Part1097)
/-- Generated certificate helper. -/
noncomputable def moves6Part1099 : MoveTable := (.node moves6Part1095 moves6Part1098)
/-- Generated certificate helper. -/
noncomputable def moves6Part1100 : MoveTable := (.node moves6Part1092 moves6Part1099)
/-- Generated certificate helper. -/
noncomputable def moves6Part1101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1103 : MoveTable := (.node moves6Part1101 moves6Part1102)
/-- Generated certificate helper. -/
noncomputable def moves6Part1104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1105 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1106 : MoveTable := (.node moves6Part1104 moves6Part1105)
/-- Generated certificate helper. -/
noncomputable def moves6Part1107 : MoveTable := (.node moves6Part1103 moves6Part1106)
/-- Generated certificate helper. -/
noncomputable def moves6Part1108 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1110 : MoveTable := (.node moves6Part1108 moves6Part1109)
/-- Generated certificate helper. -/
noncomputable def moves6Part1111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1113 : MoveTable := (.node moves6Part1111 moves6Part1112)
/-- Generated certificate helper. -/
noncomputable def moves6Part1114 : MoveTable := (.node moves6Part1110 moves6Part1113)
/-- Generated certificate helper. -/
noncomputable def moves6Part1115 : MoveTable := (.node moves6Part1107 moves6Part1114)
/-- Generated certificate helper. -/
noncomputable def moves6Part1116 : MoveTable := (.node moves6Part1100 moves6Part1115)
/-- Generated certificate helper. -/
noncomputable def moves6Part1117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1118 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1119 : MoveTable := (.node moves6Part1117 moves6Part1118)
/-- Generated certificate helper. -/
noncomputable def moves6Part1120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1122 : MoveTable := (.node moves6Part1120 moves6Part1121)
/-- Generated certificate helper. -/
noncomputable def moves6Part1123 : MoveTable := (.node moves6Part1119 moves6Part1122)
/-- Generated certificate helper. -/
noncomputable def moves6Part1124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1125 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1126 : MoveTable := (.node moves6Part1124 moves6Part1125)
/-- Generated certificate helper. -/
noncomputable def moves6Part1127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1129 : MoveTable := (.node moves6Part1127 moves6Part1128)
/-- Generated certificate helper. -/
noncomputable def moves6Part1130 : MoveTable := (.node moves6Part1126 moves6Part1129)
/-- Generated certificate helper. -/
noncomputable def moves6Part1131 : MoveTable := (.node moves6Part1123 moves6Part1130)
/-- Generated certificate helper. -/
noncomputable def moves6Part1132 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1134 : MoveTable := (.node moves6Part1132 moves6Part1133)
/-- Generated certificate helper. -/
noncomputable def moves6Part1135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1137 : MoveTable := (.node moves6Part1135 moves6Part1136)
/-- Generated certificate helper. -/
noncomputable def moves6Part1138 : MoveTable := (.node moves6Part1134 moves6Part1137)
/-- Generated certificate helper. -/
noncomputable def moves6Part1139 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1140 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1141 : MoveTable := (.node moves6Part1139 moves6Part1140)
/-- Generated certificate helper. -/
noncomputable def moves6Part1142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1144 : MoveTable := (.node moves6Part1142 moves6Part1143)
/-- Generated certificate helper. -/
noncomputable def moves6Part1145 : MoveTable := (.node moves6Part1141 moves6Part1144)
/-- Generated certificate helper. -/
noncomputable def moves6Part1146 : MoveTable := (.node moves6Part1138 moves6Part1145)
/-- Generated certificate helper. -/
noncomputable def moves6Part1147 : MoveTable := (.node moves6Part1131 moves6Part1146)
/-- Generated certificate helper. -/
noncomputable def moves6Part1148 : MoveTable := (.node moves6Part1116 moves6Part1147)
/-- Generated certificate helper. -/
noncomputable def moves6Part1149 : MoveTable := (.node moves6Part1085 moves6Part1148)
/-- Generated certificate helper. -/
noncomputable def moves6Part1150 : MoveTable := (.leaf (⟨10, 3, (18,
    0, 0), ((-1, 18, 6), (6, 6, -17), (-18, 1, -6)), 0x27, 0x298d0, 0,
    0x20ad03079a428e95e4dc5b2b8f8c13ab4c9acb⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1151 : MoveTable := (.leaf (⟨2, 6, (1, 0, 0), ((1, -18, 6), (18, -1,
    -6), (-6, -6, -17)), 0x4e, 0x4ad1, 0, 0xed0dd555c4a0470d29e5f0169dd60ed8dd089⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1152 : MoveTable := (.node moves6Part1150 moves6Part1151)
/-- Generated certificate helper. -/
noncomputable def moves6Part1153 : MoveTable := (.leaf (⟨9, 2, (18, 0, 0), ((-1, 6, 18), (6, -17,
    6), (18, 6, -1)), 0x4e, 0x14741, 0,
    0x171ccb62024c876b8c24cb0e86d41d5af3e157⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1154 : MoveTable := (.leaf (⟨7, 6, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (-6, 17, 6)), 0x8d, 0x2046b, 0, 0x1a78d4172856acca1c7a2661f71ab098e22774⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1155 : MoveTable := (.node moves6Part1153 moves6Part1154)
/-- Generated certificate helper. -/
noncomputable def moves6Part1156 : MoveTable := (.node moves6Part1152 moves6Part1155)
/-- Generated certificate helper. -/
noncomputable def moves6Part1157 : MoveTable := (.leaf (⟨7, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x22b32009d8b322c093e31da6bc75b53a1be147⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1158 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6), (-18, 6, -1)), 0xe4, 0xd423, 0, 0x15049d000ea78892456f76f73283adc5cb2f26⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1159 : MoveTable := (.node moves6Part1157 moves6Part1158)
/-- Generated certificate helper. -/
noncomputable def moves6Part1160 : MoveTable := (.leaf (⟨10, 0, (1, 0, 0), ((1, 18, -6), (-18, -1,
    -6), (-6, 6, 17)), 0x1b, 0x1d284, 0,
    0x1331ade5d9321746ed623a6b6012e42823ab55⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1161 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (18, 1, -6)), 0x8d, 0x2205d, 0, 0x22b489123641b9b21a2b89cad1e16f47655cf8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1162 : MoveTable := (.node moves6Part1160 moves6Part1161)
/-- Generated certificate helper. -/
noncomputable def moves6Part1163 : MoveTable := (.node moves6Part1159 moves6Part1162)
/-- Generated certificate helper. -/
noncomputable def moves6Part1164 : MoveTable := (.node moves6Part1156 moves6Part1163)
/-- Generated certificate helper. -/
noncomputable def moves6Part1165 : MoveTable := (.leaf (⟨10, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4,
    0x8953, 0, 0x1cc4c56299468e07a7055583648fdd256836fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1166 : MoveTable := (.leaf (⟨3, 10, (9, 0, 0), ((17, -6,
    6), (6, -1, -18), (-6, -18, -1)), 0xe4, 0x2a63, 0,
    0x1af8202a24923174dca032bc1dc5aeaf38d99b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1167 : MoveTable := (.node moves6Part1165 moves6Part1166)
/-- Generated certificate helper. -/
noncomputable def moves6Part1168 : MoveTable := (.leaf (⟨4, 10, (9, 0, 0), ((17, 6, -6),
    (6, 1, 18), (-6, 18, 1)), 0x1b, 0x270d, 0, 0x1af1a644505105e414e1ba29df552b8f8db2d1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1169 : MoveTable := (.leaf (⟨7, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (6, 1, -18)), 0x72, 0x22ec, 0,
    0x1af205301a24aa1b225f41cabaf899f45b6e2c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1170 : MoveTable := (.node moves6Part1168 moves6Part1169)
/-- Generated certificate helper. -/
noncomputable def moves6Part1171 : MoveTable := (.node moves6Part1167 moves6Part1170)
/-- Generated certificate helper. -/
noncomputable def moves6Part1172 : MoveTable := (.leaf (⟨7, 12, (5, 0, 0), ((-15,
    -10, -6), (-10, 6, 15), (-6, 15, -10)), 0xb4, 0x18a54, 0,
    0x28ac897c0b701e8d4515275bdbc645d99dba0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1173 : MoveTable := (.leaf (⟨10, 17, (14, 0, 0), ((15, 6, -10), (6,
    10,
    15), (10, -15, 6)), 0x93, 0x11163, 0, 0x5a9b386bc7a3916255d1674189dca7da063c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1174 : MoveTable := (.node moves6Part1172 moves6Part1173)
/-- Generated certificate helper. -/
noncomputable def moves6Part1175 : MoveTable := (.leaf (⟨6, 19, (5, 0, 0), ((-15, 6, -10), (-10,
    -15, 6), (6, -10, -15)), 0x9c, 0x1832a, 0,
    0x49b0671a68b9a93661a0ebec1d853d8de4817⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1176 : MoveTable := (.leaf (⟨11, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x477d037c2dba41945da6a0b45d3e4a041f72c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1177 : MoveTable := (.node moves6Part1175 moves6Part1176)
/-- Generated certificate helper. -/
noncomputable def moves6Part1178 : MoveTable := (.node moves6Part1174 moves6Part1177)
/-- Generated certificate helper. -/
noncomputable def moves6Part1179 : MoveTable := (.node moves6Part1171 moves6Part1178)
/-- Generated certificate helper. -/
noncomputable def moves6Part1180 : MoveTable := (.node moves6Part1164 moves6Part1179)
/-- Generated certificate helper. -/
noncomputable def moves6Part1181 : MoveTable := (.leaf (⟨1, 16, (5, 0, 0), ((-15, 10, -6), (10, 6,
    -15), (-6, -15,
    -10)), 0xe1, 0x18a54, 0, 0xc1abac25676c3a48b4681485e4f9f4b11e38d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1182 : MoveTable := (.leaf (⟨9, 15, (14, 0,
    0), ((15, 6, 10), (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0,
    0xe25df546bf0149406aa36a94c9185b8ecb07d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1183 : MoveTable := (.node moves6Part1181 moves6Part1182)
/-- Generated certificate helper. -/
noncomputable def moves6Part1184 : MoveTable := (.leaf (⟨5, 14, (5, 0, 0), ((-15, 6, 10),
    (6, -10, 15), (-10, -15, -6)), 0x93, 0xa12b, 0, 0x16305271bdb68360992892a6f2ac91e0ee85fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1185 : MoveTable := (.leaf (⟨4, 19, (14, 0, 0), ((15, 10, -6), (10,
    -6, 15), (-6, 15, 10)), 0xb4, 0x3855, 0,
    0x1229d2c50e63ad8ea722cc872bac8370f972e0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1186 : MoveTable := (.node moves6Part1184 moves6Part1185)
/-- Generated certificate helper. -/
noncomputable def moves6Part1187 : MoveTable := (.node moves6Part1183 moves6Part1186)
/-- Generated certificate helper. -/
noncomputable def moves6Part1188 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1189 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1190 : MoveTable := (.node moves6Part1188 moves6Part1189)
/-- Generated certificate helper. -/
noncomputable def moves6Part1191 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1192 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1193 : MoveTable := (.node moves6Part1191 moves6Part1192)
/-- Generated certificate helper. -/
noncomputable def moves6Part1194 : MoveTable := (.node moves6Part1190 moves6Part1193)
/-- Generated certificate helper. -/
noncomputable def moves6Part1195 : MoveTable := (.node moves6Part1187 moves6Part1194)
/-- Generated certificate helper. -/
noncomputable def moves6Part1196 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1197 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1198 : MoveTable := (.node moves6Part1196 moves6Part1197)
/-- Generated certificate helper. -/
noncomputable def moves6Part1199 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1201 : MoveTable := (.node moves6Part1199 moves6Part1200)
/-- Generated certificate helper. -/
noncomputable def moves6Part1202 : MoveTable := (.node moves6Part1198 moves6Part1201)
/-- Generated certificate helper. -/
noncomputable def moves6Part1203 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1205 : MoveTable := (.node moves6Part1203 moves6Part1204)
/-- Generated certificate helper. -/
noncomputable def moves6Part1206 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1208 : MoveTable := (.node moves6Part1206 moves6Part1207)
/-- Generated certificate helper. -/
noncomputable def moves6Part1209 : MoveTable := (.node moves6Part1205 moves6Part1208)
/-- Generated certificate helper. -/
noncomputable def moves6Part1210 : MoveTable := (.node moves6Part1202 moves6Part1209)
/-- Generated certificate helper. -/
noncomputable def moves6Part1211 : MoveTable := (.node moves6Part1195 moves6Part1210)
/-- Generated certificate helper. -/
noncomputable def moves6Part1212 : MoveTable := (.node moves6Part1180 moves6Part1211)
/-- Generated certificate helper. -/
noncomputable def moves6Part1213 : MoveTable := (.leaf (⟨3, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x815c84924f9b00152cc76c443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1214 : MoveTable := (.leaf (⟨6, 3, (11, 0,
    0), ((-21, 0, -20), (20, 0, -21), (0, 29, 0)), 0x63, 0x254c1, 0x2a20e23d32606603c563508cd,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1215 : MoveTable := (.node moves6Part1213 moves6Part1214)
/-- Generated certificate helper. -/
noncomputable def moves6Part1216 : MoveTable := (.leaf (⟨9, 1, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (20, 0, 21)), 0x93,
    0x2508b, 0x6452682dc01c8ad788283aa64, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1217 : MoveTable := (.leaf (⟨1, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (20, 21, 0)), 0x87, 0x2c419, 0x5c00e8b0c91964d09df31110a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1218 : MoveTable := (.node moves6Part1216 moves6Part1217)
/-- Generated certificate helper. -/
noncomputable def moves6Part1219 : MoveTable := (.node moves6Part1215 moves6Part1218)
/-- Generated certificate helper. -/
noncomputable def moves6Part1220 : MoveTable := (.leaf (⟨9, 9, (10, 0, 0), ((3, 24, 16), (-16,
    -12, 21), (-24, 11, -12)), 0x63, 0x1035c,
    0x724ed404028958b91a6483c6a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1221 : MoveTable := (.leaf (⟨6, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11, -12),
    (16, 12, 21)), 0x93, 0x10665, 0x38cab9a45003d12230cd8b941, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1222 : MoveTable := (.node moves6Part1220 moves6Part1221)
/-- Generated certificate helper. -/
noncomputable def moves6Part1223 : MoveTable := (.leaf (⟨4, 6, (19, 0,
    0), ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0,
    0x32ca7535c093c4884e240a46c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1224 : MoveTable := (.leaf (⟨4, 7, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12),
    (-24, -12, -11)), 0xb4, 0x13948, 0xc64b328878392363cad40262, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1225 : MoveTable := (.node moves6Part1223 moves6Part1224)
/-- Generated certificate helper. -/
noncomputable def moves6Part1226 : MoveTable := (.node moves6Part1222 moves6Part1225)
/-- Generated certificate helper. -/
noncomputable def moves6Part1227 : MoveTable := (.node moves6Part1219 moves6Part1226)
/-- Generated certificate helper. -/
noncomputable def moves6Part1228 : MoveTable := (.leaf (⟨10, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78, 0x1942c,
    0x54265201023ad910c869799cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1229 : MoveTable := (.leaf (⟨3, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11),
    (-16, -21, 12)), 0x87, 0x13305, 0x1852523d8b519b3701023c232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1230 : MoveTable := (.node moves6Part1228 moves6Part1229)
/-- Generated certificate helper. -/
noncomputable def moves6Part1231 : MoveTable := (.leaf (⟨10, 10,
    (10, 0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x48ca16116f6aa663a22e90202, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1232 : MoveTable := (.leaf (⟨8, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11, 12),
    (-16, 12, -21)), 0xc6, 0x19aa0, 0x81553008885c4ec49a4d0b86f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1233 : MoveTable := (.node moves6Part1231 moves6Part1232)
/-- Generated certificate helper. -/
noncomputable def moves6Part1234 : MoveTable := (.node moves6Part1230 moves6Part1233)
/-- Generated certificate helper. -/
noncomputable def moves6Part1235 : MoveTable := (.leaf (⟨8,
    15, (21, 0, 0), ((-11, 24, 12), (12, 16, -21), (-24, -3, -16)), 0xb1, 0x466a,
    0x5898944c0723a515406f684a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1236 : MoveTable := (.leaf (⟨10, 16, (8, 0, 0), ((11, -24, 12), (12,
    16, 21),
    (-24, -3, 16)), 0x1b, 0x23151, 0x40eb515e868e519a58433822, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1237 : MoveTable := (.node moves6Part1235 moves6Part1236)
/-- Generated certificate helper. -/
noncomputable def moves6Part1238 : MoveTable := (.leaf (⟨11, 18, (8,
    0, 0), ((11, -12, -24), (24, 16, 3), (-12, 21, -16)), 0x4e, 0x2909c,
    0x720a202d510be6c3412768e44, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1239 : MoveTable := (.leaf (⟨3, 12, (8, 0, 0), ((11, -12, 24), (-24,
    -16, 3),
    (-12, 21, 16)), 0xb1, 0xc615, 0x725062287199e0f6002b2c84d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1240 : MoveTable := (.node moves6Part1238 moves6Part1239)
/-- Generated certificate helper. -/
noncomputable def moves6Part1241 : MoveTable := (.node moves6Part1237 moves6Part1240)
/-- Generated certificate helper. -/
noncomputable def moves6Part1242 : MoveTable := (.node moves6Part1234 moves6Part1241)
/-- Generated certificate helper. -/
noncomputable def moves6Part1243 : MoveTable := (.node moves6Part1227 moves6Part1242)
/-- Generated certificate helper. -/
noncomputable def moves6Part1244 : MoveTable := (.leaf (⟨2, 12, (21, 0, 0), ((-11, -12, 24), (24,
    -16, 3), (12, 21, 16)), 0x4e, 0xca83,
    0x3212e88d447c0f368a455840c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1245 : MoveTable := (.leaf (⟨10, 15, (21, 0, 0), ((-11, -12, -24),
    (12, 21,
    -16), (-24, 16, 3)), 0x72, 0x20a99, 0x1d13625628ba440bcd02a9a3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1246 : MoveTable := (.node moves6Part1244 moves6Part1245)
/-- Generated certificate helper. -/
noncomputable def moves6Part1247 : MoveTable := (.leaf (⟨11, 16,
    (21, 0, 0), ((-11, -24, 12), (-12, 16, 21), (24, -3, 16)), 0xe4, 0x232a8,
    0x59e0043caa8c86d105c623133, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1248 : MoveTable := (.leaf (⟨9, 15, (8, 0, 0), ((11, 24, 12), (-12,
    16, -21),
    (24, -3, -16)), 0x4e, 0x454b, 0x4b04b382688c9c43142d78e0a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1249 : MoveTable := (.node moves6Part1247 moves6Part1248)
/-- Generated certificate helper. -/
noncomputable def moves6Part1250 : MoveTable := (.node moves6Part1246 moves6Part1249)
/-- Generated certificate helper. -/
noncomputable def moves6Part1251 : MoveTable := (.leaf (⟨0,
    24, (11, 0, 0), ((-21, 16, 12), (-12, -24, 11), (16, 3, 24)), 0xd2, 0x2b460,
    0x690ab88c274c8407c18e51913, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1252 : MoveTable := (.leaf (⟨4, 25, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x3080d51491720237c2533ad89, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1253 : MoveTable := (.node moves6Part1251 moves6Part1252)
/-- Generated certificate helper. -/
noncomputable def moves6Part1254 : MoveTable := (.leaf (⟨7, 25,
    (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x134c02c54440dc19ae097b247, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1255 : MoveTable := (.leaf (⟨8, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3),
    (-12, 11, 24)), 0x63, 0x2909c, 0x33d402cc870ac704352e9444c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1256 : MoveTable := (.node moves6Part1254 moves6Part1255)
/-- Generated certificate helper. -/
noncomputable def moves6Part1257 : MoveTable := (.node moves6Part1253 moves6Part1256)
/-- Generated certificate helper. -/
noncomputable def moves6Part1258 : MoveTable := (.node moves6Part1250 moves6Part1257)
/-- Generated certificate helper. -/
noncomputable def moves6Part1259 : MoveTable := (.leaf (⟨7, 23, (11, 0, 0), ((-21, -12, 16), (12,
    11, 24), (-16, 24, -3)), 0x93, 0x2885a,
    0x1a1c22024689d456867062de9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1260 : MoveTable := (.leaf (⟨4, 21, (11, 0, 0), ((-21, -12, -16), (16,
    -24, -3),
    (-12, -11, 24)), 0x63, 0x14a58, 0x215863ae0113c0a1cdcd44931, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1261 : MoveTable := (.node moves6Part1259 moves6Part1260)
/-- Generated certificate helper. -/
noncomputable def moves6Part1262 : MoveTable := (.leaf (⟨6, 24, (18,
    0, 0), ((21, 16, -12), (12, -24, -11), (-16, 3, -24)), 0x2d, 0x1d062,
    0x884676948b1013244d46639f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1263 : MoveTable := (.leaf (⟨2, 23, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11),
    (16, -3, -24)), 0x78, 0x28711, 0x4086e018923962a82c296be6c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1264 : MoveTable := (.node moves6Part1262 moves6Part1263)
/-- Generated certificate helper. -/
noncomputable def moves6Part1265 : MoveTable := (.node moves6Part1261 moves6Part1264)
/-- Generated certificate helper. -/
noncomputable def moves6Part1266 : MoveTable := (.leaf (⟨5,
    29, (0, 16, 0), ((29, 0, 0), (0, 20, -21), (0, 21, 20)), 0xe4, 0x2c2c2,
    0x6bd8e308a1200e38215192573, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1267 : MoveTable := (.leaf (⟨4, 29, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20), (0,
    -20, -21)), 0x27, 0x2508b, 0x284c2639af180e44c6685c24a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1268 : MoveTable := (.node moves6Part1266 moves6Part1267)
/-- Generated certificate helper. -/
noncomputable def moves6Part1269 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1271 : MoveTable := (.node moves6Part1269 moves6Part1270)
/-- Generated certificate helper. -/
noncomputable def moves6Part1272 : MoveTable := (.node moves6Part1268 moves6Part1271)
/-- Generated certificate helper. -/
noncomputable def moves6Part1273 : MoveTable := (.node moves6Part1265 moves6Part1272)
/-- Generated certificate helper. -/
noncomputable def moves6Part1274 : MoveTable := (.node moves6Part1258 moves6Part1273)
/-- Generated certificate helper. -/
noncomputable def moves6Part1275 : MoveTable := (.node moves6Part1243 moves6Part1274)
/-- Generated certificate helper. -/
noncomputable def moves6Part1276 : MoveTable := (.node moves6Part1212 moves6Part1275)
/-- Generated certificate helper. -/
noncomputable def moves6Part1277 : MoveTable := (.node moves6Part1149 moves6Part1276)
/-- Generated certificate helper. -/
noncomputable def moves6Part1278 : MoveTable := (.leaf (⟨11, 3, (1, 0, 0), ((1, -2, -2), (2, 2,
    -1), (2, -1, 2)), 0, 0x1306c,
    0x68540240495be489c5c7618a3, 0x35783dbc927ab0d815a4713508e61e49b730a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1279 : MoveTable := (.leaf (⟨6, 1, (2, 0,
    0), ((-1, 2, -2), (2, -1, -2), (-2, -2, -1)), 0, 0x1035c, 0x448c72096c6a5538446f2b801,
    0x29964f8e2c4fdd0ec16e1fb02544a8ae891a0b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1280 : MoveTable := (.node moves6Part1278 moves6Part1279)
/-- Generated certificate helper. -/
noncomputable def moves6Part1281 : MoveTable := (.leaf (⟨6, 1, (2, 0, 0), ((-1, -2, 2),
    (2, -2, -1), (-2, -1, -2)), 0, 0x2a63, 0x1118b920e66a93319600885ee,
    0x334e15879f5d1b374f1ec38554174a08234970⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1282 : MoveTable := (.leaf (⟨1, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1283 : MoveTable := (.node moves6Part1281 moves6Part1282)
/-- Generated certificate helper. -/
noncomputable def moves6Part1284 : MoveTable := (.node moves6Part1280 moves6Part1283)
/-- Generated certificate helper. -/
noncomputable def moves6Part1285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1287 : MoveTable := (.node moves6Part1285 moves6Part1286)
/-- Generated certificate helper. -/
noncomputable def moves6Part1288 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1289 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1290 : MoveTable := (.node moves6Part1288 moves6Part1289)
/-- Generated certificate helper. -/
noncomputable def moves6Part1291 : MoveTable := (.node moves6Part1287 moves6Part1290)
/-- Generated certificate helper. -/
noncomputable def moves6Part1292 : MoveTable := (.node moves6Part1284 moves6Part1291)
/-- Generated certificate helper. -/
noncomputable def moves6Part1293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1295 : MoveTable := (.node moves6Part1293 moves6Part1294)
/-- Generated certificate helper. -/
noncomputable def moves6Part1296 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1297 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1298 : MoveTable := (.node moves6Part1296 moves6Part1297)
/-- Generated certificate helper. -/
noncomputable def moves6Part1299 : MoveTable := (.node moves6Part1295 moves6Part1298)
/-- Generated certificate helper. -/
noncomputable def moves6Part1300 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1302 : MoveTable := (.node moves6Part1300 moves6Part1301)
/-- Generated certificate helper. -/
noncomputable def moves6Part1303 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1304 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1305 : MoveTable := (.node moves6Part1303 moves6Part1304)
/-- Generated certificate helper. -/
noncomputable def moves6Part1306 : MoveTable := (.node moves6Part1302 moves6Part1305)
/-- Generated certificate helper. -/
noncomputable def moves6Part1307 : MoveTable := (.node moves6Part1299 moves6Part1306)
/-- Generated certificate helper. -/
noncomputable def moves6Part1308 : MoveTable := (.node moves6Part1292 moves6Part1307)
/-- Generated certificate helper. -/
noncomputable def moves6Part1309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1311 : MoveTable := (.node moves6Part1309 moves6Part1310)
/-- Generated certificate helper. -/
noncomputable def moves6Part1312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1313 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1314 : MoveTable := (.node moves6Part1312 moves6Part1313)
/-- Generated certificate helper. -/
noncomputable def moves6Part1315 : MoveTable := (.node moves6Part1311 moves6Part1314)
/-- Generated certificate helper. -/
noncomputable def moves6Part1316 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1318 : MoveTable := (.node moves6Part1316 moves6Part1317)
/-- Generated certificate helper. -/
noncomputable def moves6Part1319 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1321 : MoveTable := (.node moves6Part1319 moves6Part1320)
/-- Generated certificate helper. -/
noncomputable def moves6Part1322 : MoveTable := (.node moves6Part1318 moves6Part1321)
/-- Generated certificate helper. -/
noncomputable def moves6Part1323 : MoveTable := (.node moves6Part1315 moves6Part1322)
/-- Generated certificate helper. -/
noncomputable def moves6Part1324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1326 : MoveTable := (.node moves6Part1324 moves6Part1325)
/-- Generated certificate helper. -/
noncomputable def moves6Part1327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1328 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1329 : MoveTable := (.node moves6Part1327 moves6Part1328)
/-- Generated certificate helper. -/
noncomputable def moves6Part1330 : MoveTable := (.node moves6Part1326 moves6Part1329)
/-- Generated certificate helper. -/
noncomputable def moves6Part1331 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1333 : MoveTable := (.node moves6Part1331 moves6Part1332)
/-- Generated certificate helper. -/
noncomputable def moves6Part1334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1336 : MoveTable := (.node moves6Part1334 moves6Part1335)
/-- Generated certificate helper. -/
noncomputable def moves6Part1337 : MoveTable := (.node moves6Part1333 moves6Part1336)
/-- Generated certificate helper. -/
noncomputable def moves6Part1338 : MoveTable := (.node moves6Part1330 moves6Part1337)
/-- Generated certificate helper. -/
noncomputable def moves6Part1339 : MoveTable := (.node moves6Part1323 moves6Part1338)
/-- Generated certificate helper. -/
noncomputable def moves6Part1340 : MoveTable := (.node moves6Part1308 moves6Part1339)
/-- Generated certificate helper. -/
noncomputable def moves6Part1341 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1342 : MoveTable := (.leaf (⟨7, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1343 : MoveTable := (.node moves6Part1341 moves6Part1342)
/-- Generated certificate helper. -/
noncomputable def moves6Part1344 : MoveTable := (.leaf (⟨10, 0, (3, 0, 0), ((-3, 0, 4), (-4, 0,
    -3), (0, 5, 0)), 0x63, 0,
    0x1acc111d4024cac8a24f741a9, 0x14b2d31bce895448301453333afcb74ef60c0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1345 : MoveTable := (.leaf (⟨10, 0, (3,
    0, 0), ((-3, 4, 0), (-4, -3, 0), (0, 0, 5)), 0x4b, 0, 0x3880a58c262166c93a2d425f0,
    0x16ac64a4a577a0890994e11bd8c773f9d1b1a0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1346 : MoveTable := (.node moves6Part1344 moves6Part1345)
/-- Generated certificate helper. -/
noncomputable def moves6Part1347 : MoveTable := (.node moves6Part1343 moves6Part1346)
/-- Generated certificate helper. -/
noncomputable def moves6Part1348 : MoveTable := (.leaf (⟨4, 4, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, -3, -4)), 0x4e, 0, 0x38c804292b639af9985191430,
    0x39d280464846a8209362cef752f26e371ae6da⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1349 : MoveTable := (.leaf (⟨4, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x5216919c04635cf14a6134225,
    0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1350 : MoveTable := (.node moves6Part1348 moves6Part1349)
/-- Generated certificate helper. -/
noncomputable def moves6Part1351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1352 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1353 : MoveTable := (.node moves6Part1351 moves6Part1352)
/-- Generated certificate helper. -/
noncomputable def moves6Part1354 : MoveTable := (.node moves6Part1350 moves6Part1353)
/-- Generated certificate helper. -/
noncomputable def moves6Part1355 : MoveTable := (.node moves6Part1347 moves6Part1354)
/-- Generated certificate helper. -/
noncomputable def moves6Part1356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1358 : MoveTable := (.node moves6Part1356 moves6Part1357)
/-- Generated certificate helper. -/
noncomputable def moves6Part1359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1360 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1361 : MoveTable := (.node moves6Part1359 moves6Part1360)
/-- Generated certificate helper. -/
noncomputable def moves6Part1362 : MoveTable := (.node moves6Part1358 moves6Part1361)
/-- Generated certificate helper. -/
noncomputable def moves6Part1363 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1365 : MoveTable := (.node moves6Part1363 moves6Part1364)
/-- Generated certificate helper. -/
noncomputable def moves6Part1366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1367 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1368 : MoveTable := (.node moves6Part1366 moves6Part1367)
/-- Generated certificate helper. -/
noncomputable def moves6Part1369 : MoveTable := (.node moves6Part1365 moves6Part1368)
/-- Generated certificate helper. -/
noncomputable def moves6Part1370 : MoveTable := (.node moves6Part1362 moves6Part1369)
/-- Generated certificate helper. -/
noncomputable def moves6Part1371 : MoveTable := (.node moves6Part1355 moves6Part1370)
/-- Generated certificate helper. -/
noncomputable def moves6Part1372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1373 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1374 : MoveTable := (.node moves6Part1372 moves6Part1373)
/-- Generated certificate helper. -/
noncomputable def moves6Part1375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1376 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1377 : MoveTable := (.node moves6Part1375 moves6Part1376)
/-- Generated certificate helper. -/
noncomputable def moves6Part1378 : MoveTable := (.node moves6Part1374 moves6Part1377)
/-- Generated certificate helper. -/
noncomputable def moves6Part1379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1380 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1381 : MoveTable := (.node moves6Part1379 moves6Part1380)
/-- Generated certificate helper. -/
noncomputable def moves6Part1382 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1384 : MoveTable := (.node moves6Part1382 moves6Part1383)
/-- Generated certificate helper. -/
noncomputable def moves6Part1385 : MoveTable := (.node moves6Part1381 moves6Part1384)
/-- Generated certificate helper. -/
noncomputable def moves6Part1386 : MoveTable := (.node moves6Part1378 moves6Part1385)
/-- Generated certificate helper. -/
noncomputable def moves6Part1387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1389 : MoveTable := (.node moves6Part1387 moves6Part1388)
/-- Generated certificate helper. -/
noncomputable def moves6Part1390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1391 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1392 : MoveTable := (.node moves6Part1390 moves6Part1391)
/-- Generated certificate helper. -/
noncomputable def moves6Part1393 : MoveTable := (.node moves6Part1389 moves6Part1392)
/-- Generated certificate helper. -/
noncomputable def moves6Part1394 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1395 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1396 : MoveTable := (.node moves6Part1394 moves6Part1395)
/-- Generated certificate helper. -/
noncomputable def moves6Part1397 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1399 : MoveTable := (.node moves6Part1397 moves6Part1398)
/-- Generated certificate helper. -/
noncomputable def moves6Part1400 : MoveTable := (.node moves6Part1396 moves6Part1399)
/-- Generated certificate helper. -/
noncomputable def moves6Part1401 : MoveTable := (.node moves6Part1393 moves6Part1400)
/-- Generated certificate helper. -/
noncomputable def moves6Part1402 : MoveTable := (.node moves6Part1386 moves6Part1401)
/-- Generated certificate helper. -/
noncomputable def moves6Part1403 : MoveTable := (.node moves6Part1371 moves6Part1402)
/-- Generated certificate helper. -/
noncomputable def moves6Part1404 : MoveTable := (.node moves6Part1340 moves6Part1403)
/-- Generated certificate helper. -/
noncomputable def moves6Part1405 : MoveTable := (.leaf (⟨3, 7, (18,
    0, 0), ((-1, 18, 6), (-18, 1, -6), (-6, -6, 17)), 0x4e, 0x2885a, 0,
    0x186b0a8b82804ea667c4a2ed878f1b737d16a8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1406 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, -18, 6), (-6, -6,
    -17), (-18, 1, 6)), 0xd8, 0x14a58, 0, 0x17106cd944922270ae86a6c1d9bd786b4c5cea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1407 : MoveTable := (.node moves6Part1405 moves6Part1406)
/-- Generated certificate helper. -/
noncomputable def moves6Part1408 : MoveTable := (.leaf (⟨3, 7, (18, 0, 0), ((-1, 6, 18), (-18, -6,
    1), (-6, 17, -6)), 0x72, 0x5313, 0,
    0xcca42c01116a9e3b14b8f2e0f790dded2e915⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1409 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, -6, 18), (18, 6,
    1), (6, -17, -6)), 0xd8, 0x282a3, 0, 0x186850162094bc4e3d726471f33bb85af2a355⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1410 : MoveTable := (.node moves6Part1408 moves6Part1409)
/-- Generated certificate helper. -/
noncomputable def moves6Part1411 : MoveTable := (.node moves6Part1407 moves6Part1410)
/-- Generated certificate helper. -/
noncomputable def moves6Part1412 : MoveTable := (.leaf (⟨3, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x22b32009d8b322c093e31da6bc75b53a1be147⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1413 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -6, -18), (-18,
    6, -1), (-6, -17, 6)), 0x8d, 0x56a1, 0, 0xcc52c8205a1491dc98f7136bee1cec7caa345⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1414 : MoveTable := (.node moves6Part1412 moves6Part1413)
/-- Generated certificate helper. -/
noncomputable def moves6Part1415 : MoveTable := (.leaf (⟨10, 7, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (6, -6, -17)), 0xe4, 0x545c, 0,
    0xcc0120aa2ec28bb1299fa9cdc6de3f61416ba⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1416 : MoveTable := (.leaf (⟨8, 7, (18, 0, 0), ((-1, -18, -6), (-18,
    -1, 6), (-6, 6, -17)), 0xb1, 0x284cc, 0, 0x186201505d056746583cd3dbe5a37f03b454ba⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1417 : MoveTable := (.node moves6Part1415 moves6Part1416)
/-- Generated certificate helper. -/
noncomputable def moves6Part1418 : MoveTable := (.node moves6Part1414 moves6Part1417)
/-- Generated certificate helper. -/
noncomputable def moves6Part1419 : MoveTable := (.node moves6Part1411 moves6Part1418)
/-- Generated certificate helper. -/
noncomputable def moves6Part1420 : MoveTable := (.leaf (⟨11, 8, (9, 0, 0), ((17, -6, -6), (-6,
    -18, 1), (-6, 1, -18)), 0x27,
    0x1ab01, 0, 0x271230c071c2ae8f8515d1a5d12db661b93eb8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1421 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17, 6,
    -6), (6, 18, 1), (6, -1, -18)), 0x8d, 0x13a21, 0, 0x233610063b9411f4bcb8b48a2da9cdb70955f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1422 : MoveTable := (.node moves6Part1420 moves6Part1421)
/-- Generated certificate helper. -/
noncomputable def moves6Part1423 : MoveTable := (.leaf (⟨9, 8, (10, 0, 0), ((-17, -6, 6), (6, 1,
    18), (6, -18, -1)), 0xb1, 0x1a14c, 0,
    0x27101d8a204ce2dc7aea3826e69b5c136acb0f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1424 : MoveTable := (.leaf (⟨5, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (-6, -1, 18)), 0x27, 0x14e5, 0, 0x18e289111a66ba9f015701da3ed991b64bea0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1425 : MoveTable := (.node moves6Part1423 moves6Part1424)
/-- Generated certificate helper. -/
noncomputable def moves6Part1426 : MoveTable := (.node moves6Part1422 moves6Part1425)
/-- Generated certificate helper. -/
noncomputable def moves6Part1427 : MoveTable := (.leaf (⟨0, 15, (14, 0, 0), ((15, 10, 6), (-10, 6,
    15), (-6, 15, -10)), 0x4b, 0x3a8c,
    0, 0x47d3578b868f0553b2a8c82425c9ba36667a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1428 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, 6, -10), (10,
    -15, 6), (6, 10, 15)), 0x63, 0x1832a, 0, 0x28c137584857519233e8b4635cbcbe3cb027d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1429 : MoveTable := (.node moves6Part1427 moves6Part1428)
/-- Generated certificate helper. -/
noncomputable def moves6Part1430 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, 6, -10), (6,
    -10, -15), (10, 15, -6)), 0x39, 0xa12b, 0,
    0x6aa8212bd93ac9f0509168eb1b434df1e385b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1431 : MoveTable := (.leaf (⟨5, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x477d037c2dba41945da6a0b45d3e4a041f72c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1432 : MoveTable := (.node moves6Part1430 moves6Part1431)
/-- Generated certificate helper. -/
noncomputable def moves6Part1433 : MoveTable := (.node moves6Part1429 moves6Part1432)
/-- Generated certificate helper. -/
noncomputable def moves6Part1434 : MoveTable := (.node moves6Part1426 moves6Part1433)
/-- Generated certificate helper. -/
noncomputable def moves6Part1435 : MoveTable := (.node moves6Part1419 moves6Part1434)
/-- Generated certificate helper. -/
noncomputable def moves6Part1436 : MoveTable := (.leaf (⟨9, 12, (14, 0, 0), ((15, -10, 6), (10, 6,
    -15), (6, 15,
    10)), 0x4b, 0x3855, 0, 0x101dc30225eb249d453507a765916f16f05bb3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1437 : MoveTable := (.leaf (⟨0, 12, (5, 0, 0),
    ((-15, -6, -10), (-10, 15, 6), (-6, -10, 15)), 0x9c, 0x3362, 0,
    0x101262bb942e232869d1e856b16e7e791b4c1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1438 : MoveTable := (.node moves6Part1436 moves6Part1437)
/-- Generated certificate helper. -/
noncomputable def moves6Part1439 : MoveTable := (.leaf (⟨5, 18, (14, 0, 0), ((15, -6,
    -10), (-6, 10, -15), (-10, -15, -6)), 0xc6, 0x11163, 0,
    0x14305650b5f493e4b82050b6768d99a2fe09db⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1440 : MoveTable := (.leaf (⟨4, 18, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10), (10, -6, 15)), 0x2d, 0x1181d, 0, 0x14385ea906a56c072b3a0a469baf6469377362⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1441 : MoveTable := (.node moves6Part1439 moves6Part1440)
/-- Generated certificate helper. -/
noncomputable def moves6Part1442 : MoveTable := (.node moves6Part1438 moves6Part1441)
/-- Generated certificate helper. -/
noncomputable def moves6Part1443 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1445 : MoveTable := (.node moves6Part1443 moves6Part1444)
/-- Generated certificate helper. -/
noncomputable def moves6Part1446 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1447 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1448 : MoveTable := (.node moves6Part1446 moves6Part1447)
/-- Generated certificate helper. -/
noncomputable def moves6Part1449 : MoveTable := (.node moves6Part1445 moves6Part1448)
/-- Generated certificate helper. -/
noncomputable def moves6Part1450 : MoveTable := (.node moves6Part1442 moves6Part1449)
/-- Generated certificate helper. -/
noncomputable def moves6Part1451 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1453 : MoveTable := (.node moves6Part1451 moves6Part1452)
/-- Generated certificate helper. -/
noncomputable def moves6Part1454 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1456 : MoveTable := (.node moves6Part1454 moves6Part1455)
/-- Generated certificate helper. -/
noncomputable def moves6Part1457 : MoveTable := (.node moves6Part1453 moves6Part1456)
/-- Generated certificate helper. -/
noncomputable def moves6Part1458 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1460 : MoveTable := (.node moves6Part1458 moves6Part1459)
/-- Generated certificate helper. -/
noncomputable def moves6Part1461 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1462 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1463 : MoveTable := (.node moves6Part1461 moves6Part1462)
/-- Generated certificate helper. -/
noncomputable def moves6Part1464 : MoveTable := (.node moves6Part1460 moves6Part1463)
/-- Generated certificate helper. -/
noncomputable def moves6Part1465 : MoveTable := (.node moves6Part1457 moves6Part1464)
/-- Generated certificate helper. -/
noncomputable def moves6Part1466 : MoveTable := (.node moves6Part1450 moves6Part1465)
/-- Generated certificate helper. -/
noncomputable def moves6Part1467 : MoveTable := (.node moves6Part1435 moves6Part1466)
/-- Generated certificate helper. -/
noncomputable def moves6Part1468 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((21, 20, 0), (-20, 21,
    0), (0, 0, 29)), 0x1e, 0x25650,
    0x815c84924f9b00152cc76c443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1469 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((21, 0, 20), (-20, 0,
    21), (0,
    29, 0)), 0x36, 0x2c2c2, 0x225f22c10e981813354258cf1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1470 : MoveTable := (.node moves6Part1468 moves6Part1469)
/-- Generated certificate helper. -/
noncomputable def moves6Part1471 : MoveTable := (.leaf (⟨5, 3, (11, 0, 0),
    ((-21, 0, 20), (20, 0, 21), (0, 29, 0)), 0x9c, 0x2c419, 0x93d24722050b01389c6b129a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1472 : MoveTable := (.leaf (⟨5, 2, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29), (20, 21, 0)), 0x78, 0x2c2c2,
    0x44ced93c2a20a2e3019028d69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1473 : MoveTable := (.node moves6Part1471 moves6Part1472)
/-- Generated certificate helper. -/
noncomputable def moves6Part1474 : MoveTable := (.node moves6Part1470 moves6Part1473)
/-- Generated certificate helper. -/
noncomputable def moves6Part1475 : MoveTable := (.leaf (⟨5, 6, (19, 0, 0), ((-3, -24, -16),
    (-16, -12, 21), (-24, 11, -12)), 0x9c, 0xb544, 0x6a80e598e5909e8886039b089, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1476 : MoveTable := (.leaf (⟨11,
    6, (10, 0, 0), ((3, 24, -16), (16, 12, 21), (24, -11, -12)), 0x63, 0x1942c,
    0x298eb7280d1490f0c47064d24, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1477 : MoveTable := (.node moves6Part1475 moves6Part1476)
/-- Generated certificate helper. -/
noncomputable def moves6Part1478 : MoveTable := (.leaf (⟨5, 4, (19, 0, 0), ((-3, -16, -24), (-24,
    -12, 11), (-16, 21, -12)), 0x78, 0x108e9, 0x1ace54c2627c8086b981228d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1479 : MoveTable := (.leaf (⟨7, 7,
    (10, 0, 0), ((3, 16, -24), (16, -21, -12), (-24, -12, -11)), 0xb4, 0x13948,
    0xc64b328878392363cad40262, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1480 : MoveTable := (.node moves6Part1478 moves6Part1479)
/-- Generated certificate helper. -/
noncomputable def moves6Part1481 : MoveTable := (.node moves6Part1477 moves6Part1480)
/-- Generated certificate helper. -/
noncomputable def moves6Part1482 : MoveTable := (.node moves6Part1474 moves6Part1481)
/-- Generated certificate helper. -/
noncomputable def moves6Part1483 : MoveTable := (.leaf (⟨11, 4, (10, 0, 0), ((3, -16,
    24), (24, -12, -11), (16, 21, 12)), 0x87, 0x22ec, 0x4ce0219d65021f23448a605ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1484 : MoveTable := (.leaf (⟨2, 7, (19, 0, 0), ((-3, 16, 24), (-16,
    -21, 12), (24, -12, 11)), 0x4b, 0x1a14c,
    0x311470ca2b48e0e989002b58f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1485 : MoveTable := (.node moves6Part1483 moves6Part1484)
/-- Generated certificate helper. -/
noncomputable def moves6Part1486 : MoveTable := (.leaf (⟨7, 7, (10, 0, 0), ((3, -24, 16), (16,
    -12,
    -21), (-24, -11, -12)), 0x9c, 0x1ab01, 0x518e488572825c32a193789a0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1487 : MoveTable := (.leaf (⟨2, 7, (19,
    0, 0), ((-3, 24, 16), (-16, 12, -21), (24, 11, -12)), 0x63, 0x13a21,
    0x90571218ea4c06e4166c13c0d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1488 : MoveTable := (.node moves6Part1486 moves6Part1487)
/-- Generated certificate helper. -/
noncomputable def moves6Part1489 : MoveTable := (.node moves6Part1485 moves6Part1488)
/-- Generated certificate helper. -/
noncomputable def moves6Part1490 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -24, -12),
    (24, 3, 16), (12, 16, -21)), 0x27, 0x1422b, 0x505ab4c86403213444ee794c2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1491 : MoveTable := (.leaf (⟨8, 14,
    (8, 0, 0), ((11, -24, 12), (-12, -16, -21), (-24, -3, 16)), 0xb1, 0x28711,
    0x3302940e6a915ae7ae02044e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1492 : MoveTable := (.node moves6Part1490 moves6Part1491)
/-- Generated certificate helper. -/
noncomputable def moves6Part1493 : MoveTable := (.leaf (⟨2, 19, (8, 0, 0), ((11, -12, -24), (24,
    16,
    3), (12, -21, 16)), 0x1b, 0x2205d, 0x924830a96d041933bd06889c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1494 : MoveTable := (.leaf (⟨9, 16, (21, 0,
    0), ((-11, 12, -24), (-12, 21, 16), (24, 16, -3)), 0xd8, 0x1c445, 0x7a1453ac1088e4d710490cccc,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1495 : MoveTable := (.node moves6Part1493 moves6Part1494)
/-- Generated certificate helper. -/
noncomputable def moves6Part1496 : MoveTable := (.node moves6Part1492 moves6Part1495)
/-- Generated certificate helper. -/
noncomputable def moves6Part1497 : MoveTable := (.node moves6Part1489 moves6Part1496)
/-- Generated certificate helper. -/
noncomputable def moves6Part1498 : MoveTable := (.node moves6Part1482 moves6Part1497)
/-- Generated certificate helper. -/
noncomputable def moves6Part1499 : MoveTable := (.leaf (⟨8, 14, (8, 0, 0), ((11, 12, -24), (-12,
    -21,
    -16), (-24, 16, -3)), 0x8d, 0x58ca, 0x1a15361921934ae801e759051, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1500 : MoveTable := (.leaf (⟨3, 19, (21, 0,
    0), ((-11, -12, -24), (-24, 16, 3), (-12, -21, 16)), 0xe4, 0x22ac8,
    0x191326ad419b2002b851321e7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1501 : MoveTable := (.node moves6Part1499 moves6Part1500)
/-- Generated certificate helper. -/
noncomputable def moves6Part1502 : MoveTable := (.leaf (⟨9, 16, (21, 0, 0), ((-11, -24, 12), (-12,
    16, 21), (24, -3, 16)), 0xe4, 0x232a8, 0x59e0043caa8c86d105c623133, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1503 : MoveTable := (.leaf (⟨3, 19, (21,
    0, 0), ((-11, -24, -12), (-24, 3, 16), (-12, 16, -21)), 0xd8, 0x14741,
    0x5b42a20e499c180118af71e28, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1504 : MoveTable := (.node moves6Part1502 moves6Part1503)
/-- Generated certificate helper. -/
noncomputable def moves6Part1505 : MoveTable := (.node moves6Part1501 moves6Part1504)
/-- Generated certificate helper. -/
noncomputable def moves6Part1506 : MoveTable := (.leaf (⟨7, 24, (11, 0, 0), ((-21, 16, 12),
    (-12, -24, 11), (16, 3, 24)), 0xd2, 0x2b460, 0x690ab88c274c8407c18e51913, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1507 : MoveTable := (.leaf (⟨0, 27,
    (11, 0, 0), ((-21, 16, -12), (-16, -3, 24), (-12, -24, -11)), 0x1e, 0x15119,
    0x1805049c2c9a086935ee2ae2a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1508 : MoveTable := (.node moves6Part1506 moves6Part1507)
/-- Generated certificate helper. -/
noncomputable def moves6Part1509 : MoveTable := (.leaf (⟨7, 24, (11, 0, 0), ((-21, 12, 16), (-12,
    11, -24), (16, 24, 3)), 0xc6, 0x1d284, 0x1c4e12356548a40629e884dc6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1510 : MoveTable := (.leaf (⟨3, 24, (18,
    0, 0), ((21, -12, 16), (12, -11, -24), (-16, -24, 3)), 0x39, 0x2b214,
    0x2b5640c4e3124125310f9c0ce, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1511 : MoveTable := (.node moves6Part1509 moves6Part1510)
/-- Generated certificate helper. -/
noncomputable def moves6Part1512 : MoveTable := (.node moves6Part1508 moves6Part1511)
/-- Generated certificate helper. -/
noncomputable def moves6Part1513 : MoveTable := (.node moves6Part1505 moves6Part1512)
/-- Generated certificate helper. -/
noncomputable def moves6Part1514 : MoveTable := (.leaf (⟨0, 27, (11, 0, 0), ((-21,
    -12, 16), (-16, 24, -3), (-12, -11, -24)), 0x36, 0x2a80b, 0x3a58100e0299106796516a9cb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1515 : MoveTable := (.leaf (⟨9, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3), (12, 11, -24)), 0xc9, 0x15843,
    0x10e000a58724cc82be325356e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1516 : MoveTable := (.node moves6Part1514 moves6Part1515)
/-- Generated certificate helper. -/
noncomputable def moves6Part1517 : MoveTable := (.leaf (⟨3, 24, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (-16, 3, -24)), 0x2d, 0x1d062, 0x884676948b1013244d46639f0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1518 : MoveTable := (.leaf (⟨9, 27,
    (18, 0, 0), ((21, 16, 12), (16, -3, -24), (12, -24, 11)), 0xe1, 0x2a318,
    0x484ec1881021a688a8ab7ba4d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1519 : MoveTable := (.node moves6Part1517 moves6Part1518)
/-- Generated certificate helper. -/
noncomputable def moves6Part1520 : MoveTable := (.node moves6Part1516 moves6Part1519)
/-- Generated certificate helper. -/
noncomputable def moves6Part1521 : MoveTable := (.leaf (⟨4, 28, (0, 18, 0), ((29, 0, 0), (0,
    21, 20), (0, 20, -21)), 0xd8, 0x2508b, 0x84a33180e4088a66a12c7a96e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1522 : MoveTable := (.leaf (⟨4, 28, (0,
    16, 0), ((29, 0, 0), (0, 20, 21), (0, -21, 20)), 0xe4, 0x2c419, 0xc8794271094464bdab4398a,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1523 : MoveTable := (.node moves6Part1521 moves6Part1522)
/-- Generated certificate helper. -/
noncomputable def moves6Part1524 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1526 : MoveTable := (.node moves6Part1524 moves6Part1525)
/-- Generated certificate helper. -/
noncomputable def moves6Part1527 : MoveTable := (.node moves6Part1523 moves6Part1526)
/-- Generated certificate helper. -/
noncomputable def moves6Part1528 : MoveTable := (.node moves6Part1520 moves6Part1527)
/-- Generated certificate helper. -/
noncomputable def moves6Part1529 : MoveTable := (.node moves6Part1513 moves6Part1528)
/-- Generated certificate helper. -/
noncomputable def moves6Part1530 : MoveTable := (.node moves6Part1498 moves6Part1529)
/-- Generated certificate helper. -/
noncomputable def moves6Part1531 : MoveTable := (.node moves6Part1467 moves6Part1530)
/-- Generated certificate helper. -/
noncomputable def moves6Part1532 : MoveTable := (.node moves6Part1404 moves6Part1531)
/-- Generated certificate helper. -/
noncomputable def moves6Part1533 : MoveTable := (.node moves6Part1277 moves6Part1532)
/-- Generated certificate helper. -/
noncomputable def moves6Part1534 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2),
    (-2, -2, 1)), 0, 0x14e5, 0x98d45338e94458b6be0291001,
    0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1535 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1536 : MoveTable := (.node moves6Part1534 moves6Part1535)
/-- Generated certificate helper. -/
noncomputable def moves6Part1537 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, 2, -2),
    (-2, -1, -2), (-2, 2, 1)), 0, 0x8ae2, 0x31dc99a86562d1100644809af,
    0x2b8e1a047f64dd3b2c15c7b4d8342ad00544f3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1538 : MoveTable := (.leaf (⟨5, 2, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (2, 1, -2)), 0, 0xbb10, 0xac1140de54ba0a110f3349ac,
    0x37657113eb1d196615a02e2d17033982b491af⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1539 : MoveTable := (.node moves6Part1537 moves6Part1538)
/-- Generated certificate helper. -/
noncomputable def moves6Part1540 : MoveTable := (.node moves6Part1536 moves6Part1539)
/-- Generated certificate helper. -/
noncomputable def moves6Part1541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1542 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1543 : MoveTable := (.node moves6Part1541 moves6Part1542)
/-- Generated certificate helper. -/
noncomputable def moves6Part1544 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1545 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1546 : MoveTable := (.node moves6Part1544 moves6Part1545)
/-- Generated certificate helper. -/
noncomputable def moves6Part1547 : MoveTable := (.node moves6Part1543 moves6Part1546)
/-- Generated certificate helper. -/
noncomputable def moves6Part1548 : MoveTable := (.node moves6Part1540 moves6Part1547)
/-- Generated certificate helper. -/
noncomputable def moves6Part1549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1551 : MoveTable := (.node moves6Part1549 moves6Part1550)
/-- Generated certificate helper. -/
noncomputable def moves6Part1552 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1554 : MoveTable := (.node moves6Part1552 moves6Part1553)
/-- Generated certificate helper. -/
noncomputable def moves6Part1555 : MoveTable := (.node moves6Part1551 moves6Part1554)
/-- Generated certificate helper. -/
noncomputable def moves6Part1556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1558 : MoveTable := (.node moves6Part1556 moves6Part1557)
/-- Generated certificate helper. -/
noncomputable def moves6Part1559 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1560 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1561 : MoveTable := (.node moves6Part1559 moves6Part1560)
/-- Generated certificate helper. -/
noncomputable def moves6Part1562 : MoveTable := (.node moves6Part1558 moves6Part1561)
/-- Generated certificate helper. -/
noncomputable def moves6Part1563 : MoveTable := (.node moves6Part1555 moves6Part1562)
/-- Generated certificate helper. -/
noncomputable def moves6Part1564 : MoveTable := (.node moves6Part1548 moves6Part1563)
/-- Generated certificate helper. -/
noncomputable def moves6Part1565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1567 : MoveTable := (.node moves6Part1565 moves6Part1566)
/-- Generated certificate helper. -/
noncomputable def moves6Part1568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1569 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1570 : MoveTable := (.node moves6Part1568 moves6Part1569)
/-- Generated certificate helper. -/
noncomputable def moves6Part1571 : MoveTable := (.node moves6Part1567 moves6Part1570)
/-- Generated certificate helper. -/
noncomputable def moves6Part1572 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1574 : MoveTable := (.node moves6Part1572 moves6Part1573)
/-- Generated certificate helper. -/
noncomputable def moves6Part1575 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1577 : MoveTable := (.node moves6Part1575 moves6Part1576)
/-- Generated certificate helper. -/
noncomputable def moves6Part1578 : MoveTable := (.node moves6Part1574 moves6Part1577)
/-- Generated certificate helper. -/
noncomputable def moves6Part1579 : MoveTable := (.node moves6Part1571 moves6Part1578)
/-- Generated certificate helper. -/
noncomputable def moves6Part1580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1582 : MoveTable := (.node moves6Part1580 moves6Part1581)
/-- Generated certificate helper. -/
noncomputable def moves6Part1583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1584 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1585 : MoveTable := (.node moves6Part1583 moves6Part1584)
/-- Generated certificate helper. -/
noncomputable def moves6Part1586 : MoveTable := (.node moves6Part1582 moves6Part1585)
/-- Generated certificate helper. -/
noncomputable def moves6Part1587 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1589 : MoveTable := (.node moves6Part1587 moves6Part1588)
/-- Generated certificate helper. -/
noncomputable def moves6Part1590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1592 : MoveTable := (.node moves6Part1590 moves6Part1591)
/-- Generated certificate helper. -/
noncomputable def moves6Part1593 : MoveTable := (.node moves6Part1589 moves6Part1592)
/-- Generated certificate helper. -/
noncomputable def moves6Part1594 : MoveTable := (.node moves6Part1586 moves6Part1593)
/-- Generated certificate helper. -/
noncomputable def moves6Part1595 : MoveTable := (.node moves6Part1579 moves6Part1594)
/-- Generated certificate helper. -/
noncomputable def moves6Part1596 : MoveTable := (.node moves6Part1564 moves6Part1595)
/-- Generated certificate helper. -/
noncomputable def moves6Part1597 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1598 : MoveTable := (.leaf (⟨8, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0), (4, 0, -3)), 0x93, 0, 0x289471a08169a405be2c74133,
    0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1599 : MoveTable := (.node moves6Part1597 moves6Part1598)
/-- Generated certificate helper. -/
noncomputable def moves6Part1600 : MoveTable := (.leaf (⟨2, 1, (2, 0, 0), ((3, 0, -4), (0,
    -5, 0), (4, 0, 3)), 0x93, 0, 0x32c64015220b8f1621f29b60a,
    0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1601 : MoveTable := (.leaf (⟨9, 2, (2, 0, 0), ((3, -4, 0), (0, 0, 5),
    (-4, -3, 0)), 0x78, 0, 0x11caa40464301b2641f35a62e,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1602 : MoveTable := (.node moves6Part1600 moves6Part1601)
/-- Generated certificate helper. -/
noncomputable def moves6Part1603 : MoveTable := (.node moves6Part1599 moves6Part1602)
/-- Generated certificate helper. -/
noncomputable def moves6Part1604 : MoveTable := (.leaf (⟨7, 5, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, -4, 3)), 0x72, 0, 0x104c55a92894271690ef6006e,
    0x3bc3880b20c289292e898ad9e6b07eaccbd378⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1605 : MoveTable := (.leaf (⟨7, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4, 0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1606 : MoveTable := (.node moves6Part1604 moves6Part1605)
/-- Generated certificate helper. -/
noncomputable def moves6Part1607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1608 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1609 : MoveTable := (.node moves6Part1607 moves6Part1608)
/-- Generated certificate helper. -/
noncomputable def moves6Part1610 : MoveTable := (.node moves6Part1606 moves6Part1609)
/-- Generated certificate helper. -/
noncomputable def moves6Part1611 : MoveTable := (.node moves6Part1603 moves6Part1610)
/-- Generated certificate helper. -/
noncomputable def moves6Part1612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1614 : MoveTable := (.node moves6Part1612 moves6Part1613)
/-- Generated certificate helper. -/
noncomputable def moves6Part1615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1617 : MoveTable := (.node moves6Part1615 moves6Part1616)
/-- Generated certificate helper. -/
noncomputable def moves6Part1618 : MoveTable := (.node moves6Part1614 moves6Part1617)
/-- Generated certificate helper. -/
noncomputable def moves6Part1619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1620 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1621 : MoveTable := (.node moves6Part1619 moves6Part1620)
/-- Generated certificate helper. -/
noncomputable def moves6Part1622 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1623 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1624 : MoveTable := (.node moves6Part1622 moves6Part1623)
/-- Generated certificate helper. -/
noncomputable def moves6Part1625 : MoveTable := (.node moves6Part1621 moves6Part1624)
/-- Generated certificate helper. -/
noncomputable def moves6Part1626 : MoveTable := (.node moves6Part1618 moves6Part1625)
/-- Generated certificate helper. -/
noncomputable def moves6Part1627 : MoveTable := (.node moves6Part1611 moves6Part1626)
/-- Generated certificate helper. -/
noncomputable def moves6Part1628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1629 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1630 : MoveTable := (.node moves6Part1628 moves6Part1629)
/-- Generated certificate helper. -/
noncomputable def moves6Part1631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1633 : MoveTable := (.node moves6Part1631 moves6Part1632)
/-- Generated certificate helper. -/
noncomputable def moves6Part1634 : MoveTable := (.node moves6Part1630 moves6Part1633)
/-- Generated certificate helper. -/
noncomputable def moves6Part1635 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1637 : MoveTable := (.node moves6Part1635 moves6Part1636)
/-- Generated certificate helper. -/
noncomputable def moves6Part1638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1640 : MoveTable := (.node moves6Part1638 moves6Part1639)
/-- Generated certificate helper. -/
noncomputable def moves6Part1641 : MoveTable := (.node moves6Part1637 moves6Part1640)
/-- Generated certificate helper. -/
noncomputable def moves6Part1642 : MoveTable := (.node moves6Part1634 moves6Part1641)
/-- Generated certificate helper. -/
noncomputable def moves6Part1643 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1644 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1645 : MoveTable := (.node moves6Part1643 moves6Part1644)
/-- Generated certificate helper. -/
noncomputable def moves6Part1646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1648 : MoveTable := (.node moves6Part1646 moves6Part1647)
/-- Generated certificate helper. -/
noncomputable def moves6Part1649 : MoveTable := (.node moves6Part1645 moves6Part1648)
/-- Generated certificate helper. -/
noncomputable def moves6Part1650 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1652 : MoveTable := (.node moves6Part1650 moves6Part1651)
/-- Generated certificate helper. -/
noncomputable def moves6Part1653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1655 : MoveTable := (.node moves6Part1653 moves6Part1654)
/-- Generated certificate helper. -/
noncomputable def moves6Part1656 : MoveTable := (.node moves6Part1652 moves6Part1655)
/-- Generated certificate helper. -/
noncomputable def moves6Part1657 : MoveTable := (.node moves6Part1649 moves6Part1656)
/-- Generated certificate helper. -/
noncomputable def moves6Part1658 : MoveTable := (.node moves6Part1642 moves6Part1657)
/-- Generated certificate helper. -/
noncomputable def moves6Part1659 : MoveTable := (.node moves6Part1627 moves6Part1658)
/-- Generated certificate helper. -/
noncomputable def moves6Part1660 : MoveTable := (.node moves6Part1596 moves6Part1659)
/-- Generated certificate helper. -/
noncomputable def moves6Part1661 : MoveTable := (.leaf (⟨3, 6, (1, 0, 0), ((1, -18, -6), (18, -1,
    6), (-6, -6, 17)),
    0x1b, 0x20a99, 0, 0x1a7b86aa8ac05e2246cce0fd0bae1b316d9289⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1662 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1,
    18, -6), (6, 6, 17), (-18, 1, 6)), 0x8d, 0xd898, 0,
    0x150068f84cd012f48f8ee4d1dd9c70a95cd8cb⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1663 : MoveTable := (.node moves6Part1661 moves6Part1662)
/-- Generated certificate helper. -/
noncomputable def moves6Part1664 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, -6, -18),
    (-18, -6, 1), (6, -17, 6)), 0xd8, 0x1c350, 0, 0x112d3b03128a46db8f3c12ce82b70e6335d0db⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1665 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0), ((1, -6, 18), (-18, -6,
    -1), (-6, 17, 6)), 0x27, 0x2b460, 0,
    0x2697ec79584a4bb1dd899a8072d4c0a5051eba⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1666 : MoveTable := (.node moves6Part1664 moves6Part1665)
/-- Generated certificate helper. -/
noncomputable def moves6Part1667 : MoveTable := (.node moves6Part1663 moves6Part1666)
/-- Generated certificate helper. -/
noncomputable def moves6Part1668 : MoveTable := (.leaf (⟨11, 1, (1, 0, 0), ((1, 6,
    -18), (-18, 6, 1), (6, 17, 6)), 0x8d, 0x23151, 0, 0x2482904ac0f4e4b0f0e3db68cc39adfa0dd0cb⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1669 : MoveTable := (.leaf (⟨8, 0, (1, 0, 0), ((1, 6, 18), (-18, 6,
    -1), (-6, -17, 6)), 0x72, 0x1d062, 0,
    0x133291611e5fb6a226776ec94302b501cd1eaa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1670 : MoveTable := (.node moves6Part1668 moves6Part1669)
/-- Generated certificate helper. -/
noncomputable def moves6Part1671 : MoveTable := (.leaf (⟨3, 6, (1, 0, 0), ((1, 18, -6),
    (18, 1, 6), (-6, 6, 17)), 0xb1, 0x429d, 0, 0xed0162baaae183f3391b88c586cebb424929b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1672 : MoveTable := (.leaf (⟨7, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18, -1, 6)), 0xd8, 0x2909c, 0,
    0x20a405333e01a9363b23cbda55c2670775d8d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1673 : MoveTable := (.node moves6Part1671 moves6Part1672)
/-- Generated certificate helper. -/
noncomputable def moves6Part1674 : MoveTable := (.node moves6Part1670 moves6Part1673)
/-- Generated certificate helper. -/
noncomputable def moves6Part1675 : MoveTable := (.node moves6Part1667 moves6Part1674)
/-- Generated certificate helper. -/
noncomputable def moves6Part1676 : MoveTable := (.leaf (⟨9, 11, (10, 0,
    0), ((-17, 6, 6), (-6, 1, -18), (-6, -18, 1)), 0xe4, 0x8953, 0,
    0x1cc4c56299468e07a7055583648fdd256836fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1677 : MoveTable := (.leaf (⟨6, 11, (9, 0, 0), ((17, -6, 6), (6, -1,
    -18), (6, 18, 1)), 0xb1, 0x18ab, 0, 0x18e8a44b2cd030f0fda830ac99e4a6ed285dba⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1678 : MoveTable := (.node moves6Part1676 moves6Part1677)
/-- Generated certificate helper. -/
noncomputable def moves6Part1679 : MoveTable := (.leaf (⟨9, 11, (10, 0, 0), ((-17, -6, 6), (-6,
    -1, -18), (-6, 18, 1)), 0x4e, 0x1754, 0,
    0x18e1a2655893156015e9f8195b7423cd9d36f0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1680 : MoveTable := (.leaf (⟨6, 9, (9, 0, 0), ((17, 6, 6), (-6, -1,
    18), (6, -18, 1)), 0xb1, 0xb0a5, 0, 0x2123016d115e7b13634f03dc33558aae8a666e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1681 : MoveTable := (.node moves6Part1679 moves6Part1680)
/-- Generated certificate helper. -/
noncomputable def moves6Part1682 : MoveTable := (.node moves6Part1678 moves6Part1681)
/-- Generated certificate helper. -/
noncomputable def moves6Part1683 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0), ((15, 10, 6), (-6,
    15, -10), (-10, 6, 15)), 0x87, 0xa8c5,
    0, 0x6abc135d02d20e17941c85335fd8b27476f82⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1684 : MoveTable := (.leaf (⟨6, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15), (-10, 15, -6)), 0x6c, 0xa760, 0, 0x6ad26d79401542c812e0f98be66a359dd89dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1685 : MoveTable := (.node moves6Part1683 moves6Part1684)
/-- Generated certificate helper. -/
noncomputable def moves6Part1686 : MoveTable := (.leaf (⟨0, 14, (14, 0, 0), ((15, -6, 10), (-6,
    10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6ba0233b5d1bc1b2411549e35953c9d0ebc3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1687 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, 10, 6), (6, 15,
    -10), (-10, -6, -15)), 0x87, 0x1181d, 0, 0x6b9dc1ba2236214c9c2b22ac9b0e39870f74f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1688 : MoveTable := (.node moves6Part1686 moves6Part1687)
/-- Generated certificate helper. -/
noncomputable def moves6Part1689 : MoveTable := (.node moves6Part1685 moves6Part1688)
/-- Generated certificate helper. -/
noncomputable def moves6Part1690 : MoveTable := (.node moves6Part1682 moves6Part1689)
/-- Generated certificate helper. -/
noncomputable def moves6Part1691 : MoveTable := (.node moves6Part1675 moves6Part1690)
/-- Generated certificate helper. -/
noncomputable def moves6Part1692 : MoveTable := (.leaf (⟨10, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10, -6,
    15)), 0x78, 0x11ac4, 0, 0x143b4b404d6f0215075e4389d22c7f4cd16f8e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1693 : MoveTable := (.leaf (⟨0, 13, (5, 0, 0),
    ((-15, -6, -10), (-6, -10, 15), (10, -15, -6)), 0x39, 0x11163, 0,
    0x803d338733632982ab2ee98bd0d9eb92ac05d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1694 : MoveTable := (.node moves6Part1692 moves6Part1693)
/-- Generated certificate helper. -/
noncomputable def moves6Part1695 : MoveTable := (.leaf (⟨6, 13, (14, 0, 0), ((15, -6, -10),
    (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0, 0x801ed8ec66874dd76504c5973536a1f1e8a15⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1696 : MoveTable := (.leaf (⟨4, 14, (5, 0, 0), ((-15, -10, 6), (6,
    -15, -10), (-10, 6, -15)), 0x78, 0xaa1c, 0,
    0x1638da8806e77c8b0a3248561f8e6c2b27f741⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1697 : MoveTable := (.node moves6Part1695 moves6Part1696)
/-- Generated certificate helper. -/
noncomputable def moves6Part1698 : MoveTable := (.node moves6Part1694 moves6Part1697)
/-- Generated certificate helper. -/
noncomputable def moves6Part1699 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1701 : MoveTable := (.node moves6Part1699 moves6Part1700)
/-- Generated certificate helper. -/
noncomputable def moves6Part1702 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1703 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1704 : MoveTable := (.node moves6Part1702 moves6Part1703)
/-- Generated certificate helper. -/
noncomputable def moves6Part1705 : MoveTable := (.node moves6Part1701 moves6Part1704)
/-- Generated certificate helper. -/
noncomputable def moves6Part1706 : MoveTable := (.node moves6Part1698 moves6Part1705)
/-- Generated certificate helper. -/
noncomputable def moves6Part1707 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1709 : MoveTable := (.node moves6Part1707 moves6Part1708)
/-- Generated certificate helper. -/
noncomputable def moves6Part1710 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1711 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1712 : MoveTable := (.node moves6Part1710 moves6Part1711)
/-- Generated certificate helper. -/
noncomputable def moves6Part1713 : MoveTable := (.node moves6Part1709 moves6Part1712)
/-- Generated certificate helper. -/
noncomputable def moves6Part1714 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1716 : MoveTable := (.node moves6Part1714 moves6Part1715)
/-- Generated certificate helper. -/
noncomputable def moves6Part1717 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1719 : MoveTable := (.node moves6Part1717 moves6Part1718)
/-- Generated certificate helper. -/
noncomputable def moves6Part1720 : MoveTable := (.node moves6Part1716 moves6Part1719)
/-- Generated certificate helper. -/
noncomputable def moves6Part1721 : MoveTable := (.node moves6Part1713 moves6Part1720)
/-- Generated certificate helper. -/
noncomputable def moves6Part1722 : MoveTable := (.node moves6Part1706 moves6Part1721)
/-- Generated certificate helper. -/
noncomputable def moves6Part1723 : MoveTable := (.node moves6Part1691 moves6Part1722)
/-- Generated certificate helper. -/
noncomputable def moves6Part1724 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, -20, 0), (0, 0,
    29), (-20, 21, 0)), 0xd2, 0x2c2c2, 0x7020b499916c8a3520829bce1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1725 : MoveTable := (.leaf (⟨8, 1, (18, 0,
    0), ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x3262c039706964324d474044f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1726 : MoveTable := (.node moves6Part1724 moves6Part1725)
/-- Generated certificate helper. -/
noncomputable def moves6Part1727 : MoveTable := (.leaf (⟨6, 2, (18, 0, 0), ((21, 0, -20), (0, -29,
    0), (-20, 0, -21)), 0x6c,
    0x25650, 0x7c9419a1a72444e614cb02603, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1728 : MoveTable := (.leaf (⟨4, 1, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29), (-20, -21, 0)), 0x2d, 0x254c1, 0x4b0d17400b28db23866f20948, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1729 : MoveTable := (.node moves6Part1727 moves6Part1728)
/-- Generated certificate helper. -/
noncomputable def moves6Part1730 : MoveTable := (.node moves6Part1726 moves6Part1729)
/-- Generated certificate helper. -/
noncomputable def moves6Part1731 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, 24, 16), (24, -11,
    12), (-16, -12, 21)), 0x39, 0x1754,
    0x7a06c50886805c9996279340b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1732 : MoveTable := (.leaf (⟨3, 8, (19, 0, 0), ((-3, -24, 16), (16,
    12, 21),
    (-24, 11, 12)), 0xc9, 0x14e5, 0x180298a0d2235533b8ac83d62, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1733 : MoveTable := (.node moves6Part1731 moves6Part1732)
/-- Generated certificate helper. -/
noncomputable def moves6Part1734 : MoveTable := (.leaf (⟨1, 5, (10, 0,
    0), ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2, 0x128c443d83838298ca602aced,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1735 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (24, 12, 11)), 0xe1, 0xbb10,
    0x35ca3aca67c9029c09148583, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1736 : MoveTable := (.node moves6Part1734 moves6Part1735)
/-- Generated certificate helper. -/
noncomputable def moves6Part1737 : MoveTable := (.node moves6Part1733 moves6Part1736)
/-- Generated certificate helper. -/
noncomputable def moves6Part1738 : MoveTable := (.node moves6Part1730 moves6Part1737)
/-- Generated certificate helper. -/
noncomputable def moves6Part1739 : MoveTable := (.leaf (⟨1, 5, (10, 0, 0), ((3, -16,
    24), (24, -12, -11), (-16, -21, -12)), 0xd2, 0x14e5, 0x431e3119440a60e3b4ab98232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1740 : MoveTable := (.leaf (⟨3, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12), (24, -12, 11)), 0x1e, 0x19115,
    0x39566039aa409f260d2124670, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1741 : MoveTable := (.node moves6Part1739 moves6Part1740)
/-- Generated certificate helper. -/
noncomputable def moves6Part1742 : MoveTable := (.leaf (⟨4, 5, (10, 0, 0), ((3, -24, 16), (24, 11,
    12), (-16, 12, 21)), 0x93, 0x8953, 0x5104678d0c7260102e4d89e65, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1743 : MoveTable := (.leaf (⟨3, 8, (19, 0,
    0), ((-3, 24, 16), (16, -12, 21), (-24, -11, 12)), 0x9c, 0x8ae2, 0x899121840954c8d58a0f2b0ee,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1744 : MoveTable := (.node moves6Part1742 moves6Part1743)
/-- Generated certificate helper. -/
noncomputable def moves6Part1745 : MoveTable := (.node moves6Part1741 moves6Part1744)
/-- Generated certificate helper. -/
noncomputable def moves6Part1746 : MoveTable := (.leaf (⟨6, 18, (8, 0, 0), ((11, -24, -12), (24,
    3, 16), (-12, -16, 21)),
    0x72, 0xd423, 0x5822a438450cdec4b4d2810e3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1747 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, 24, -12),
    (-24, -3, 16), (12, 16, 21)), 0xd8, 0x29503, 0x2b8485022b9858f6a64624067, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1748 : MoveTable := (.node moves6Part1746 moves6Part1747)
/-- Generated certificate helper. -/
noncomputable def moves6Part1749 : MoveTable := (.leaf (⟨10, 17, (21, 0, 0), ((-11, 12, 24), (-12,
    21, -16), (-24, -16, -3)), 0x27, 0x2b214,
    0x7a826225701362e2c90360267, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1750 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, -12, 24), (24,
    16, -3),
    (-12, 21, 16)), 0x1b, 0xd0d4, 0x8ad40120ae78593818e91b492, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1751 : MoveTable := (.node moves6Part1749 moves6Part1750)
/-- Generated certificate helper. -/
noncomputable def moves6Part1752 : MoveTable := (.node moves6Part1748 moves6Part1751)
/-- Generated certificate helper. -/
noncomputable def moves6Part1753 : MoveTable := (.node moves6Part1745 moves6Part1752)
/-- Generated certificate helper. -/
noncomputable def moves6Part1754 : MoveTable := (.node moves6Part1738 moves6Part1753)
/-- Generated certificate helper. -/
noncomputable def moves6Part1755 : MoveTable := (.leaf (⟨10, 17, (21, 0, 0), ((-11, -12, 24),
    (-12, -21, -16), (-24, 16, -3)), 0x72,
    0x1d811, 0x22d30785468b84d99d8040cb2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1756 : MoveTable := (.leaf (⟨10, 18, (8, 0, 0), ((11, 12, 24), (24,
    -16, -3), (-12, -21, 16)), 0xb1, 0x298d0, 0x1150e8a96064de12486d3a606, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1757 : MoveTable := (.node moves6Part1755 moves6Part1756)
/-- Generated certificate helper. -/
noncomputable def moves6Part1758 : MoveTable := (.leaf (⟨6, 12, (8, 0, 0), ((11, 24, -12), (-24,
    3, -16), (-12, 16, 21)), 0x8d, 0x210ea,
    0x512234b8c89c0ef0958203572, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1759 : MoveTable := (.leaf (⟨7, 18, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (12, -16, 21)), 0x8d, 0xd702, 0x5440b289c863e6119c90919a9, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1760 : MoveTable := (.node moves6Part1758 moves6Part1759)
/-- Generated certificate helper. -/
noncomputable def moves6Part1761 : MoveTable := (.node moves6Part1757 moves6Part1760)
/-- Generated certificate helper. -/
noncomputable def moves6Part1762 : MoveTable := (.leaf (⟨3,
    25, (18, 0, 0), ((21, -16, -12), (12, 24, -11), (16, 3, 24)), 0x87, 0x232a8,
    0x8948a688064386183e7259d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1763 : MoveTable := (.leaf (⟨10, 22, (11, 0, 0), ((-21, 16, -12), (12,
    24, 11),
    (16, 3, -24)), 0xd2, 0x454b, 0x94ee488726acc464e30021ea, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1764 : MoveTable := (.node moves6Part1762 moves6Part1763)
/-- Generated certificate helper. -/
noncomputable def moves6Part1765 : MoveTable := (.leaf (⟨4, 26, (18, 0,
    0), ((21, -12, -16), (16, 24, 3), (-12, 11, -24)), 0x36, 0xc615, 0xbc4334d0049d8592a2b73604,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1766 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3), (-12, 11, 24)), 0x63,
    0x2909c, 0x33d402cc870ac704352e9444c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1767 : MoveTable := (.node moves6Part1765 moves6Part1766)
/-- Generated certificate helper. -/
noncomputable def moves6Part1768 : MoveTable := (.node moves6Part1764 moves6Part1767)
/-- Generated certificate helper. -/
noncomputable def moves6Part1769 : MoveTable := (.node moves6Part1761 moves6Part1768)
/-- Generated certificate helper. -/
noncomputable def moves6Part1770 : MoveTable := (.leaf (⟨4, 26, (18, 0, 0),
    ((21, 12, -16), (16, -24, 3), (-12, -11, -24)), 0x63, 0x21a13, 0x32260089e361527811cd8ae4a,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1771 : MoveTable := (.leaf (⟨11, 20, (18, 0, 0), ((21, 12, 16), (-16,
    24, 3), (-12, -11, 24)), 0x36, 0xd898,
    0x29267329e01c02b132514b90d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1772 : MoveTable := (.node moves6Part1770 moves6Part1771)
/-- Generated certificate helper. -/
noncomputable def moves6Part1773 : MoveTable := (.leaf (⟨3, 25, (18, 0, 0), ((21, 16, -12), (12,
    -24, -11), (16, -3, 24)), 0x78, 0x1c0a9, 0x68046890aa1850e4b1679ca0f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1774 : MoveTable := (.leaf (⟨10, 22,
    (11, 0, 0), ((-21, -16, -12), (12, -24, 11), (16, -3, -24)), 0x2d, 0x2074a,
    0x48c5209cae311ab7a8088c193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1775 : MoveTable := (.node moves6Part1773 moves6Part1774)
/-- Generated certificate helper. -/
noncomputable def moves6Part1776 : MoveTable := (.node moves6Part1772 moves6Part1775)
/-- Generated certificate helper. -/
noncomputable def moves6Part1777 : MoveTable := (.leaf (⟨7, 29, (0, 13, 0), ((29, 0, 0), (0,
    -20, 21), (0, -21, -20)), 0x1b, 0x2c419, 0x731ed0944619c049ad328a910, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1778 : MoveTable := (.leaf (⟨7, 29, (0,
    16, 0), ((29, 0, 0), (0, 20, 21), (0, 21, -20)), 0xb1, 0x2521a, 0x88a673d8d010674422a4ca6b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1779 : MoveTable := (.node moves6Part1777 moves6Part1778)
/-- Generated certificate helper. -/
noncomputable def moves6Part1780 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1781 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1782 : MoveTable := (.node moves6Part1780 moves6Part1781)
/-- Generated certificate helper. -/
noncomputable def moves6Part1783 : MoveTable := (.node moves6Part1779 moves6Part1782)
/-- Generated certificate helper. -/
noncomputable def moves6Part1784 : MoveTable := (.node moves6Part1776 moves6Part1783)
/-- Generated certificate helper. -/
noncomputable def moves6Part1785 : MoveTable := (.node moves6Part1769 moves6Part1784)
/-- Generated certificate helper. -/
noncomputable def moves6Part1786 : MoveTable := (.node moves6Part1754 moves6Part1785)
/-- Generated certificate helper. -/
noncomputable def moves6Part1787 : MoveTable := (.node moves6Part1723 moves6Part1786)
/-- Generated certificate helper. -/
noncomputable def moves6Part1788 : MoveTable := (.node moves6Part1660 moves6Part1787)
/-- Generated certificate helper. -/
noncomputable def moves6Part1789 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -2, -2), (-2, 1,
    -2), (-2,
    -2, 1)), 0, 0x14e5, 0x98d45338e94458b6be0291001, 0x315935fd813861ec57cb34e400ab0d1369c4ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1790 : MoveTable := (.leaf (⟨10, 0, (2, 0, 0), ((-1, 2, -2), (2, 2,
    1), (2, -1, -2)), 0, 0x1754,
    0x54ca33992e621719400d0bc82, 0x31583f923349dc8b4376d9709528b028b8aa67⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1791 : MoveTable := (.node moves6Part1789 moves6Part1790)
/-- Generated certificate helper. -/
noncomputable def moves6Part1792 : MoveTable := (.leaf (⟨9,
    2, (2, 0, 0), ((-1, -2, 2), (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1793 : MoveTable := (.leaf (⟨3, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1794 : MoveTable := (.node moves6Part1792 moves6Part1793)
/-- Generated certificate helper. -/
noncomputable def moves6Part1795 : MoveTable := (.node moves6Part1791 moves6Part1794)
/-- Generated certificate helper. -/
noncomputable def moves6Part1796 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1798 : MoveTable := (.node moves6Part1796 moves6Part1797)
/-- Generated certificate helper. -/
noncomputable def moves6Part1799 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1800 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1801 : MoveTable := (.node moves6Part1799 moves6Part1800)
/-- Generated certificate helper. -/
noncomputable def moves6Part1802 : MoveTable := (.node moves6Part1798 moves6Part1801)
/-- Generated certificate helper. -/
noncomputable def moves6Part1803 : MoveTable := (.node moves6Part1795 moves6Part1802)
/-- Generated certificate helper. -/
noncomputable def moves6Part1804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1806 : MoveTable := (.node moves6Part1804 moves6Part1805)
/-- Generated certificate helper. -/
noncomputable def moves6Part1807 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1808 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1809 : MoveTable := (.node moves6Part1807 moves6Part1808)
/-- Generated certificate helper. -/
noncomputable def moves6Part1810 : MoveTable := (.node moves6Part1806 moves6Part1809)
/-- Generated certificate helper. -/
noncomputable def moves6Part1811 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1813 : MoveTable := (.node moves6Part1811 moves6Part1812)
/-- Generated certificate helper. -/
noncomputable def moves6Part1814 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1815 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1816 : MoveTable := (.node moves6Part1814 moves6Part1815)
/-- Generated certificate helper. -/
noncomputable def moves6Part1817 : MoveTable := (.node moves6Part1813 moves6Part1816)
/-- Generated certificate helper. -/
noncomputable def moves6Part1818 : MoveTable := (.node moves6Part1810 moves6Part1817)
/-- Generated certificate helper. -/
noncomputable def moves6Part1819 : MoveTable := (.node moves6Part1803 moves6Part1818)
/-- Generated certificate helper. -/
noncomputable def moves6Part1820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1822 : MoveTable := (.node moves6Part1820 moves6Part1821)
/-- Generated certificate helper. -/
noncomputable def moves6Part1823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1824 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1825 : MoveTable := (.node moves6Part1823 moves6Part1824)
/-- Generated certificate helper. -/
noncomputable def moves6Part1826 : MoveTable := (.node moves6Part1822 moves6Part1825)
/-- Generated certificate helper. -/
noncomputable def moves6Part1827 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1829 : MoveTable := (.node moves6Part1827 moves6Part1828)
/-- Generated certificate helper. -/
noncomputable def moves6Part1830 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1832 : MoveTable := (.node moves6Part1830 moves6Part1831)
/-- Generated certificate helper. -/
noncomputable def moves6Part1833 : MoveTable := (.node moves6Part1829 moves6Part1832)
/-- Generated certificate helper. -/
noncomputable def moves6Part1834 : MoveTable := (.node moves6Part1826 moves6Part1833)
/-- Generated certificate helper. -/
noncomputable def moves6Part1835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1837 : MoveTable := (.node moves6Part1835 moves6Part1836)
/-- Generated certificate helper. -/
noncomputable def moves6Part1838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1840 : MoveTable := (.node moves6Part1838 moves6Part1839)
/-- Generated certificate helper. -/
noncomputable def moves6Part1841 : MoveTable := (.node moves6Part1837 moves6Part1840)
/-- Generated certificate helper. -/
noncomputable def moves6Part1842 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1844 : MoveTable := (.node moves6Part1842 moves6Part1843)
/-- Generated certificate helper. -/
noncomputable def moves6Part1845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1847 : MoveTable := (.node moves6Part1845 moves6Part1846)
/-- Generated certificate helper. -/
noncomputable def moves6Part1848 : MoveTable := (.node moves6Part1844 moves6Part1847)
/-- Generated certificate helper. -/
noncomputable def moves6Part1849 : MoveTable := (.node moves6Part1841 moves6Part1848)
/-- Generated certificate helper. -/
noncomputable def moves6Part1850 : MoveTable := (.node moves6Part1834 moves6Part1849)
/-- Generated certificate helper. -/
noncomputable def moves6Part1851 : MoveTable := (.node moves6Part1819 moves6Part1850)
/-- Generated certificate helper. -/
noncomputable def moves6Part1852 : MoveTable := (.leaf (⟨5, 1, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (4, -3, 0)), 0xd2, 0, 0x48805190cb8b8e16c9488326f,
    0x127be716323759b62f59460e764c5129a0c1c2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1853 : MoveTable := (.leaf (⟨7, 1, (3, 0, 0), ((-3, 0, -4), (0, 5, 0),
    (-4, 0, 3)), 0x6c, 0, 0x1152022c66706274324f6cd50,
    0x127b2335bef06795a098e2b613bae524a70450⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1854 : MoveTable := (.node moves6Part1852 moves6Part1853)
/-- Generated certificate helper. -/
noncomputable def moves6Part1855 : MoveTable := (.leaf (⟨0, 0, (2, 0, 0), ((3, 0, -4), (4,
    0, 3), (0, 5, 0)), 0x36, 0, 0x128e0199612b0936a5d093e28,
    0x16a2573ac6cb44cc510c1123beddbf0ce68c0c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1856 : MoveTable := (.leaf (⟨10, 3, (3, 0, 0), ((-3, 4, 0), (4, 3, 0),
    (0, 0, 5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c, 0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1857 : MoveTable := (.node moves6Part1855 moves6Part1856)
/-- Generated certificate helper. -/
noncomputable def moves6Part1858 : MoveTable := (.node moves6Part1854 moves6Part1857)
/-- Generated certificate helper. -/
noncomputable def moves6Part1859 : MoveTable := (.leaf (⟨7, 4, (0, 3, 0), ((5, 0, 0), (0, -3, -4),
    (0, -4, 3)), 0xd8, 0,
    0x21c034a16a6b1ee90833818b1, 0x39d4886550026610f07a1736df6e8d312ceab6⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1860 : MoveTable := (.leaf (⟨6, 4, (0, 2,
    0), ((5, 0, 0), (0, 3, -4), (0, 4, 3)), 0x8d, 0, 0x4ad0a200e37b9ac2c6060ce42,
    0x3bc09940195225cde83c184c4a34db9b7b6ab9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1861 : MoveTable := (.node moves6Part1859 moves6Part1860)
/-- Generated certificate helper. -/
noncomputable def moves6Part1862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1863 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1864 : MoveTable := (.node moves6Part1862 moves6Part1863)
/-- Generated certificate helper. -/
noncomputable def moves6Part1865 : MoveTable := (.node moves6Part1861 moves6Part1864)
/-- Generated certificate helper. -/
noncomputable def moves6Part1866 : MoveTable := (.node moves6Part1858 moves6Part1865)
/-- Generated certificate helper. -/
noncomputable def moves6Part1867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1869 : MoveTable := (.node moves6Part1867 moves6Part1868)
/-- Generated certificate helper. -/
noncomputable def moves6Part1870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1872 : MoveTable := (.node moves6Part1870 moves6Part1871)
/-- Generated certificate helper. -/
noncomputable def moves6Part1873 : MoveTable := (.node moves6Part1869 moves6Part1872)
/-- Generated certificate helper. -/
noncomputable def moves6Part1874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1876 : MoveTable := (.node moves6Part1874 moves6Part1875)
/-- Generated certificate helper. -/
noncomputable def moves6Part1877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1879 : MoveTable := (.node moves6Part1877 moves6Part1878)
/-- Generated certificate helper. -/
noncomputable def moves6Part1880 : MoveTable := (.node moves6Part1876 moves6Part1879)
/-- Generated certificate helper. -/
noncomputable def moves6Part1881 : MoveTable := (.node moves6Part1873 moves6Part1880)
/-- Generated certificate helper. -/
noncomputable def moves6Part1882 : MoveTable := (.node moves6Part1866 moves6Part1881)
/-- Generated certificate helper. -/
noncomputable def moves6Part1883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1884 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1885 : MoveTable := (.node moves6Part1883 moves6Part1884)
/-- Generated certificate helper. -/
noncomputable def moves6Part1886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1888 : MoveTable := (.node moves6Part1886 moves6Part1887)
/-- Generated certificate helper. -/
noncomputable def moves6Part1889 : MoveTable := (.node moves6Part1885 moves6Part1888)
/-- Generated certificate helper. -/
noncomputable def moves6Part1890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1891 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1892 : MoveTable := (.node moves6Part1890 moves6Part1891)
/-- Generated certificate helper. -/
noncomputable def moves6Part1893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1895 : MoveTable := (.node moves6Part1893 moves6Part1894)
/-- Generated certificate helper. -/
noncomputable def moves6Part1896 : MoveTable := (.node moves6Part1892 moves6Part1895)
/-- Generated certificate helper. -/
noncomputable def moves6Part1897 : MoveTable := (.node moves6Part1889 moves6Part1896)
/-- Generated certificate helper. -/
noncomputable def moves6Part1898 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1900 : MoveTable := (.node moves6Part1898 moves6Part1899)
/-- Generated certificate helper. -/
noncomputable def moves6Part1901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1903 : MoveTable := (.node moves6Part1901 moves6Part1902)
/-- Generated certificate helper. -/
noncomputable def moves6Part1904 : MoveTable := (.node moves6Part1900 moves6Part1903)
/-- Generated certificate helper. -/
noncomputable def moves6Part1905 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1906 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1907 : MoveTable := (.node moves6Part1905 moves6Part1906)
/-- Generated certificate helper. -/
noncomputable def moves6Part1908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1909 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1910 : MoveTable := (.node moves6Part1908 moves6Part1909)
/-- Generated certificate helper. -/
noncomputable def moves6Part1911 : MoveTable := (.node moves6Part1907 moves6Part1910)
/-- Generated certificate helper. -/
noncomputable def moves6Part1912 : MoveTable := (.node moves6Part1904 moves6Part1911)
/-- Generated certificate helper. -/
noncomputable def moves6Part1913 : MoveTable := (.node moves6Part1897 moves6Part1912)
/-- Generated certificate helper. -/
noncomputable def moves6Part1914 : MoveTable := (.node moves6Part1882 moves6Part1913)
/-- Generated certificate helper. -/
noncomputable def moves6Part1915 : MoveTable := (.node moves6Part1851 moves6Part1914)
/-- Generated certificate helper. -/
noncomputable def moves6Part1916 : MoveTable := (.leaf (⟨10, 2, (1,
    0, 0), ((1, -18, -6), (-6, -6, 17), (-18, 1, -6)), 0x72, 0x22ac8, 0,
    0x22bd832692049e11c5d4193b0fad0be95c1eea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1917 : MoveTable := (.leaf (⟨8, 4, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17), (18, -1, -6)), 0x72, 0x15843, 0, 0xaf1d517330e257570751b20627c8877ab6524⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1918 : MoveTable := (.node moves6Part1916 moves6Part1917)
/-- Generated certificate helper. -/
noncomputable def moves6Part1919 : MoveTable := (.leaf (⟨4, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0xafbb2a219d06853b25356ee071a06e714d899⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1920 : MoveTable := (.leaf (⟨6, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6,
    -1), (-6, 17, 6)), 0xd8, 0x282a3, 0, 0x186850162094bc4e3d726471f33bb85af2a355⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1921 : MoveTable := (.node moves6Part1919 moves6Part1920)
/-- Generated certificate helper. -/
noncomputable def moves6Part1922 : MoveTable := (.node moves6Part1918 moves6Part1921)
/-- Generated certificate helper. -/
noncomputable def moves6Part1923 : MoveTable := (.leaf (⟨2, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x22b32009d8b322c093e31da6bc75b53a1be147⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1924 : MoveTable := (.leaf (⟨9, 1, (18, 0, 0), ((-1, -6, -18), (18,
    -6, 1), (-6, -17, 6)), 0x27, 0x1c0a9, 0, 0x112215421e1da626077f2cd9c721bd41dd9a8b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1925 : MoveTable := (.node moves6Part1923 moves6Part1924)
/-- Generated certificate helper. -/
noncomputable def moves6Part1926 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, 18, -6), (-6, 6,
    17), (18, 1, 6)), 0x72, 0xd0d4, 0,
    0x1500a269c1f406cb71793a5ad04ee32e359ad9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1927 : MoveTable := (.leaf (⟨9, 5, (1, 0, 0), ((1, 18, 6), (6, -6,
    17), (18, 1, -6)), 0x72, 0x21685, 0, 0x1c4304ed4d87464df55457cd6e02974192e117⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1928 : MoveTable := (.node moves6Part1926 moves6Part1927)
/-- Generated certificate helper. -/
noncomputable def moves6Part1929 : MoveTable := (.node moves6Part1925 moves6Part1928)
/-- Generated certificate helper. -/
noncomputable def moves6Part1930 : MoveTable := (.node moves6Part1922 moves6Part1929)
/-- Generated certificate helper. -/
noncomputable def moves6Part1931 : MoveTable := (.leaf (⟨3, 11, (10, 0, 0), ((-17, 6, 6), (-6, 1,
    -18), (-6, -18, 1)), 0xe4,
    0x8953, 0, 0x1cc4c56299468e07a7055583648fdd256836fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1932 : MoveTable := (.leaf (⟨2, 9, (9, 0, 0), ((17, -6, 6),
    (-6, -18, -1), (6, -1, -18)), 0xd8, 0xb82a, 0, 0x2126940733d621f09db0769aa988c5f519d1d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1933 : MoveTable := (.node moves6Part1931 moves6Part1932)
/-- Generated certificate helper. -/
noncomputable def moves6Part1934 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((-17, -6, 6), (-6,
    18, 1), (-6, -1, -18)), 0x8d, 0x851d,
    0, 0x1cc1162848d733d438e2ba07d3363489bbc34d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1935 : MoveTable := (.leaf (⟨0, 8, (10, 0, 0), ((-17, -6, -6), (6,
    1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0, 0x2333814c091c6b97434745ccb77482ec9ae24f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1936 : MoveTable := (.node moves6Part1934 moves6Part1935)
/-- Generated certificate helper. -/
noncomputable def moves6Part1937 : MoveTable := (.node moves6Part1933 moves6Part1936)
/-- Generated certificate helper. -/
noncomputable def moves6Part1938 : MoveTable := (.leaf (⟨4, 12, (5, 0, 0), ((-15, -10, -6), (-10,
    6, 15), (-6, 15, -10)), 0xb4,
    0x18a54, 0, 0x28ac897c0b701e8d4515275bdbc645d99dba0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1939 : MoveTable := (.leaf (⟨7, 13, (14, 0, 0), ((15, 6,
    -10), (6, 10, 15), (-10, 15, -6)), 0xc6, 0xa12b, 0, 0x4a1f196387b315415d9377c5a8d4e5ca8a1d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1940 : MoveTable := (.node moves6Part1938 moves6Part1939)
/-- Generated certificate helper. -/
noncomputable def moves6Part1941 : MoveTable := (.leaf (⟨1, 18, (14, 0, 0), ((15, -6, 10), (-6,
    10, 15), (-10, -15, 6)), 0x39, 0xa12b,
    0, 0x6aa8212bd93ac9f0509168eb1b434df1e385b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1942 : MoveTable := (.leaf (⟨11, 12, (14, 0, 0), ((15, -10, -6),
    (10, 6, 15), (6, 15, -10)), 0x1e, 0x1888d, 0, 0x2886c58b92553a4aaa1b43cba2ce35eb076d3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1943 : MoveTable := (.node moves6Part1941 moves6Part1942)
/-- Generated certificate helper. -/
noncomputable def moves6Part1944 : MoveTable := (.node moves6Part1940 moves6Part1943)
/-- Generated certificate helper. -/
noncomputable def moves6Part1945 : MoveTable := (.node moves6Part1937 moves6Part1944)
/-- Generated certificate helper. -/
noncomputable def moves6Part1946 : MoveTable := (.node moves6Part1930 moves6Part1945)
/-- Generated certificate helper. -/
noncomputable def moves6Part1947 : MoveTable := (.leaf (⟨9, 17, (5, 0, 0), ((-15, 10, -6), (-6,
    -15, -10), (-10,
    -6, 15)), 0x87, 0xaa1c, 0, 0xa0cb6a336b0f5a8e82585766dd3875320d391⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1948 : MoveTable := (.leaf (⟨3, 13, (5, 0,
    0), ((-15, -6, -10), (-6, -10, 15), (10, -15, -6)), 0x39, 0x11163, 0,
    0x803d338733632982ab2ee98bd0d9eb92ac05d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1949 : MoveTable := (.node moves6Part1947 moves6Part1948)
/-- Generated certificate helper. -/
noncomputable def moves6Part1950 : MoveTable := (.leaf (⟨9, 13, (14, 0, 0), ((15, -6, -10),
    (6, -10, 15), (-10, -15, -6)), 0x6c, 0x11728, 0, 0x801ed8ec66874dd76504c5973536a1f1e8a15⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1951 : MoveTable := (.leaf (⟨8, 13, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (10, -6, 15)), 0x87, 0x11ac4, 0,
    0x80767671d198b06e54996a9a39193f4d876a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1952 : MoveTable := (.node moves6Part1950 moves6Part1951)
/-- Generated certificate helper. -/
noncomputable def moves6Part1953 : MoveTable := (.node moves6Part1949 moves6Part1952)
/-- Generated certificate helper. -/
noncomputable def moves6Part1954 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1956 : MoveTable := (.node moves6Part1954 moves6Part1955)
/-- Generated certificate helper. -/
noncomputable def moves6Part1957 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1958 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1959 : MoveTable := (.node moves6Part1957 moves6Part1958)
/-- Generated certificate helper. -/
noncomputable def moves6Part1960 : MoveTable := (.node moves6Part1956 moves6Part1959)
/-- Generated certificate helper. -/
noncomputable def moves6Part1961 : MoveTable := (.node moves6Part1953 moves6Part1960)
/-- Generated certificate helper. -/
noncomputable def moves6Part1962 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1964 : MoveTable := (.node moves6Part1962 moves6Part1963)
/-- Generated certificate helper. -/
noncomputable def moves6Part1965 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1966 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1967 : MoveTable := (.node moves6Part1965 moves6Part1966)
/-- Generated certificate helper. -/
noncomputable def moves6Part1968 : MoveTable := (.node moves6Part1964 moves6Part1967)
/-- Generated certificate helper. -/
noncomputable def moves6Part1969 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1971 : MoveTable := (.node moves6Part1969 moves6Part1970)
/-- Generated certificate helper. -/
noncomputable def moves6Part1972 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1974 : MoveTable := (.node moves6Part1972 moves6Part1973)
/-- Generated certificate helper. -/
noncomputable def moves6Part1975 : MoveTable := (.node moves6Part1971 moves6Part1974)
/-- Generated certificate helper. -/
noncomputable def moves6Part1976 : MoveTable := (.node moves6Part1968 moves6Part1975)
/-- Generated certificate helper. -/
noncomputable def moves6Part1977 : MoveTable := (.node moves6Part1961 moves6Part1976)
/-- Generated certificate helper. -/
noncomputable def moves6Part1978 : MoveTable := (.node moves6Part1946 moves6Part1977)
/-- Generated certificate helper. -/
noncomputable def moves6Part1979 : MoveTable := (.leaf (⟨10, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x815c84924f9b00152cc76c443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1980 : MoveTable := (.leaf (⟨11, 3, (11, 0,
    0), ((-21, 0, -20), (20, 0, -21), (0, 29, 0)), 0x63, 0x254c1, 0x2a20e23d32606603c563508cd,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1981 : MoveTable := (.node moves6Part1979 moves6Part1980)
/-- Generated certificate helper. -/
noncomputable def moves6Part1982 : MoveTable := (.leaf (⟨2, 3, (18, 0, 0), ((21, 0, -20), (-20, 0,
    -21), (0, 29, 0)), 0xc9,
    0x2521a, 0x74105925e404c2c6984a1ae27, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1983 : MoveTable := (.leaf (⟨5, 1, (18, 0, 0), ((21, -20, 0), (0, 0,
    29), (20, 21, 0)), 0x87, 0x2c419, 0x5c00e8b0c91964d09df31110a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1984 : MoveTable := (.node moves6Part1982 moves6Part1983)
/-- Generated certificate helper. -/
noncomputable def moves6Part1985 : MoveTable := (.node moves6Part1981 moves6Part1984)
/-- Generated certificate helper. -/
noncomputable def moves6Part1986 : MoveTable := (.leaf (⟨2, 5, (10, 0, 0), ((3, 24, 16), (24, -11,
    12), (-16, -12, 21)), 0x39, 0x1754,
    0x7a06c50886805c9996279340b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1987 : MoveTable := (.leaf (⟨7, 5, (19, 0, 0), ((-3, -24, 16), (-24,
    11, 12),
    (16, 12, 21)), 0xc6, 0x86ac, 0x3088a6206f0c12e2ccf16c960, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1988 : MoveTable := (.node moves6Part1986 moves6Part1987)
/-- Generated certificate helper. -/
noncomputable def moves6Part1989 : MoveTable := (.leaf (⟨7, 6, (19, 0,
    0), ((-3, -16, -24), (-16, 21, -12), (-24, -12, 11)), 0xb4, 0x19aa0,
    0x32ca7535c093c4884e240a46c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1990 : MoveTable := (.leaf (⟨5, 10, (10, 0, 0), ((3, 16, -24), (-24,
    -12, -11),
    (16, -21, -12)), 0x78, 0x1ab01, 0x231eb1a4256cd468c8f0409c0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1991 : MoveTable := (.node moves6Part1989 moves6Part1990)
/-- Generated certificate helper. -/
noncomputable def moves6Part1992 : MoveTable := (.node moves6Part1988 moves6Part1991)
/-- Generated certificate helper. -/
noncomputable def moves6Part1993 : MoveTable := (.node moves6Part1985 moves6Part1992)
/-- Generated certificate helper. -/
noncomputable def moves6Part1994 : MoveTable := (.leaf (⟨3, 11, (19, 0, 0), ((-3, 16, -24), (24,
    -12, -11), (16, 21, 12)), 0x78, 0x1942c,
    0x54265201023ad910c869799cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1995 : MoveTable := (.leaf (⟨9, 6, (10, 0, 0), ((3, -16, -24), (16,
    21, -12),
    (24, -12, 11)), 0x1e, 0x19115, 0x39566039aa409f260d2124670, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1996 : MoveTable := (.node moves6Part1994 moves6Part1995)
/-- Generated certificate helper. -/
noncomputable def moves6Part1997 : MoveTable := (.leaf (⟨8, 10, (10,
    0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x48ca16116f6aa663a22e90202, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1998 : MoveTable := (.leaf (⟨0, 7, (10, 0, 0), ((3, -24, -16), (16,
    -12, 21),
    (-24, -11, 12)), 0x63, 0x13a21, 0x90571218ea4c06e4166c13c0d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part1999 : MoveTable := (.node moves6Part1997 moves6Part1998)
/-- Generated certificate helper. -/
noncomputable def moves6Part2000 : MoveTable := (.node moves6Part1996 moves6Part1999)
/-- Generated certificate helper. -/
noncomputable def moves6Part2001 : MoveTable := (.leaf (⟨0,
    13, (21, 0, 0), ((-11, 24, 12), (24, 3, 16), (-12, -16, 21)), 0x8d, 0x152e0,
    0x41e495b4a23418f5383198c04, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2002 : MoveTable := (.leaf (⟨7, 13, (8, 0, 0), ((11, -24, 12), (-24,
    -3, 16),
    (12, 16, 21)), 0x27, 0x2a318, 0x134ab49e48819ec72a211cc80, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2003 : MoveTable := (.node moves6Part2001 moves6Part2002)
/-- Generated certificate helper. -/
noncomputable def moves6Part2004 : MoveTable := (.leaf (⟨10, 13, (21,
    0, 0), ((-11, 12, 24), (24, 16, 3), (-12, 21, -16)), 0xb1, 0x2a644,
    0x6ac453a1323320f0cd4071223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2005 : MoveTable := (.leaf (⟨3, 17, (8, 0, 0), ((11, -12, 24), (12,
    -21, -16),
    (24, 16, -3)), 0x8d, 0x1d284, 0x825643282f689d191468030f3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2006 : MoveTable := (.node moves6Part2004 moves6Part2005)
/-- Generated certificate helper. -/
noncomputable def moves6Part2007 : MoveTable := (.node moves6Part2003 moves6Part2006)
/-- Generated certificate helper. -/
noncomputable def moves6Part2008 : MoveTable := (.node moves6Part2000 moves6Part2007)
/-- Generated certificate helper. -/
noncomputable def moves6Part2009 : MoveTable := (.node moves6Part1993 moves6Part2008)
/-- Generated certificate helper. -/
noncomputable def moves6Part2010 : MoveTable := (.leaf (⟨3, 14, (21, 0, 0), ((-11, -12, 24), (12,
    21, 16), (24, -16, 3)), 0x8d, 0x58ca,
    0x1a15361921934ae801e759051, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2011 : MoveTable := (.leaf (⟨10, 14, (8, 0, 0), ((11, 12, 24), (-12,
    -21, 16),
    (-24, 16, 3)), 0x27, 0x2885a, 0x992c9a1436c9c5040ef22e22, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2012 : MoveTable := (.node moves6Part2010 moves6Part2011)
/-- Generated certificate helper. -/
noncomputable def moves6Part2013 : MoveTable := (.leaf (⟨6, 19, (21, 0,
    0), ((-11, -24, 12), (-24, 3, -16), (-12, 16, 21)), 0x72, 0x22629,
    0x48e445342b84c0c309e53b911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2014 : MoveTable := (.leaf (⟨1, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x5c089099ea7362200cf299588, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2015 : MoveTable := (.node moves6Part2013 moves6Part2014)
/-- Generated certificate helper. -/
noncomputable def moves6Part2016 : MoveTable := (.node moves6Part2012 moves6Part2015)
/-- Generated certificate helper. -/
noncomputable def moves6Part2017 : MoveTable := (.leaf (⟨7, 20, (18, 0, 0), ((21, -16, -12), (-16,
    -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x780ca99ca45c023745ac40932, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2018 : MoveTable := (.leaf (⟨10, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3, -24),
    (-12, -24, -11)), 0xb4, 0x14741, 0x2988c584f07a8406ca711a5c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2019 : MoveTable := (.node moves6Part2017 moves6Part2018)
/-- Generated certificate helper. -/
noncomputable def moves6Part2020 : MoveTable := (.leaf (⟨10, 27,
    (18, 0, 0), ((21, -12, -16), (16, 24, 3), (12, -11, 24)), 0x63, 0x1560c,
    0x40623b12141a6472daa945e5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2021 : MoveTable := (.leaf (⟨4, 24, (11, 0, 0), ((-21, 12, -16), (-12,
    11, 24),
    (16, 24, -3)), 0x39, 0x2b214, 0x2b5640c4e3124125310f9c0ce, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2022 : MoveTable := (.node moves6Part2020 moves6Part2021)
/-- Generated certificate helper. -/
noncomputable def moves6Part2023 : MoveTable := (.node moves6Part2019 moves6Part2022)
/-- Generated certificate helper. -/
noncomputable def moves6Part2024 : MoveTable := (.node moves6Part2016 moves6Part2023)
/-- Generated certificate helper. -/
noncomputable def moves6Part2025 : MoveTable := (.leaf (⟨5, 20, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (12, 11, 24)), 0xc9, 0x298d0,
    0x29e63926580d6160a32725a8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2026 : MoveTable := (.leaf (⟨4, 22, (18, 0, 0), ((21, 12, 16), (-12,
    -11, 24),
    (-16, 24, 3)), 0x39, 0x4ad1, 0x385c51a6423348b045ec54d10, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2027 : MoveTable := (.node moves6Part2025 moves6Part2026)
/-- Generated certificate helper. -/
noncomputable def moves6Part2028 : MoveTable := (.leaf (⟨3, 22, (18, 0,
    0), ((21, 16, -12), (-12, 24, 11), (-16, 3, -24)), 0x87, 0x466a, 0x71ca190c492196d53d008466c,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2029 : MoveTable := (.leaf (⟨9, 26, (18, 0, 0), ((21, 16, 12), (16,
    -3, -24), (-12, 24, -11)), 0xb4, 0x21558,
    0x400d310c2f29d896ac8a849d1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2030 : MoveTable := (.node moves6Part2028 moves6Part2029)
/-- Generated certificate helper. -/
noncomputable def moves6Part2031 : MoveTable := (.node moves6Part2027 moves6Part2030)
/-- Generated certificate helper. -/
noncomputable def moves6Part2032 : MoveTable := (.leaf (⟨7, 28, (0, 16, 0), ((29, 0, 0), (0,
    20, -21), (0, -21, -20)), 0xb1, 0x254c1, 0x8c27238c80284c27a56d7214c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2033 : MoveTable := (.leaf (⟨6, 28, (0,
    13, 0), ((29, 0, 0), (0, -20, -21), (0, 21, -20)), 0x1b, 0x2c2c2, 0x390608ce12308a1531c85b5e9,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2034 : MoveTable := (.node moves6Part2032 moves6Part2033)
/-- Generated certificate helper. -/
noncomputable def moves6Part2035 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2037 : MoveTable := (.node moves6Part2035 moves6Part2036)
/-- Generated certificate helper. -/
noncomputable def moves6Part2038 : MoveTable := (.node moves6Part2034 moves6Part2037)
/-- Generated certificate helper. -/
noncomputable def moves6Part2039 : MoveTable := (.node moves6Part2031 moves6Part2038)
/-- Generated certificate helper. -/
noncomputable def moves6Part2040 : MoveTable := (.node moves6Part2024 moves6Part2039)
/-- Generated certificate helper. -/
noncomputable def moves6Part2041 : MoveTable := (.node moves6Part2009 moves6Part2040)
/-- Generated certificate helper. -/
noncomputable def moves6Part2042 : MoveTable := (.node moves6Part1978 moves6Part2041)
/-- Generated certificate helper. -/
noncomputable def moves6Part2043 : MoveTable := (.node moves6Part1915 moves6Part2042)
/-- Generated certificate helper. -/
noncomputable def moves6Part2044 : MoveTable := (.node moves6Part1788 moves6Part2043)
/-- Generated certificate helper. -/
noncomputable def moves6Part2045 : MoveTable := (.node moves6Part1533 moves6Part2044)
/-- Generated certificate helper. -/
noncomputable def moves6Part2046 : MoveTable := (.node moves6Part1022 moves6Part2045)
/-- Generated certificate helper. -/
noncomputable def moves6Part2047 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, 2,
    2), (-2, 1, -2), (2, 2, -1)), 0, 0x1942c, 0x795030442b53a0994d84688c7,
    0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2048 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305, 0x534011113092d0f638b31c4c7,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2049 : MoveTable := (.node moves6Part2047 moves6Part2048)
/-- Generated certificate helper. -/
noncomputable def moves6Part2050 : MoveTable := (.leaf (⟨10, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2051 : MoveTable := (.leaf (⟨8, 1, (1, 0, 0), ((1, 2, 2), (-2, -1, 2),
    (2, -2, 1)), 0, 0x2959, 0x22c4c41a4754da9004ae1be11,
    0x3343f4b1e39937edb8b0743ba2a25100959a12⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2052 : MoveTable := (.node moves6Part2050 moves6Part2051)
/-- Generated certificate helper. -/
noncomputable def moves6Part2053 : MoveTable := (.node moves6Part2049 moves6Part2052)
/-- Generated certificate helper. -/
noncomputable def moves6Part2054 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2055 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2056 : MoveTable := (.node moves6Part2054 moves6Part2055)
/-- Generated certificate helper. -/
noncomputable def moves6Part2057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2059 : MoveTable := (.node moves6Part2057 moves6Part2058)
/-- Generated certificate helper. -/
noncomputable def moves6Part2060 : MoveTable := (.node moves6Part2056 moves6Part2059)
/-- Generated certificate helper. -/
noncomputable def moves6Part2061 : MoveTable := (.node moves6Part2053 moves6Part2060)
/-- Generated certificate helper. -/
noncomputable def moves6Part2062 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2063 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2064 : MoveTable := (.node moves6Part2062 moves6Part2063)
/-- Generated certificate helper. -/
noncomputable def moves6Part2065 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2066 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2067 : MoveTable := (.node moves6Part2065 moves6Part2066)
/-- Generated certificate helper. -/
noncomputable def moves6Part2068 : MoveTable := (.node moves6Part2064 moves6Part2067)
/-- Generated certificate helper. -/
noncomputable def moves6Part2069 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2071 : MoveTable := (.node moves6Part2069 moves6Part2070)
/-- Generated certificate helper. -/
noncomputable def moves6Part2072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2074 : MoveTable := (.node moves6Part2072 moves6Part2073)
/-- Generated certificate helper. -/
noncomputable def moves6Part2075 : MoveTable := (.node moves6Part2071 moves6Part2074)
/-- Generated certificate helper. -/
noncomputable def moves6Part2076 : MoveTable := (.node moves6Part2068 moves6Part2075)
/-- Generated certificate helper. -/
noncomputable def moves6Part2077 : MoveTable := (.node moves6Part2061 moves6Part2076)
/-- Generated certificate helper. -/
noncomputable def moves6Part2078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2080 : MoveTable := (.node moves6Part2078 moves6Part2079)
/-- Generated certificate helper. -/
noncomputable def moves6Part2081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2082 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2083 : MoveTable := (.node moves6Part2081 moves6Part2082)
/-- Generated certificate helper. -/
noncomputable def moves6Part2084 : MoveTable := (.node moves6Part2080 moves6Part2083)
/-- Generated certificate helper. -/
noncomputable def moves6Part2085 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2086 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2087 : MoveTable := (.node moves6Part2085 moves6Part2086)
/-- Generated certificate helper. -/
noncomputable def moves6Part2088 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2090 : MoveTable := (.node moves6Part2088 moves6Part2089)
/-- Generated certificate helper. -/
noncomputable def moves6Part2091 : MoveTable := (.node moves6Part2087 moves6Part2090)
/-- Generated certificate helper. -/
noncomputable def moves6Part2092 : MoveTable := (.node moves6Part2084 moves6Part2091)
/-- Generated certificate helper. -/
noncomputable def moves6Part2093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2094 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2095 : MoveTable := (.node moves6Part2093 moves6Part2094)
/-- Generated certificate helper. -/
noncomputable def moves6Part2096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2097 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2098 : MoveTable := (.node moves6Part2096 moves6Part2097)
/-- Generated certificate helper. -/
noncomputable def moves6Part2099 : MoveTable := (.node moves6Part2095 moves6Part2098)
/-- Generated certificate helper. -/
noncomputable def moves6Part2100 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2102 : MoveTable := (.node moves6Part2100 moves6Part2101)
/-- Generated certificate helper. -/
noncomputable def moves6Part2103 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2104 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2105 : MoveTable := (.node moves6Part2103 moves6Part2104)
/-- Generated certificate helper. -/
noncomputable def moves6Part2106 : MoveTable := (.node moves6Part2102 moves6Part2105)
/-- Generated certificate helper. -/
noncomputable def moves6Part2107 : MoveTable := (.node moves6Part2099 moves6Part2106)
/-- Generated certificate helper. -/
noncomputable def moves6Part2108 : MoveTable := (.node moves6Part2092 moves6Part2107)
/-- Generated certificate helper. -/
noncomputable def moves6Part2109 : MoveTable := (.node moves6Part2077 moves6Part2108)
/-- Generated certificate helper. -/
noncomputable def moves6Part2110 : MoveTable := (.leaf (⟨4, 3, (3, 0, 0), ((-3, -4, 0), (4,
    -3, 0), (0, 0, 5)), 0x1e, 0, 0x49ca0098887c0439b14b749b1,
    0x85ad35b5aad773d8d31c22ef211427381ca60⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2111 : MoveTable := (.leaf (⟨2, 2, (3, 0, 0), ((-3, 0, -4), (0, -5,
    0),
    (4, 0, -3)), 0x93, 0, 0x289471a08169a405be2c74133, 0xc8c9edac52e982a43601c49afb5e6da58882f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2112 : MoveTable := (.node moves6Part2110 moves6Part2111)
/-- Generated certificate helper. -/
noncomputable def moves6Part2113 : MoveTable := (.leaf (⟨6, 1, (3, 0, 0), ((-3, 0, 4), (0, -5, 0),
    (-4, 0, -3)), 0x39, 0,
    0x24a230d643c42e82a6d7c988, 0x12736377ae5165c473034af54a9cd748c8082e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2114 : MoveTable := (.leaf (⟨4, 3, (3, 0,
    0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2115 : MoveTable := (.node moves6Part2113 moves6Part2114)
/-- Generated certificate helper. -/
noncomputable def moves6Part2116 : MoveTable := (.node moves6Part2112 moves6Part2115)
/-- Generated certificate helper. -/
noncomputable def moves6Part2117 : MoveTable := (.leaf (⟨9, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x180e452d0973d8d894d098452,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2118 : MoveTable := (.leaf (⟨9, 4, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, -4, -3)), 0x72, 0, 0x5216919c04635cf14a6134225,
    0x3bc124a3028c12320743e6bbb5dba4658cd756⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2119 : MoveTable := (.node moves6Part2117 moves6Part2118)
/-- Generated certificate helper. -/
noncomputable def moves6Part2120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2121 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2122 : MoveTable := (.node moves6Part2120 moves6Part2121)
/-- Generated certificate helper. -/
noncomputable def moves6Part2123 : MoveTable := (.node moves6Part2119 moves6Part2122)
/-- Generated certificate helper. -/
noncomputable def moves6Part2124 : MoveTable := (.node moves6Part2116 moves6Part2123)
/-- Generated certificate helper. -/
noncomputable def moves6Part2125 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2127 : MoveTable := (.node moves6Part2125 moves6Part2126)
/-- Generated certificate helper. -/
noncomputable def moves6Part2128 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2129 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2130 : MoveTable := (.node moves6Part2128 moves6Part2129)
/-- Generated certificate helper. -/
noncomputable def moves6Part2131 : MoveTable := (.node moves6Part2127 moves6Part2130)
/-- Generated certificate helper. -/
noncomputable def moves6Part2132 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2134 : MoveTable := (.node moves6Part2132 moves6Part2133)
/-- Generated certificate helper. -/
noncomputable def moves6Part2135 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2137 : MoveTable := (.node moves6Part2135 moves6Part2136)
/-- Generated certificate helper. -/
noncomputable def moves6Part2138 : MoveTable := (.node moves6Part2134 moves6Part2137)
/-- Generated certificate helper. -/
noncomputable def moves6Part2139 : MoveTable := (.node moves6Part2131 moves6Part2138)
/-- Generated certificate helper. -/
noncomputable def moves6Part2140 : MoveTable := (.node moves6Part2124 moves6Part2139)
/-- Generated certificate helper. -/
noncomputable def moves6Part2141 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2142 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2143 : MoveTable := (.node moves6Part2141 moves6Part2142)
/-- Generated certificate helper. -/
noncomputable def moves6Part2144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2145 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2146 : MoveTable := (.node moves6Part2144 moves6Part2145)
/-- Generated certificate helper. -/
noncomputable def moves6Part2147 : MoveTable := (.node moves6Part2143 moves6Part2146)
/-- Generated certificate helper. -/
noncomputable def moves6Part2148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2149 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2150 : MoveTable := (.node moves6Part2148 moves6Part2149)
/-- Generated certificate helper. -/
noncomputable def moves6Part2151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2153 : MoveTable := (.node moves6Part2151 moves6Part2152)
/-- Generated certificate helper. -/
noncomputable def moves6Part2154 : MoveTable := (.node moves6Part2150 moves6Part2153)
/-- Generated certificate helper. -/
noncomputable def moves6Part2155 : MoveTable := (.node moves6Part2147 moves6Part2154)
/-- Generated certificate helper. -/
noncomputable def moves6Part2156 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2157 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2158 : MoveTable := (.node moves6Part2156 moves6Part2157)
/-- Generated certificate helper. -/
noncomputable def moves6Part2159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2160 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2161 : MoveTable := (.node moves6Part2159 moves6Part2160)
/-- Generated certificate helper. -/
noncomputable def moves6Part2162 : MoveTable := (.node moves6Part2158 moves6Part2161)
/-- Generated certificate helper. -/
noncomputable def moves6Part2163 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2164 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2165 : MoveTable := (.node moves6Part2163 moves6Part2164)
/-- Generated certificate helper. -/
noncomputable def moves6Part2166 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2168 : MoveTable := (.node moves6Part2166 moves6Part2167)
/-- Generated certificate helper. -/
noncomputable def moves6Part2169 : MoveTable := (.node moves6Part2165 moves6Part2168)
/-- Generated certificate helper. -/
noncomputable def moves6Part2170 : MoveTable := (.node moves6Part2162 moves6Part2169)
/-- Generated certificate helper. -/
noncomputable def moves6Part2171 : MoveTable := (.node moves6Part2155 moves6Part2170)
/-- Generated certificate helper. -/
noncomputable def moves6Part2172 : MoveTable := (.node moves6Part2140 moves6Part2171)
/-- Generated certificate helper. -/
noncomputable def moves6Part2173 : MoveTable := (.node moves6Part2109 moves6Part2172)
/-- Generated certificate helper. -/
noncomputable def moves6Part2174 : MoveTable := (.leaf (⟨6, 5, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (18, -1, 6)), 0x8d, 0x21a13, 0,
    0x1c4a0ec969c26e2e2aabe6cc83b21437aba305⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2175 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1, 18, -6), (-6, -6,
    -17), (-18, 1, 6)), 0x27, 0xca83, 0, 0x8e1d1363b4c15f1517d5930665d80b5bbe105⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2176 : MoveTable := (.node moves6Part2174 moves6Part2175)
/-- Generated certificate helper. -/
noncomputable def moves6Part2177 : MoveTable := (.leaf (⟨7, 1, (18, 0, 0), ((-1, 6, 18), (18, 6,
    -1), (-6, 17, -6)), 0xd8, 0x1c350, 0,
    0x112d3b03128a46db8f3c12ce82b70e6335d0db⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2178 : MoveTable := (.leaf (⟨8, 5, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (18, 6, 1)), 0xe4, 0x210ea, 0, 0x1c46d83430ce9ac67c62dea17779d0212416f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2179 : MoveTable := (.node moves6Part2177 moves6Part2178)
/-- Generated certificate helper. -/
noncomputable def moves6Part2180 : MoveTable := (.node moves6Part2176 moves6Part2179)
/-- Generated certificate helper. -/
noncomputable def moves6Part2181 : MoveTable := (.leaf (⟨7, 1, (18, 0, 0), ((-1, -6, 18), (18, -6,
    -1), (-6, -17, -6)), 0x8d, 0x23151,
    0, 0x2482904ac0f4e4b0f0e3db68cc39adfa0dd0cb⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2182 : MoveTable := (.leaf (⟨8, 3, (1, 0, 0), ((1, 6, 18), (-6,
    -17, 6), (18, -6, 1)), 0xe4, 0xd423, 0, 0x15049d000ea78892456f76f73283adc5cb2f26⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2183 : MoveTable := (.node moves6Part2181 moves6Part2182)
/-- Generated certificate helper. -/
noncomputable def moves6Part2184 : MoveTable := (.leaf (⟨6, 5, (1, 0, 0), ((1, 18, -6), (6, -6,
    -17), (18, 1, 6)), 0xd8, 0xc615, 0,
    0x8e099a7b26839b2af8ab8bde850ecb202a317⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2185 : MoveTable := (.leaf (⟨5, 5, (18, 0, 0), ((-1, -18, -6), (-6, 6,
    -17), (-18, -1, 6)), 0x72, 0x21685, 0, 0x1c4304ed4d87464df55457cd6e02974192e117⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2186 : MoveTable := (.node moves6Part2184 moves6Part2185)
/-- Generated certificate helper. -/
noncomputable def moves6Part2187 : MoveTable := (.node moves6Part2183 moves6Part2186)
/-- Generated certificate helper. -/
noncomputable def moves6Part2188 : MoveTable := (.node moves6Part2180 moves6Part2187)
/-- Generated certificate helper. -/
noncomputable def moves6Part2189 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((-17, 6, 6), (6, -1,
    18), (-6, -18, 1)), 0x4e,
    0xbb10, 0, 0x2123bca26ac06e87891ec9645d51ae99874f34⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2190 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, 6,
    -6), (-6, -18, -1), (6, -1, -18)), 0x27, 0x108e9, 0,
    0x1ed928684c0810717dc8a86d1667be2ae66e36⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2191 : MoveTable := (.node moves6Part2189 moves6Part2190)
/-- Generated certificate helper. -/
noncomputable def moves6Part2192 : MoveTable := (.leaf (⟨0, 9, (10, 0, 0), ((-17, -6, 6),
    (6, 1, 18), (-6, 18, 1)), 0xe4, 0x19115, 0, 0x250019ab288ef2587be27a1662ba54517a4f2e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2193 : MoveTable := (.leaf (⟨10, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (6, 1, -18)), 0x72, 0x22ec, 0,
    0x1af205301a24aa1b225f41cabaf899f45b6e2c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2194 : MoveTable := (.node moves6Part2192 moves6Part2193)
/-- Generated certificate helper. -/
noncomputable def moves6Part2195 : MoveTable := (.node moves6Part2191 moves6Part2194)
/-- Generated certificate helper. -/
noncomputable def moves6Part2196 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15,
    10, 6), (10, -6, -15), (-6, 15, -10)), 0xe1, 0x1888d, 0,
    0x49a4cb6c87511ecf5591065399d6c1f895f80⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2197 : MoveTable := (.leaf (⟨7, 19, (5, 0, 0), ((-15, -6, 10), (-10,
    15, -6), (6, 10, 15)), 0x36, 0x18561, 0, 0x49c97548cc3659d0336c956b1eac3a1db825c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2198 : MoveTable := (.node moves6Part2196 moves6Part2197)
/-- Generated certificate helper. -/
noncomputable def moves6Part2199 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0), ((-15, 6, -10), (6,
    -10, -15), (10, 15, -6)), 0x39, 0xa12b, 0,
    0x6aa8212bd93ac9f0509168eb1b434df1e385b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2200 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, 10, 6), (-6,
    -15,
    10), (-10, -6, -15)), 0x2d, 0x11ac4, 0, 0x56e475d19f852d07b12e2db26eec2490f291⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2201 : MoveTable := (.node moves6Part2199 moves6Part2200)
/-- Generated certificate helper. -/
noncomputable def moves6Part2202 : MoveTable := (.node moves6Part2198 moves6Part2201)
/-- Generated certificate helper. -/
noncomputable def moves6Part2203 : MoveTable := (.node moves6Part2195 moves6Part2202)
/-- Generated certificate helper. -/
noncomputable def moves6Part2204 : MoveTable := (.node moves6Part2188 moves6Part2203)
/-- Generated certificate helper. -/
noncomputable def moves6Part2205 : MoveTable := (.leaf (⟨11, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15,
    -10)), 0x1e, 0x3a8c, 0, 0x122d47212da93419643d47b7e1b06754e05f92⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2206 : MoveTable := (.leaf (⟨9, 18, (5, 0, 0),
    ((-15, -6, -10), (6, 10, -15), (10, -15, -6)), 0x93, 0x11728, 0,
    0x1434eaf684aa05a024c17277c4d36d3acdb85c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2207 : MoveTable := (.node moves6Part2205 moves6Part2206)
/-- Generated certificate helper. -/
noncomputable def moves6Part2208 : MoveTable := (.leaf (⟨7, 19, (5, 0, 0), ((-15, 6, 10),
    (-10, -15, -6), (6, -10, 15)), 0x63, 0x3362, 0, 0x1220da33d5325254db40d678770e7a9ace0257⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2209 : MoveTable := (.leaf (⟨3, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (-10, 6, -15)), 0xd2, 0xa8c5, 0,
    0xa07e3461d5b9b8ac441d4b927b09bb6c8f281⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2210 : MoveTable := (.node moves6Part2208 moves6Part2209)
/-- Generated certificate helper. -/
noncomputable def moves6Part2211 : MoveTable := (.node moves6Part2207 moves6Part2210)
/-- Generated certificate helper. -/
noncomputable def moves6Part2212 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2214 : MoveTable := (.node moves6Part2212 moves6Part2213)
/-- Generated certificate helper. -/
noncomputable def moves6Part2215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2217 : MoveTable := (.node moves6Part2215 moves6Part2216)
/-- Generated certificate helper. -/
noncomputable def moves6Part2218 : MoveTable := (.node moves6Part2214 moves6Part2217)
/-- Generated certificate helper. -/
noncomputable def moves6Part2219 : MoveTable := (.node moves6Part2211 moves6Part2218)
/-- Generated certificate helper. -/
noncomputable def moves6Part2220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2221 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2222 : MoveTable := (.node moves6Part2220 moves6Part2221)
/-- Generated certificate helper. -/
noncomputable def moves6Part2223 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2224 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2225 : MoveTable := (.node moves6Part2223 moves6Part2224)
/-- Generated certificate helper. -/
noncomputable def moves6Part2226 : MoveTable := (.node moves6Part2222 moves6Part2225)
/-- Generated certificate helper. -/
noncomputable def moves6Part2227 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2229 : MoveTable := (.node moves6Part2227 moves6Part2228)
/-- Generated certificate helper. -/
noncomputable def moves6Part2230 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2232 : MoveTable := (.node moves6Part2230 moves6Part2231)
/-- Generated certificate helper. -/
noncomputable def moves6Part2233 : MoveTable := (.node moves6Part2229 moves6Part2232)
/-- Generated certificate helper. -/
noncomputable def moves6Part2234 : MoveTable := (.node moves6Part2226 moves6Part2233)
/-- Generated certificate helper. -/
noncomputable def moves6Part2235 : MoveTable := (.node moves6Part2219 moves6Part2234)
/-- Generated certificate helper. -/
noncomputable def moves6Part2236 : MoveTable := (.node moves6Part2204 moves6Part2235)
/-- Generated certificate helper. -/
noncomputable def moves6Part2237 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, 20, 0), (20,
    -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x60e2a589b37c0c74240193885, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2238 : MoveTable := (.leaf (⟨6, 1, (18, 0,
    0), ((21, 0, 20), (0, -29, 0), (20, 0, -21)), 0xc6, 0x25650, 0x3262c039706964324d474044f,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2239 : MoveTable := (.node moves6Part2237 moves6Part2238)
/-- Generated certificate helper. -/
noncomputable def moves6Part2240 : MoveTable := (.leaf (⟨2, 2, (11, 0, 0), ((-21, 0, 20), (0, -29,
    0), (20, 0, 21)), 0xc6,
    0x2c053, 0x9b5077aa411389180c0932d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2241 : MoveTable := (.leaf (⟨3, 0, (18, 0, 0), ((21, -20, 0), (20, 21,
    0), (0, 0, 29)), 0x4b, 0x25650, 0x5b4536446a31df02164e00509, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2242 : MoveTable := (.node moves6Part2240 moves6Part2241)
/-- Generated certificate helper. -/
noncomputable def moves6Part2243 : MoveTable := (.node moves6Part2239 moves6Part2242)
/-- Generated certificate helper. -/
noncomputable def moves6Part2244 : MoveTable := (.leaf (⟨7,
    10, (10, 0, 0), ((3, 24, 16), (-24, 11, -12), (16, 12, -21)), 0xc6, 0x1a14c,
    0x62c8f49461999aa80a408b8e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2245 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, 24, -16), (-24,
    11, 12),
    (-16, -12, -21)), 0x6c, 0xb0a5, 0x1048828b33b1711bc2e93526, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2246 : MoveTable := (.node moves6Part2244 moves6Part2245)
/-- Generated certificate helper. -/
noncomputable def moves6Part2247 : MoveTable := (.leaf (⟨10, 5, (19,
    0, 0), ((-3, -16, -24), (-24, -12, 11), (16, -21, 12)), 0x2d, 0x8ae2,
    0x128c443d83838298ca602aced, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2248 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, -16, 24), (-24,
    -12, -11),
    (-16, 21, 12)), 0xd2, 0x2959, 0x142692ace393d007342c51226, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2249 : MoveTable := (.node moves6Part2247 moves6Part2248)
/-- Generated certificate helper. -/
noncomputable def moves6Part2250 : MoveTable := (.node moves6Part2246 moves6Part2249)
/-- Generated certificate helper. -/
noncomputable def moves6Part2251 : MoveTable := (.node moves6Part2243 moves6Part2250)
/-- Generated certificate helper. -/
noncomputable def moves6Part2252 : MoveTable := (.leaf (⟨10, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0x431e3119440a60e3b4ab98232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2253 : MoveTable := (.leaf (⟨3, 4, (19, 0, 0), ((-3, 16, 24), (-24,
    12, -11),
    (-16, -21, 12)), 0x2d, 0x1035c, 0x29d6314e094024f899440b1cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2254 : MoveTable := (.node moves6Part2252 moves6Part2253)
/-- Generated certificate helper. -/
noncomputable def moves6Part2255 : MoveTable := (.leaf (⟨7, 10, (10,
    0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x48ca16116f6aa663a22e90202, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2256 : MoveTable := (.leaf (⟨4, 11, (10, 0, 0), ((3, -24, -16), (-24,
    -11, 12),
    (-16, 12, -21)), 0xc6, 0x19aa0, 0x81553008885c4ec49a4d0b86f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2257 : MoveTable := (.node moves6Part2255 moves6Part2256)
/-- Generated certificate helper. -/
noncomputable def moves6Part2258 : MoveTable := (.node moves6Part2254 moves6Part2257)
/-- Generated certificate helper. -/
noncomputable def moves6Part2259 : MoveTable := (.leaf (⟨3,
    15, (8, 0, 0), ((11, -24, -12), (-12, -16, 21), (24, 3, 16)), 0xb1, 0x466a,
    0x5898944c0723a515406f684a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2260 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, 24, -12), (-12,
    -16,
    -21), (24, 3, -16)), 0x1b, 0x23151, 0x40eb515e868e519a58433822, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2261 : MoveTable := (.node moves6Part2259 moves6Part2260)
/-- Generated certificate helper. -/
noncomputable def moves6Part2262 : MoveTable := (.leaf (⟨5, 13,
    (8, 0, 0), ((11, -12, -24), (-24, -16, -3), (12, -21, 16)), 0xb1, 0x2a644,
    0x6ac453a1323320f0cd4071223, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2263 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, 12, -24), (24,
    16, -3),
    (12, -21, -16)), 0xb1, 0xc615, 0x725062287199e0f6002b2c84d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2264 : MoveTable := (.node moves6Part2262 moves6Part2263)
/-- Generated certificate helper. -/
noncomputable def moves6Part2265 : MoveTable := (.node moves6Part2261 moves6Part2264)
/-- Generated certificate helper. -/
noncomputable def moves6Part2266 : MoveTable := (.node moves6Part2258 moves6Part2265)
/-- Generated certificate helper. -/
noncomputable def moves6Part2267 : MoveTable := (.node moves6Part2251 moves6Part2266)
/-- Generated certificate helper. -/
noncomputable def moves6Part2268 : MoveTable := (.leaf (⟨5, 13, (8, 0, 0), ((11, 12, -24), (-24,
    16, -3), (12, 21, 16)), 0x1b, 0x15843,
    0x3a5126896583ccc88dc450033, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2269 : MoveTable := (.leaf (⟨4, 12, (21, 0, 0), ((-11, -12, -24), (24,
    -16, -3),
    (12, 21, -16)), 0x1b, 0x21a13, 0x20d517212683e67134b20ad80, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2270 : MoveTable := (.node moves6Part2268 moves6Part2269)
/-- Generated certificate helper. -/
noncomputable def moves6Part2271 : MoveTable := (.leaf (⟨3, 15, (8,
    0, 0), ((11, 24, -12), (-12, 16, 21), (24, -3, 16)), 0x1b, 0x2046b,
    0x402675b0499448e299a11bd50, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2272 : MoveTable := (.leaf (⟨2, 16, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (24, -3, -16)), 0xb1, 0x1c350, 0x53ca801e0b945a3088ce61269, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2273 : MoveTable := (.node moves6Part2271 moves6Part2272)
/-- Generated certificate helper. -/
noncomputable def moves6Part2274 : MoveTable := (.node moves6Part2270 moves6Part2273)
/-- Generated certificate helper. -/
noncomputable def moves6Part2275 : MoveTable := (.leaf (⟨4, 23, (18, 0, 0), ((21, -16, -12), (-12,
    -24, 11), (16, 3, 24)), 0x2d, 0x282a3,
    0x70c48910c0544a764ded48570, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2276 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (-16, -3, 24)), 0x2d, 0x1c350, 0x3080d51491720237c2533ad89, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2277 : MoveTable := (.node moves6Part2275 moves6Part2276)
/-- Generated certificate helper. -/
noncomputable def moves6Part2278 : MoveTable := (.leaf (⟨11,
    21, (11, 0, 0), ((-21, 12, 16), (16, 24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x330a40c167501e28a6486ba63, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2279 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11, -24),
    (-16, -24, 3)), 0xc6, 0x284cc, 0x13903348042a8f14bd6c84c2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2280 : MoveTable := (.node moves6Part2278 moves6Part2279)
/-- Generated certificate helper. -/
noncomputable def moves6Part2281 : MoveTable := (.node moves6Part2277 moves6Part2280)
/-- Generated certificate helper. -/
noncomputable def moves6Part2282 : MoveTable := (.node moves6Part2274 moves6Part2281)
/-- Generated certificate helper. -/
noncomputable def moves6Part2283 : MoveTable := (.leaf (⟨11, 21, (11, 0, 0), ((-21, -12, 16), (16,
    -24, 3), (-12, -11, -24)), 0x9c, 0x22ac8,
    0xae07315847894098dae92229, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2284 : MoveTable := (.leaf (⟨9, 23, (11, 0, 0), ((-21, -12, -16), (12,
    11, -24),
    (-16, 24, 3)), 0x6c, 0x58ca, 0x30244121c33c4aa0b6135b12f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2285 : MoveTable := (.node moves6Part2283 moves6Part2284)
/-- Generated certificate helper. -/
noncomputable def moves6Part2286 : MoveTable := (.leaf (⟨4, 23, (18, 0,
    0), ((21, 16, -12), (-12, 24, 11), (16, -3, 24)), 0xd2, 0x56a1, 0x918807086829d515c1217b593,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2287 : MoveTable := (.leaf (⟨0, 25, (11, 0, 0), ((-21, -16, -12),
    (-12, 24, -11), (-16, 3, 24)), 0xd2,
    0x23151, 0x510b13004d08dc8624eb94df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2288 : MoveTable := (.node moves6Part2286 moves6Part2287)
/-- Generated certificate helper. -/
noncomputable def moves6Part2289 : MoveTable := (.node moves6Part2285 moves6Part2288)
/-- Generated certificate helper. -/
noncomputable def moves6Part2290 : MoveTable := (.leaf (⟨9, 28, (0, 13, 0), ((29,
    0, 0), (0, -20, 21), (0, 21, 20)), 0x4e, 0x2521a, 0x94e1101067118256290e6ad2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2291 : MoveTable := (.leaf (⟨9, 28, (0, 16, 0), ((29, 0, 0), (0, 20,
    21), (0, -21, 20)), 0xe4, 0x2c419,
    0xc8794271094464bdab4398a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2292 : MoveTable := (.node moves6Part2290 moves6Part2291)
/-- Generated certificate helper. -/
noncomputable def moves6Part2293 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2295 : MoveTable := (.node moves6Part2293 moves6Part2294)
/-- Generated certificate helper. -/
noncomputable def moves6Part2296 : MoveTable := (.node moves6Part2292 moves6Part2295)
/-- Generated certificate helper. -/
noncomputable def moves6Part2297 : MoveTable := (.node moves6Part2289 moves6Part2296)
/-- Generated certificate helper. -/
noncomputable def moves6Part2298 : MoveTable := (.node moves6Part2282 moves6Part2297)
/-- Generated certificate helper. -/
noncomputable def moves6Part2299 : MoveTable := (.node moves6Part2267 moves6Part2298)
/-- Generated certificate helper. -/
noncomputable def moves6Part2300 : MoveTable := (.node moves6Part2236 moves6Part2299)
/-- Generated certificate helper. -/
noncomputable def moves6Part2301 : MoveTable := (.node moves6Part2173 moves6Part2300)
/-- Generated certificate helper. -/
noncomputable def moves6Part2302 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1,
    -2, -2), (2, -1, 2), (-2, -2, 1)), 0, 0x1942c, 0x795030442b53a0994d84688c7,
    0x2db64e3c72ba805459bca9030d650e8f86bd24⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2303 : MoveTable := (.leaf (⟨4, 3, (1, 0, 0), ((1, -2, 2), (2, -1,
    -2), (2, 2, 1)), 0, 0x13305, 0x534011113092d0f638b31c4c7,
    0x357937b05bd3ca03019da3519c8ad8b26621c5⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2304 : MoveTable := (.node moves6Part2302 moves6Part2303)
/-- Generated certificate helper. -/
noncomputable def moves6Part2305 : MoveTable := (.leaf (⟨7, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2306 : MoveTable := (.leaf (⟨9, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2307 : MoveTable := (.node moves6Part2305 moves6Part2306)
/-- Generated certificate helper. -/
noncomputable def moves6Part2308 : MoveTable := (.node moves6Part2304 moves6Part2307)
/-- Generated certificate helper. -/
noncomputable def moves6Part2309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2310 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2311 : MoveTable := (.node moves6Part2309 moves6Part2310)
/-- Generated certificate helper. -/
noncomputable def moves6Part2312 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2313 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2314 : MoveTable := (.node moves6Part2312 moves6Part2313)
/-- Generated certificate helper. -/
noncomputable def moves6Part2315 : MoveTable := (.node moves6Part2311 moves6Part2314)
/-- Generated certificate helper. -/
noncomputable def moves6Part2316 : MoveTable := (.node moves6Part2308 moves6Part2315)
/-- Generated certificate helper. -/
noncomputable def moves6Part2317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2318 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2319 : MoveTable := (.node moves6Part2317 moves6Part2318)
/-- Generated certificate helper. -/
noncomputable def moves6Part2320 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2321 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2322 : MoveTable := (.node moves6Part2320 moves6Part2321)
/-- Generated certificate helper. -/
noncomputable def moves6Part2323 : MoveTable := (.node moves6Part2319 moves6Part2322)
/-- Generated certificate helper. -/
noncomputable def moves6Part2324 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2326 : MoveTable := (.node moves6Part2324 moves6Part2325)
/-- Generated certificate helper. -/
noncomputable def moves6Part2327 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2329 : MoveTable := (.node moves6Part2327 moves6Part2328)
/-- Generated certificate helper. -/
noncomputable def moves6Part2330 : MoveTable := (.node moves6Part2326 moves6Part2329)
/-- Generated certificate helper. -/
noncomputable def moves6Part2331 : MoveTable := (.node moves6Part2323 moves6Part2330)
/-- Generated certificate helper. -/
noncomputable def moves6Part2332 : MoveTable := (.node moves6Part2316 moves6Part2331)
/-- Generated certificate helper. -/
noncomputable def moves6Part2333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2334 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2335 : MoveTable := (.node moves6Part2333 moves6Part2334)
/-- Generated certificate helper. -/
noncomputable def moves6Part2336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2337 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2338 : MoveTable := (.node moves6Part2336 moves6Part2337)
/-- Generated certificate helper. -/
noncomputable def moves6Part2339 : MoveTable := (.node moves6Part2335 moves6Part2338)
/-- Generated certificate helper. -/
noncomputable def moves6Part2340 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2342 : MoveTable := (.node moves6Part2340 moves6Part2341)
/-- Generated certificate helper. -/
noncomputable def moves6Part2343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2345 : MoveTable := (.node moves6Part2343 moves6Part2344)
/-- Generated certificate helper. -/
noncomputable def moves6Part2346 : MoveTable := (.node moves6Part2342 moves6Part2345)
/-- Generated certificate helper. -/
noncomputable def moves6Part2347 : MoveTable := (.node moves6Part2339 moves6Part2346)
/-- Generated certificate helper. -/
noncomputable def moves6Part2348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2349 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2350 : MoveTable := (.node moves6Part2348 moves6Part2349)
/-- Generated certificate helper. -/
noncomputable def moves6Part2351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2352 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2353 : MoveTable := (.node moves6Part2351 moves6Part2352)
/-- Generated certificate helper. -/
noncomputable def moves6Part2354 : MoveTable := (.node moves6Part2350 moves6Part2353)
/-- Generated certificate helper. -/
noncomputable def moves6Part2355 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2356 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2357 : MoveTable := (.node moves6Part2355 moves6Part2356)
/-- Generated certificate helper. -/
noncomputable def moves6Part2358 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2360 : MoveTable := (.node moves6Part2358 moves6Part2359)
/-- Generated certificate helper. -/
noncomputable def moves6Part2361 : MoveTable := (.node moves6Part2357 moves6Part2360)
/-- Generated certificate helper. -/
noncomputable def moves6Part2362 : MoveTable := (.node moves6Part2354 moves6Part2361)
/-- Generated certificate helper. -/
noncomputable def moves6Part2363 : MoveTable := (.node moves6Part2347 moves6Part2362)
/-- Generated certificate helper. -/
noncomputable def moves6Part2364 : MoveTable := (.node moves6Part2332 moves6Part2363)
/-- Generated certificate helper. -/
noncomputable def moves6Part2365 : MoveTable := (.leaf (⟨3, 2, (2, 0, 0), ((3, 4, 0), (0,
    0, 5), (-4, 3, 0)), 0x87, 0, 0x40c24114ea6c8c08b9697cd90,
    0x106b63373a7549320e51060ef26d596bb145e1⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2366 : MoveTable := (.leaf (⟨9, 1, (2, 0, 0), ((3, 0, 4), (0, 5, 0),
    (4, 0, -3)), 0xc6, 0, 0x20d66124a089dc1541b393d0c, 0xe9c1afbcd6c88ae63681e592b94ee9848044e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2367 : MoveTable := (.node moves6Part2365 moves6Part2366)
/-- Generated certificate helper. -/
noncomputable def moves6Part2368 : MoveTable := (.leaf (⟨6, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0,
    0x22026281271c04f92e2c6cdca, 0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2369 : MoveTable := (.leaf (⟨10, 1, (3, 0,
    0), ((-3, 4, 0), (0, 0, 5), (-4, -3, 0)), 0x87, 0, 0x280495988309dd17cd9042a4d,
    0x127aed06b633700cab7c5b3d508a64bbc13a01⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2370 : MoveTable := (.node moves6Part2368 moves6Part2369)
/-- Generated certificate helper. -/
noncomputable def moves6Part2371 : MoveTable := (.node moves6Part2367 moves6Part2370)
/-- Generated certificate helper. -/
noncomputable def moves6Part2372 : MoveTable := (.leaf (⟨8, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x180e452d0973d8d894d098452,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2373 : MoveTable := (.leaf (⟨9, 5, (0, 3, 0), ((5, 0, 0), (0, -3, 4),
    (0, 4, 3)), 0x27, 0, 0x5a548118259c6501b9803bda4, 0x39d0a08302ce22b6264ba4ab31faac279c5377⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2374 : MoveTable := (.node moves6Part2372 moves6Part2373)
/-- Generated certificate helper. -/
noncomputable def moves6Part2375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2376 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2377 : MoveTable := (.node moves6Part2375 moves6Part2376)
/-- Generated certificate helper. -/
noncomputable def moves6Part2378 : MoveTable := (.node moves6Part2374 moves6Part2377)
/-- Generated certificate helper. -/
noncomputable def moves6Part2379 : MoveTable := (.node moves6Part2371 moves6Part2378)
/-- Generated certificate helper. -/
noncomputable def moves6Part2380 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2382 : MoveTable := (.node moves6Part2380 moves6Part2381)
/-- Generated certificate helper. -/
noncomputable def moves6Part2383 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2384 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2385 : MoveTable := (.node moves6Part2383 moves6Part2384)
/-- Generated certificate helper. -/
noncomputable def moves6Part2386 : MoveTable := (.node moves6Part2382 moves6Part2385)
/-- Generated certificate helper. -/
noncomputable def moves6Part2387 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2389 : MoveTable := (.node moves6Part2387 moves6Part2388)
/-- Generated certificate helper. -/
noncomputable def moves6Part2390 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2391 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2392 : MoveTable := (.node moves6Part2390 moves6Part2391)
/-- Generated certificate helper. -/
noncomputable def moves6Part2393 : MoveTable := (.node moves6Part2389 moves6Part2392)
/-- Generated certificate helper. -/
noncomputable def moves6Part2394 : MoveTable := (.node moves6Part2386 moves6Part2393)
/-- Generated certificate helper. -/
noncomputable def moves6Part2395 : MoveTable := (.node moves6Part2379 moves6Part2394)
/-- Generated certificate helper. -/
noncomputable def moves6Part2396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2397 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2398 : MoveTable := (.node moves6Part2396 moves6Part2397)
/-- Generated certificate helper. -/
noncomputable def moves6Part2399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2400 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2401 : MoveTable := (.node moves6Part2399 moves6Part2400)
/-- Generated certificate helper. -/
noncomputable def moves6Part2402 : MoveTable := (.node moves6Part2398 moves6Part2401)
/-- Generated certificate helper. -/
noncomputable def moves6Part2403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2404 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2405 : MoveTable := (.node moves6Part2403 moves6Part2404)
/-- Generated certificate helper. -/
noncomputable def moves6Part2406 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2408 : MoveTable := (.node moves6Part2406 moves6Part2407)
/-- Generated certificate helper. -/
noncomputable def moves6Part2409 : MoveTable := (.node moves6Part2405 moves6Part2408)
/-- Generated certificate helper. -/
noncomputable def moves6Part2410 : MoveTable := (.node moves6Part2402 moves6Part2409)
/-- Generated certificate helper. -/
noncomputable def moves6Part2411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2412 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2413 : MoveTable := (.node moves6Part2411 moves6Part2412)
/-- Generated certificate helper. -/
noncomputable def moves6Part2414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2415 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2416 : MoveTable := (.node moves6Part2414 moves6Part2415)
/-- Generated certificate helper. -/
noncomputable def moves6Part2417 : MoveTable := (.node moves6Part2413 moves6Part2416)
/-- Generated certificate helper. -/
noncomputable def moves6Part2418 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2420 : MoveTable := (.node moves6Part2418 moves6Part2419)
/-- Generated certificate helper. -/
noncomputable def moves6Part2421 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2422 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2423 : MoveTable := (.node moves6Part2421 moves6Part2422)
/-- Generated certificate helper. -/
noncomputable def moves6Part2424 : MoveTable := (.node moves6Part2420 moves6Part2423)
/-- Generated certificate helper. -/
noncomputable def moves6Part2425 : MoveTable := (.node moves6Part2417 moves6Part2424)
/-- Generated certificate helper. -/
noncomputable def moves6Part2426 : MoveTable := (.node moves6Part2410 moves6Part2425)
/-- Generated certificate helper. -/
noncomputable def moves6Part2427 : MoveTable := (.node moves6Part2395 moves6Part2426)
/-- Generated certificate helper. -/
noncomputable def moves6Part2428 : MoveTable := (.node moves6Part2364 moves6Part2427)
/-- Generated certificate helper. -/
noncomputable def moves6Part2429 : MoveTable := (.leaf (⟨10, 1, (1, 0, 0), ((1, -18, -6), (-18, 1,
    -6), (6, 6, -17)),
    0xe4, 0x23a42, 0, 0x248c0b457106ae1da9b31f0a87b104ef9a2f66⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2430 : MoveTable := (.leaf (⟨7, 5, (18, 0, 0), ((-1,
    18, -6), (-6, -6, -17), (-18, 1, 6)), 0x27, 0xca83, 0,
    0x8e1d1363b4c15f1517d5930665d80b5bbe105⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2431 : MoveTable := (.node moves6Part2429 moves6Part2430)
/-- Generated certificate helper. -/
noncomputable def moves6Part2432 : MoveTable := (.leaf (⟨4, 2, (18, 0, 0), ((-1, 6, 18),
    (6, -17, 6), (18, 6, -1)), 0x4e, 0x14741, 0, 0x171ccb62024c876b8c24cb0e86d41d5af3e157⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2433 : MoveTable := (.leaf (⟨9, 7, (18, 0, 0), ((-1, 6, -18), (-18,
    -6, -1), (-6, 17, 6)), 0xd8, 0x282a3, 0,
    0x186850162094bc4e3d726471f33bb85af2a355⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2434 : MoveTable := (.node moves6Part2432 moves6Part2433)
/-- Generated certificate helper. -/
noncomputable def moves6Part2435 : MoveTable := (.node moves6Part2431 moves6Part2434)
/-- Generated certificate helper. -/
noncomputable def moves6Part2436 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, 6,
    -18), (-18, 6, 1), (-6, -17, -6)), 0xd8, 0x2b10a, 0,
    0x2692142bc8f6f434d1eb99784858a5b80d54ea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2437 : MoveTable := (.leaf (⟨7, 7, (1, 0, 0), ((1, 6, 18), (18, -6,
    1), (6, 17, -6)), 0x8d, 0x56a1, 0, 0xcc52c8205a1491dc98f7136bee1cec7caa345⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2438 : MoveTable := (.node moves6Part2436 moves6Part2437)
/-- Generated certificate helper. -/
noncomputable def moves6Part2439 : MoveTable := (.leaf (⟨9, 6, (1, 0, 0), ((1, 18, -6), (18, 1,
    6), (-6, 6, 17)), 0xb1, 0x429d, 0,
    0xed0162baaae183f3391b88c586cebb424929b⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2440 : MoveTable := (.leaf (⟨9, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x20a405333e01a9363b23cbda55c2670775d8d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2441 : MoveTable := (.node moves6Part2439 moves6Part2440)
/-- Generated certificate helper. -/
noncomputable def moves6Part2442 : MoveTable := (.node moves6Part2438 moves6Part2441)
/-- Generated certificate helper. -/
noncomputable def moves6Part2443 : MoveTable := (.node moves6Part2435 moves6Part2442)
/-- Generated certificate helper. -/
noncomputable def moves6Part2444 : MoveTable := (.leaf (⟨5, 9, (10, 0, 0), ((-17, 6, 6), (6, 18,
    -1), (-6, 1, -18)), 0x72,
    0x19942, 0, 0x2502b4e07984be0fa40d93b5550cbe23a9ba99⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2445 : MoveTable := (.leaf (⟨2, 8, (9, 0, 0), ((17, -6,
    6), (-6, -18, -1), (-6, 1, 18)), 0x8d, 0x13a21, 0,
    0x233610063b9411f4bcb8b48a2da9cdb70955f8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2446 : MoveTable := (.node moves6Part2444 moves6Part2445)
/-- Generated certificate helper. -/
noncomputable def moves6Part2447 : MoveTable := (.leaf (⟨10, 8, (9, 0, 0), ((17, 6, -6),
    (-6, -1, -18), (-6, 18, 1)), 0xb1, 0x1a14c, 0, 0x27101d8a204ce2dc7aea3826e69b5c136acb0f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2448 : MoveTable := (.leaf (⟨6, 10, (10, 0, 0), ((-17, -6, -6), (-6,
    -1, 18), (6, -18, 1)), 0x4e, 0x10665, 0,
    0x1ed48c920aa08cae803705dbceba71707dd991⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2449 : MoveTable := (.node moves6Part2447 moves6Part2448)
/-- Generated certificate helper. -/
noncomputable def moves6Part2450 : MoveTable := (.node moves6Part2446 moves6Part2449)
/-- Generated certificate helper. -/
noncomputable def moves6Part2451 : MoveTable := (.leaf (⟨5, 16, (14, 0, 0), ((15,
    10, 6), (-10, 6, 15), (6, -15, 10)), 0x1e, 0x3855, 0,
    0x26db159b0aae0511a22ce92c67d93e176e383⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2452 : MoveTable := (.leaf (⟨7, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15), (-10, 15, -6)), 0x6c, 0xa760, 0, 0x6ad26d79401542c812e0f98be66a359dd89dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2453 : MoveTable := (.node moves6Part2451 moves6Part2452)
/-- Generated certificate helper. -/
noncomputable def moves6Part2454 : MoveTable := (.leaf (⟨3, 14, (14, 0, 0), ((15, -6, 10), (-6,
    10, 15), (10, 15, -6)), 0x6c, 0x11163, 0,
    0x6ba0233b5d1bc1b2411549e35953c9d0ebc3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2455 : MoveTable := (.leaf (⟨4, 17, (14, 0, 0), ((15, -10, -6), (6,
    15,
    -10), (10, 6, 15)), 0x2d, 0x11ac4, 0, 0x56e475d19f852d07b12e2db26eec2490f291⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2456 : MoveTable := (.node moves6Part2454 moves6Part2455)
/-- Generated certificate helper. -/
noncomputable def moves6Part2457 : MoveTable := (.node moves6Part2453 moves6Part2456)
/-- Generated certificate helper. -/
noncomputable def moves6Part2458 : MoveTable := (.node moves6Part2450 moves6Part2457)
/-- Generated certificate helper. -/
noncomputable def moves6Part2459 : MoveTable := (.node moves6Part2443 moves6Part2458)
/-- Generated certificate helper. -/
noncomputable def moves6Part2460 : MoveTable := (.leaf (⟨10, 19, (14, 0, 0), ((15, -10, 6), (10,
    6, -15), (-6, -15,
    -10)), 0x1e, 0x3a8c, 0, 0x122d47212da93419643d47b7e1b06754e05f92⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2461 : MoveTable := (.leaf (⟨7, 16, (5, 0, 0),
    ((-15, -6, -10), (10, -15, -6), (-6, -10, 15)), 0x36, 0x1832a, 0,
    0xc155b7563b2241007a274b9c8b08dfafc347c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2462 : MoveTable := (.node moves6Part2460 moves6Part2461)
/-- Generated certificate helper. -/
noncomputable def moves6Part2463 : MoveTable := (.leaf (⟨8, 14, (5, 0, 0), ((-15, 6, 10),
    (6, -10, 15), (-10, -15, -6)), 0x93, 0xa12b, 0, 0x16305271bdb68360992892a6f2ac91e0ee85fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2464 : MoveTable := (.leaf (⟨2, 17, (5, 0, 0), ((-15, -10, 6), (-6,
    15, 10), (-10, 6, -15)), 0xd2, 0xa8c5, 0,
    0xa07e3461d5b9b8ac441d4b927b09bb6c8f281⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2465 : MoveTable := (.node moves6Part2463 moves6Part2464)
/-- Generated certificate helper. -/
noncomputable def moves6Part2466 : MoveTable := (.node moves6Part2462 moves6Part2465)
/-- Generated certificate helper. -/
noncomputable def moves6Part2467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2469 : MoveTable := (.node moves6Part2467 moves6Part2468)
/-- Generated certificate helper. -/
noncomputable def moves6Part2470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2472 : MoveTable := (.node moves6Part2470 moves6Part2471)
/-- Generated certificate helper. -/
noncomputable def moves6Part2473 : MoveTable := (.node moves6Part2469 moves6Part2472)
/-- Generated certificate helper. -/
noncomputable def moves6Part2474 : MoveTable := (.node moves6Part2466 moves6Part2473)
/-- Generated certificate helper. -/
noncomputable def moves6Part2475 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2476 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2477 : MoveTable := (.node moves6Part2475 moves6Part2476)
/-- Generated certificate helper. -/
noncomputable def moves6Part2478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2479 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2480 : MoveTable := (.node moves6Part2478 moves6Part2479)
/-- Generated certificate helper. -/
noncomputable def moves6Part2481 : MoveTable := (.node moves6Part2477 moves6Part2480)
/-- Generated certificate helper. -/
noncomputable def moves6Part2482 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2484 : MoveTable := (.node moves6Part2482 moves6Part2483)
/-- Generated certificate helper. -/
noncomputable def moves6Part2485 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2487 : MoveTable := (.node moves6Part2485 moves6Part2486)
/-- Generated certificate helper. -/
noncomputable def moves6Part2488 : MoveTable := (.node moves6Part2484 moves6Part2487)
/-- Generated certificate helper. -/
noncomputable def moves6Part2489 : MoveTable := (.node moves6Part2481 moves6Part2488)
/-- Generated certificate helper. -/
noncomputable def moves6Part2490 : MoveTable := (.node moves6Part2474 moves6Part2489)
/-- Generated certificate helper. -/
noncomputable def moves6Part2491 : MoveTable := (.node moves6Part2459 moves6Part2490)
/-- Generated certificate helper. -/
noncomputable def moves6Part2492 : MoveTable := (.leaf (⟨9, 0, (11, 0, 0), ((-21, -20, 0), (-20,
    21, 0), (0, 0, 29)), 0xe1, 0x2508b, 0x989ab50e2c83ce64a020748a4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2493 : MoveTable := (.leaf (⟨4, 2, (18, 0,
    0), ((21, 0, 20), (0, 29, 0), (-20, 0, 21)), 0x39, 0x2508b, 0xaa4f3b51370a241c120598ac, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2494 : MoveTable := (.node moves6Part2492 moves6Part2493)
/-- Generated certificate helper. -/
noncomputable def moves6Part2495 : MoveTable := (.leaf (⟨0, 2, (18, 0, 0), ((21, 0, -20), (0, 29,
    0), (-20, 0, -21)), 0xc6, 0x2c053,
    0x9b5077aa411389180c0932d85, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2496 : MoveTable := (.leaf (⟨10, 2, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29), (20,
    21, 0)), 0x78, 0x2c2c2, 0x44ced93c2a20a2e3019028d69, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2497 : MoveTable := (.node moves6Part2495 moves6Part2496)
/-- Generated certificate helper. -/
noncomputable def moves6Part2498 : MoveTable := (.node moves6Part2494 moves6Part2497)
/-- Generated certificate helper. -/
noncomputable def moves6Part2499 : MoveTable := (.leaf (⟨11, 8, (10,
    0, 0), ((3, 24, 16), (-16, -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0x920d1480236926a71d857c04b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2500 : MoveTable := (.leaf (⟨3, 7, (19, 0, 0), ((-3, -24, 16), (-16,
    -12, -21),
    (24, -11, -12)), 0x36, 0x1a225, 0x21cca92c311b9300344f9b105, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2501 : MoveTable := (.node moves6Part2499 moves6Part2500)
/-- Generated certificate helper. -/
noncomputable def moves6Part2502 : MoveTable := (.leaf (⟨7, 9, (10,
    0, 0), ((3, 16, 24), (-16, 21, -12), (-24, -12, 11)), 0x4b, 0x2a63,
    0xa0404b9a78b0ab9c2433288f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2503 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((3, 16, -24), (-16,
    21, 12),
    (-24, -12, -11)), 0x1e, 0x10b0b, 0x3b9a9020416456584c72519e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2504 : MoveTable := (.node moves6Part2502 moves6Part2503)
/-- Generated certificate helper. -/
noncomputable def moves6Part2505 : MoveTable := (.node moves6Part2501 moves6Part2504)
/-- Generated certificate helper. -/
noncomputable def moves6Part2506 : MoveTable := (.node moves6Part2498 moves6Part2505)
/-- Generated certificate helper. -/
noncomputable def moves6Part2507 : MoveTable := (.leaf (⟨0, 4, (10, 0, 0), ((3, -16, 24), (24,
    -12, -11), (16, 21, 12)), 0x87, 0x22ec,
    0x4ce0219d65021f23448a605ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2508 : MoveTable := (.leaf (⟨4, 4, (10, 0, 0), ((3, -16, -24), (24,
    -12, 11),
    (16, 21, -12)), 0x2d, 0x1035c, 0x29d6314e094024f899440b1cd, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2509 : MoveTable := (.node moves6Part2507 moves6Part2508)
/-- Generated certificate helper. -/
noncomputable def moves6Part2510 : MoveTable := (.leaf (⟨11, 9, (19,
    0, 0), ((-3, 24, -16), (16, -12, -21), (24, 11, 12)), 0x36, 0x2959,
    0x4002271d2d62e251aa0f99246, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2511 : MoveTable := (.leaf (⟨1, 6, (10, 0, 0), ((3, -24, -16), (16,
    -12, 21),
    (24, 11, -12)), 0x36, 0xb82a, 0x7014d29ccb43c52491931c031, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2512 : MoveTable := (.node moves6Part2510 moves6Part2511)
/-- Generated certificate helper. -/
noncomputable def moves6Part2513 : MoveTable := (.node moves6Part2509 moves6Part2512)
/-- Generated certificate helper. -/
noncomputable def moves6Part2514 : MoveTable := (.leaf (⟨2,
    17, (8, 0, 0), ((11, -24, -12), (12, 16, -21), (24, 3, 16)), 0x1b, 0x1d062,
    0x4920b53cc1145ae430b391c60, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2515 : MoveTable := (.leaf (⟨0, 15, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21),
    (-24, -3, 16)), 0xe4, 0x2074a, 0x3cc084898b71232829e30b4c5, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2516 : MoveTable := (.node moves6Part2514 moves6Part2515)
/-- Generated certificate helper. -/
noncomputable def moves6Part2517 : MoveTable := (.leaf (⟨9, 14, (8,
    0, 0), ((11, -12, -24), (-12, 21, -16), (-24, -16, -3)), 0xd8, 0x284cc,
    0x624c11a9132ba4d1456479e00, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2518 : MoveTable := (.leaf (⟨4, 19, (8, 0, 0), ((11, -12, 24), (24,
    16, -3),
    (12, -21, -16)), 0x4e, 0x140cd, 0x6a9611a4928026c79cc8144ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2519 : MoveTable := (.node moves6Part2517 moves6Part2518)
/-- Generated certificate helper. -/
noncomputable def moves6Part2520 : MoveTable := (.node moves6Part2516 moves6Part2519)
/-- Generated certificate helper. -/
noncomputable def moves6Part2521 : MoveTable := (.node moves6Part2513 moves6Part2520)
/-- Generated certificate helper. -/
noncomputable def moves6Part2522 : MoveTable := (.node moves6Part2506 moves6Part2521)
/-- Generated certificate helper. -/
noncomputable def moves6Part2523 : MoveTable := (.leaf (⟨5, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (12, 21, 16)), 0xe4,
    0xd898, 0x2971715029b02f911a349cd0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2524 : MoveTable := (.leaf (⟨9, 17, (21, 0, 0), ((-11, -12, -24),
    (-12,
    -21, 16), (-24, 16, 3)), 0xd8, 0x2b881, 0x3054f82d24745a23cc0c1a245, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2525 : MoveTable := (.node moves6Part2523 moves6Part2524)
/-- Generated certificate helper. -/
noncomputable def moves6Part2526 : MoveTable := (.leaf (⟨0,
    19, (21, 0, 0), ((-11, -24, 12), (-24, 3, -16), (-12, 16, 21)), 0x72, 0x22629,
    0x48e445342b84c0c309e53b911, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2527 : MoveTable := (.leaf (⟨3, 16, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (24, -3, -16)), 0xb1, 0x1c350, 0x53ca801e0b945a3088ce61269, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2528 : MoveTable := (.node moves6Part2526 moves6Part2527)
/-- Generated certificate helper. -/
noncomputable def moves6Part2529 : MoveTable := (.node moves6Part2525 moves6Part2528)
/-- Generated certificate helper. -/
noncomputable def moves6Part2530 : MoveTable := (.leaf (⟨1, 23, (11, 0, 0), ((-21, 16, 12), (12,
    24, -11), (-16, -3, -24)), 0x2d, 0x282a3,
    0x70c48910c0544a764ded48570, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2531 : MoveTable := (.leaf (⟨3, 26, (11, 0, 0), ((-21, 16, -12), (-16,
    -3, 24),
    (12, 24, 11)), 0x4b, 0xc15a, 0x1046f41813624a774612229ab, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2532 : MoveTable := (.node moves6Part2530 moves6Part2531)
/-- Generated certificate helper. -/
noncomputable def moves6Part2533 : MoveTable := (.leaf (⟨3, 23, (18, 0,
    0), ((21, -12, -16), (-12, 11, -24), (16, 24, 3)), 0x39, 0x545c, 0x248061b902516277a58b9c1a1,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2534 : MoveTable := (.leaf (⟨8, 23, (11, 0, 0), ((-21, 12, -16), (12,
    -11, -24), (-16, -24, 3)), 0xc6,
    0x284cc, 0x13903348042a8f14bd6c84c2d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2535 : MoveTable := (.node moves6Part2533 moves6Part2534)
/-- Generated certificate helper. -/
noncomputable def moves6Part2536 : MoveTable := (.node moves6Part2532 moves6Part2535)
/-- Generated certificate helper. -/
noncomputable def moves6Part2537 : MoveTable := (.node moves6Part2529 moves6Part2536)
/-- Generated certificate helper. -/
noncomputable def moves6Part2538 : MoveTable := (.leaf (⟨10, 24, (11, 0,
    0), ((-21, -12, 16), (-12, -11, -24), (16, -24, 3)), 0x6c, 0x2b881,
    0x22da519e219012271a137a18a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2539 : MoveTable := (.leaf (⟨2, 22, (18, 0, 0), ((21, 12, 16), (-12,
    -11, 24),
    (-16, 24, 3)), 0x39, 0x4ad1, 0x385c51a6423348b045ec54d10, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2540 : MoveTable := (.node moves6Part2538 moves6Part2539)
/-- Generated certificate helper. -/
noncomputable def moves6Part2541 : MoveTable := (.leaf (⟨7, 27, (18, 0,
    0), ((21, 16, -12), (16, -3, 24), (12, -24, -11)), 0xb4, 0x152e0, 0x80803604e9311135456573db2,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2542 : MoveTable := (.leaf (⟨5, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24, 11), (16, -3, -24)), 0xd2, 0x23151,
    0x510b13004d08dc8624eb94df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2543 : MoveTable := (.node moves6Part2541 moves6Part2542)
/-- Generated certificate helper. -/
noncomputable def moves6Part2544 : MoveTable := (.node moves6Part2540 moves6Part2543)
/-- Generated certificate helper. -/
noncomputable def moves6Part2545 : MoveTable := (.leaf (⟨8, 29, (0, 16, 0), ((29, 0, 0), (0,
    20, -21), (0, 21, 20)), 0xe4, 0x2c2c2, 0x6bd8e308a1200e38215192573, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2546 : MoveTable := (.leaf (⟨9, 29, (0,
    16, 0), ((29, 0, 0), (0, 20, 21), (0, 21, -20)), 0xb1, 0x2521a, 0x88a673d8d010674422a4ca6b,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2547 : MoveTable := (.node moves6Part2545 moves6Part2546)
/-- Generated certificate helper. -/
noncomputable def moves6Part2548 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2549 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2550 : MoveTable := (.node moves6Part2548 moves6Part2549)
/-- Generated certificate helper. -/
noncomputable def moves6Part2551 : MoveTable := (.node moves6Part2547 moves6Part2550)
/-- Generated certificate helper. -/
noncomputable def moves6Part2552 : MoveTable := (.node moves6Part2544 moves6Part2551)
/-- Generated certificate helper. -/
noncomputable def moves6Part2553 : MoveTable := (.node moves6Part2537 moves6Part2552)
/-- Generated certificate helper. -/
noncomputable def moves6Part2554 : MoveTable := (.node moves6Part2522 moves6Part2553)
/-- Generated certificate helper. -/
noncomputable def moves6Part2555 : MoveTable := (.node moves6Part2491 moves6Part2554)
/-- Generated certificate helper. -/
noncomputable def moves6Part2556 : MoveTable := (.node moves6Part2428 moves6Part2555)
/-- Generated certificate helper. -/
noncomputable def moves6Part2557 : MoveTable := (.node moves6Part2301 moves6Part2556)
/-- Generated certificate helper. -/
noncomputable def moves6Part2558 : MoveTable := (.leaf (⟨7, 1, (2, 0, 0), ((-1, 2, 2), (2, 2, -1),
    (-2, 1, -2)), 0, 0x10665, 0x91d061308b4cdaa7ba2180065,
    0x2997467d61f850e07bd3ecd2092805d5584966⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2559 : MoveTable := (.leaf (⟨0, 2, (2, 0, 0), ((-1, 2, -2), (-2, -2,
    -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2560 : MoveTable := (.node moves6Part2558 moves6Part2559)
/-- Generated certificate helper. -/
noncomputable def moves6Part2561 : MoveTable := (.leaf (⟨8, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2562 : MoveTable := (.leaf (⟨2, 3, (2, 0, 0), ((-1, -2, -2), (-2, 2,
    -1), (-2, -1, 2)), 0, 0x13948, 0x282d48a04449eb194cc3ba33,
    0x3575f532e35f09e234a82c1d932331c4a4158e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2563 : MoveTable := (.node moves6Part2561 moves6Part2562)
/-- Generated certificate helper. -/
noncomputable def moves6Part2564 : MoveTable := (.node moves6Part2560 moves6Part2563)
/-- Generated certificate helper. -/
noncomputable def moves6Part2565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2566 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2567 : MoveTable := (.node moves6Part2565 moves6Part2566)
/-- Generated certificate helper. -/
noncomputable def moves6Part2568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2570 : MoveTable := (.node moves6Part2568 moves6Part2569)
/-- Generated certificate helper. -/
noncomputable def moves6Part2571 : MoveTable := (.node moves6Part2567 moves6Part2570)
/-- Generated certificate helper. -/
noncomputable def moves6Part2572 : MoveTable := (.node moves6Part2564 moves6Part2571)
/-- Generated certificate helper. -/
noncomputable def moves6Part2573 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2574 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2575 : MoveTable := (.node moves6Part2573 moves6Part2574)
/-- Generated certificate helper. -/
noncomputable def moves6Part2576 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2577 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2578 : MoveTable := (.node moves6Part2576 moves6Part2577)
/-- Generated certificate helper. -/
noncomputable def moves6Part2579 : MoveTable := (.node moves6Part2575 moves6Part2578)
/-- Generated certificate helper. -/
noncomputable def moves6Part2580 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2582 : MoveTable := (.node moves6Part2580 moves6Part2581)
/-- Generated certificate helper. -/
noncomputable def moves6Part2583 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2585 : MoveTable := (.node moves6Part2583 moves6Part2584)
/-- Generated certificate helper. -/
noncomputable def moves6Part2586 : MoveTable := (.node moves6Part2582 moves6Part2585)
/-- Generated certificate helper. -/
noncomputable def moves6Part2587 : MoveTable := (.node moves6Part2579 moves6Part2586)
/-- Generated certificate helper. -/
noncomputable def moves6Part2588 : MoveTable := (.node moves6Part2572 moves6Part2587)
/-- Generated certificate helper. -/
noncomputable def moves6Part2589 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2590 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2591 : MoveTable := (.node moves6Part2589 moves6Part2590)
/-- Generated certificate helper. -/
noncomputable def moves6Part2592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2593 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2594 : MoveTable := (.node moves6Part2592 moves6Part2593)
/-- Generated certificate helper. -/
noncomputable def moves6Part2595 : MoveTable := (.node moves6Part2591 moves6Part2594)
/-- Generated certificate helper. -/
noncomputable def moves6Part2596 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2598 : MoveTable := (.node moves6Part2596 moves6Part2597)
/-- Generated certificate helper. -/
noncomputable def moves6Part2599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2601 : MoveTable := (.node moves6Part2599 moves6Part2600)
/-- Generated certificate helper. -/
noncomputable def moves6Part2602 : MoveTable := (.node moves6Part2598 moves6Part2601)
/-- Generated certificate helper. -/
noncomputable def moves6Part2603 : MoveTable := (.node moves6Part2595 moves6Part2602)
/-- Generated certificate helper. -/
noncomputable def moves6Part2604 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2605 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2606 : MoveTable := (.node moves6Part2604 moves6Part2605)
/-- Generated certificate helper. -/
noncomputable def moves6Part2607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2608 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2609 : MoveTable := (.node moves6Part2607 moves6Part2608)
/-- Generated certificate helper. -/
noncomputable def moves6Part2610 : MoveTable := (.node moves6Part2606 moves6Part2609)
/-- Generated certificate helper. -/
noncomputable def moves6Part2611 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2613 : MoveTable := (.node moves6Part2611 moves6Part2612)
/-- Generated certificate helper. -/
noncomputable def moves6Part2614 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2616 : MoveTable := (.node moves6Part2614 moves6Part2615)
/-- Generated certificate helper. -/
noncomputable def moves6Part2617 : MoveTable := (.node moves6Part2613 moves6Part2616)
/-- Generated certificate helper. -/
noncomputable def moves6Part2618 : MoveTable := (.node moves6Part2610 moves6Part2617)
/-- Generated certificate helper. -/
noncomputable def moves6Part2619 : MoveTable := (.node moves6Part2603 moves6Part2618)
/-- Generated certificate helper. -/
noncomputable def moves6Part2620 : MoveTable := (.node moves6Part2588 moves6Part2619)
/-- Generated certificate helper. -/
noncomputable def moves6Part2621 : MoveTable := (.leaf (⟨5, 2, (3, 0, 0), ((-3, -4, 0), (0,
    0, 5), (4, -3, 0)), 0x2d, 0, 0x514e220c28934067452b9be0c,
    0xc8c5af949e9a649d022803e75b32af7513e21⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2622 : MoveTable := (.leaf (⟨9, 3, (3, 0, 0), ((-3, 0, -4), (4, 0,
    -3),
    (0, 5, 0)), 0x36, 0, 0x305043a40578a0353a6d64572, 0xa4d2eb6a5f6a619c1789a7823b9e622990c13⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2623 : MoveTable := (.node moves6Part2621 moves6Part2622)
/-- Generated certificate helper. -/
noncomputable def moves6Part2624 : MoveTable := (.leaf (⟨3, 1, (3, 0, 0), ((-3, 0, 4), (0, 5, 0),
    (-4, 0, -3)), 0x93, 0,
    0x32c64015220b8f1621f29b60a, 0xe945ab9ddcd82bc0d1cd712335da715270830⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2625 : MoveTable := (.leaf (⟨7, 3, (3, 0,
    0), ((-3, 4, 0), (4, 3, 0), (0, 0, 5)), 0xe1, 0, 0x90c8494e010df06c5d252e6c,
    0xa4b5d6ad6eb4088c7635cfce109847bc04a63⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2626 : MoveTable := (.node moves6Part2624 moves6Part2625)
/-- Generated certificate helper. -/
noncomputable def moves6Part2627 : MoveTable := (.node moves6Part2623 moves6Part2626)
/-- Generated certificate helper. -/
noncomputable def moves6Part2628 : MoveTable := (.leaf (⟨11, 5, (0, 4, 0), ((5, 0,
    0), (0, 4, -3), (0, 3, 4)), 0x1b, 0, 0x308a14ad0a9ca3061c6d7100f,
    0x3bc200274086b8a4b26a8ce7d6d366750a62fb⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2629 : MoveTable := (.leaf (⟨10, 5, (0, 1, 0), ((5, 0, 0), (0, -4,
    -3), (0, -3, 4)), 0xb1, 0, 0x4a16a314418c27203dc41b587,
    0x39d1ad0209c80339aa2ca29d4199b4df5de2f4⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2630 : MoveTable := (.node moves6Part2628 moves6Part2629)
/-- Generated certificate helper. -/
noncomputable def moves6Part2631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2632 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2633 : MoveTable := (.node moves6Part2631 moves6Part2632)
/-- Generated certificate helper. -/
noncomputable def moves6Part2634 : MoveTable := (.node moves6Part2630 moves6Part2633)
/-- Generated certificate helper. -/
noncomputable def moves6Part2635 : MoveTable := (.node moves6Part2627 moves6Part2634)
/-- Generated certificate helper. -/
noncomputable def moves6Part2636 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2637 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2638 : MoveTable := (.node moves6Part2636 moves6Part2637)
/-- Generated certificate helper. -/
noncomputable def moves6Part2639 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2640 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2641 : MoveTable := (.node moves6Part2639 moves6Part2640)
/-- Generated certificate helper. -/
noncomputable def moves6Part2642 : MoveTable := (.node moves6Part2638 moves6Part2641)
/-- Generated certificate helper. -/
noncomputable def moves6Part2643 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2644 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2645 : MoveTable := (.node moves6Part2643 moves6Part2644)
/-- Generated certificate helper. -/
noncomputable def moves6Part2646 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2648 : MoveTable := (.node moves6Part2646 moves6Part2647)
/-- Generated certificate helper. -/
noncomputable def moves6Part2649 : MoveTable := (.node moves6Part2645 moves6Part2648)
/-- Generated certificate helper. -/
noncomputable def moves6Part2650 : MoveTable := (.node moves6Part2642 moves6Part2649)
/-- Generated certificate helper. -/
noncomputable def moves6Part2651 : MoveTable := (.node moves6Part2635 moves6Part2650)
/-- Generated certificate helper. -/
noncomputable def moves6Part2652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2653 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2654 : MoveTable := (.node moves6Part2652 moves6Part2653)
/-- Generated certificate helper. -/
noncomputable def moves6Part2655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2656 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2657 : MoveTable := (.node moves6Part2655 moves6Part2656)
/-- Generated certificate helper. -/
noncomputable def moves6Part2658 : MoveTable := (.node moves6Part2654 moves6Part2657)
/-- Generated certificate helper. -/
noncomputable def moves6Part2659 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2660 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2661 : MoveTable := (.node moves6Part2659 moves6Part2660)
/-- Generated certificate helper. -/
noncomputable def moves6Part2662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2664 : MoveTable := (.node moves6Part2662 moves6Part2663)
/-- Generated certificate helper. -/
noncomputable def moves6Part2665 : MoveTable := (.node moves6Part2661 moves6Part2664)
/-- Generated certificate helper. -/
noncomputable def moves6Part2666 : MoveTable := (.node moves6Part2658 moves6Part2665)
/-- Generated certificate helper. -/
noncomputable def moves6Part2667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2668 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2669 : MoveTable := (.node moves6Part2667 moves6Part2668)
/-- Generated certificate helper. -/
noncomputable def moves6Part2670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2671 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2672 : MoveTable := (.node moves6Part2670 moves6Part2671)
/-- Generated certificate helper. -/
noncomputable def moves6Part2673 : MoveTable := (.node moves6Part2669 moves6Part2672)
/-- Generated certificate helper. -/
noncomputable def moves6Part2674 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2675 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2676 : MoveTable := (.node moves6Part2674 moves6Part2675)
/-- Generated certificate helper. -/
noncomputable def moves6Part2677 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2679 : MoveTable := (.node moves6Part2677 moves6Part2678)
/-- Generated certificate helper. -/
noncomputable def moves6Part2680 : MoveTable := (.node moves6Part2676 moves6Part2679)
/-- Generated certificate helper. -/
noncomputable def moves6Part2681 : MoveTable := (.node moves6Part2673 moves6Part2680)
/-- Generated certificate helper. -/
noncomputable def moves6Part2682 : MoveTable := (.node moves6Part2666 moves6Part2681)
/-- Generated certificate helper. -/
noncomputable def moves6Part2683 : MoveTable := (.node moves6Part2651 moves6Part2682)
/-- Generated certificate helper. -/
noncomputable def moves6Part2684 : MoveTable := (.node moves6Part2620 moves6Part2683)
/-- Generated certificate helper. -/
noncomputable def moves6Part2685 : MoveTable := (.leaf (⟨4, 6, (1,
    0, 0), ((1, -18, -6), (18, -1, 6), (-6, -6, 17)), 0x1b, 0x20a99, 0,
    0x1a7b86aa8ac05e2246cce0fd0bae1b316d9289⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2686 : MoveTable := (.leaf (⟨9, 0, (1, 0, 0), ((1, -18, 6), (-18, 1,
    6), (-6, -6, -17)), 0xe4, 0x1d811, 0, 0x1330e49b2bd633750c6de2e1521c90316ae947⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2687 : MoveTable := (.node moves6Part2685 moves6Part2686)
/-- Generated certificate helper. -/
noncomputable def moves6Part2688 : MoveTable := (.leaf (⟨7, 0, (1, 0, 0), ((1, -6, -18), (-18, -6,
    1), (-6, 17, -6)), 0x8d, 0x1d508, 0,
    0x133dbf230ac8565fae3450de029616212554fa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2689 : MoveTable := (.leaf (⟨4, 0, (18, 0, 0), ((-1, 6, -18), (18, 6,
    1), (6, -17, -6)), 0x27, 0x2b460, 0, 0x2697ec79584a4bb1dd899a8072d4c0a5051eba⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2690 : MoveTable := (.node moves6Part2688 moves6Part2689)
/-- Generated certificate helper. -/
noncomputable def moves6Part2691 : MoveTable := (.node moves6Part2687 moves6Part2690)
/-- Generated certificate helper. -/
noncomputable def moves6Part2692 : MoveTable := (.leaf (⟨10, 4, (18, 0, 0), ((-1, -6, 18), (-6,
    -17, -6), (18, -6, -1)), 0x4e, 0x2a318,
    0, 0x1e541867a8aec5b94deca149c41bc6b81cd889⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2693 : MoveTable := (.leaf (⟨3, 0, (1, 0, 0), ((1, 6, 18), (-18, 6,
    -1), (-6, -17, 6)), 0x72, 0x1d062, 0, 0x133291611e5fb6a226776ec94302b501cd1eaa⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2694 : MoveTable := (.node moves6Part2692 moves6Part2693)
/-- Generated certificate helper. -/
noncomputable def moves6Part2695 : MoveTable := (.leaf (⟨1, 3, (18, 0, 0), ((-1, -18, 6), (6, -6,
    -17), (-18, -1, -6)), 0x72, 0xd0d4, 0,
    0x1500a269c1f406cb71793a5ad04ee32e359ad9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2696 : MoveTable := (.leaf (⟨5, 3, (1, 0, 0), ((1, 18, 6), (-6, 6,
    -17), (18, 1, -6)), 0xd8, 0x2909c, 0, 0x20a405333e01a9363b23cbda55c2670775d8d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2697 : MoveTable := (.node moves6Part2695 moves6Part2696)
/-- Generated certificate helper. -/
noncomputable def moves6Part2698 : MoveTable := (.node moves6Part2694 moves6Part2697)
/-- Generated certificate helper. -/
noncomputable def moves6Part2699 : MoveTable := (.node moves6Part2691 moves6Part2698)
/-- Generated certificate helper. -/
noncomputable def moves6Part2700 : MoveTable := (.leaf (⟨9, 10, (9, 0, 0), ((17, -6, -6), (6, -1,
    18), (-6, -18, 1)), 0xb1,
    0x10b0b, 0, 0x1ed4414191069e8b86051793e0aed56778b2db⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2701 : MoveTable := (.leaf (⟨10, 9, (10, 0, 0), ((-17, 6,
    -6), (6, 18, 1), (-6, 1, 18)), 0xd8, 0xb82a, 0, 0x2126940733d621f09db0769aa988c5f519d1d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2702 : MoveTable := (.node moves6Part2700 moves6Part2701)
/-- Generated certificate helper. -/
noncomputable def moves6Part2703 : MoveTable := (.leaf (⟨8, 9, (10, 0, 0), ((-17, -6, 6), (6, -18,
    -1), (-6, -1, -18)), 0x27, 0xb544,
    0, 0x21212de6380ad4ec36e93838eaf843155cba93⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2704 : MoveTable := (.leaf (⟨4, 8, (10, 0, 0), ((-17, -6, -6), (6,
    1, -18), (6, -18, 1)), 0xe4, 0x1306c, 0, 0x2333814c091c6b97434745ccb77482ec9ae24f⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2705 : MoveTable := (.node moves6Part2703 moves6Part2704)
/-- Generated certificate helper. -/
noncomputable def moves6Part2706 : MoveTable := (.node moves6Part2702 moves6Part2705)
/-- Generated certificate helper. -/
noncomputable def moves6Part2707 : MoveTable := (.leaf (⟨10, 13, (5, 0, 0), ((-15, -10, -6), (-6,
    15, -10), (10, -6, -15)), 0x2d,
    0xaa1c, 0, 0x4cb8fba0f0c0d8b73254b44e3c7c9ba857a2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2708 : MoveTable := (.leaf (⟨10, 12, (5, 0, 0), ((-15, -6,
    10), (-10, 15, -6), (-6, -10, -15)), 0x63, 0x1832a, 0,
    0x28c137584857519233e8b4635cbcbe3cb027d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2709 : MoveTable := (.node moves6Part2707 moves6Part2708)
/-- Generated certificate helper. -/
noncomputable def moves6Part2710 : MoveTable := (.leaf (⟨3, 12, (5, 0, 0), ((-15, 6, -10),
    (-10, -15, 6), (-6, 10, 15)), 0xc9, 0x18561, 0, 0x28b8a50aec98a17471a4cae45f95b9acecc16⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2711 : MoveTable := (.leaf (⟨3, 15, (5, 0, 0), ((-15, 10, 6), (10, 6,
    15), (6, 15, -10)), 0xe1, 0x3855, 0,
    0x477d037c2dba41945da6a0b45d3e4a041f72c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2712 : MoveTable := (.node moves6Part2710 moves6Part2711)
/-- Generated certificate helper. -/
noncomputable def moves6Part2713 : MoveTable := (.node moves6Part2709 moves6Part2712)
/-- Generated certificate helper. -/
noncomputable def moves6Part2714 : MoveTable := (.node moves6Part2706 moves6Part2713)
/-- Generated certificate helper. -/
noncomputable def moves6Part2715 : MoveTable := (.node moves6Part2699 moves6Part2714)
/-- Generated certificate helper. -/
noncomputable def moves6Part2716 : MoveTable := (.leaf (⟨2, 13,
    (14, 0, 0), ((15, -10, 6), (6, 15, 10), (-10, -6, 15)), 0xd2, 0x1181d, 0,
    0x80c32833ef2e52cc92dc366e9f28f113157b0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2717 : MoveTable := (.leaf (⟨4, 13, (14, 0, 0), ((15, 6, 10), (6, 10,
    -15), (-10, 15, 6)), 0x39, 0x11163, 0, 0x803d338733632982ab2ee98bd0d9eb92ac05d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2718 : MoveTable := (.node moves6Part2716 moves6Part2717)
/-- Generated certificate helper. -/
noncomputable def moves6Part2719 : MoveTable := (.leaf (⟨6, 16, (14, 0, 0), ((15, -6, -10), (-10,
    -15, -6), (6, -10, 15)), 0x9c, 0x18561, 0,
    0xc1165ccaeeca5e934380887f6f181653e0db8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2720 : MoveTable := (.leaf (⟨9, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6,
    -15), (6, -15, -10)), 0x4b, 0x1888d, 0, 0xc166f2a159d5a034859127897b37caf06f303⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2721 : MoveTable := (.node moves6Part2719 moves6Part2720)
/-- Generated certificate helper. -/
noncomputable def moves6Part2722 : MoveTable := (.node moves6Part2718 moves6Part2721)
/-- Generated certificate helper. -/
noncomputable def moves6Part2723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2724 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2725 : MoveTable := (.node moves6Part2723 moves6Part2724)
/-- Generated certificate helper. -/
noncomputable def moves6Part2726 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2728 : MoveTable := (.node moves6Part2726 moves6Part2727)
/-- Generated certificate helper. -/
noncomputable def moves6Part2729 : MoveTable := (.node moves6Part2725 moves6Part2728)
/-- Generated certificate helper. -/
noncomputable def moves6Part2730 : MoveTable := (.node moves6Part2722 moves6Part2729)
/-- Generated certificate helper. -/
noncomputable def moves6Part2731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2732 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2733 : MoveTable := (.node moves6Part2731 moves6Part2732)
/-- Generated certificate helper. -/
noncomputable def moves6Part2734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2735 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2736 : MoveTable := (.node moves6Part2734 moves6Part2735)
/-- Generated certificate helper. -/
noncomputable def moves6Part2737 : MoveTable := (.node moves6Part2733 moves6Part2736)
/-- Generated certificate helper. -/
noncomputable def moves6Part2738 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2739 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2740 : MoveTable := (.node moves6Part2738 moves6Part2739)
/-- Generated certificate helper. -/
noncomputable def moves6Part2741 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2743 : MoveTable := (.node moves6Part2741 moves6Part2742)
/-- Generated certificate helper. -/
noncomputable def moves6Part2744 : MoveTable := (.node moves6Part2740 moves6Part2743)
/-- Generated certificate helper. -/
noncomputable def moves6Part2745 : MoveTable := (.node moves6Part2737 moves6Part2744)
/-- Generated certificate helper. -/
noncomputable def moves6Part2746 : MoveTable := (.node moves6Part2730 moves6Part2745)
/-- Generated certificate helper. -/
noncomputable def moves6Part2747 : MoveTable := (.node moves6Part2715 moves6Part2746)
/-- Generated certificate helper. -/
noncomputable def moves6Part2748 : MoveTable := (.leaf (⟨10, 0, (18,
    0, 0), ((21, 20, 0), (20, -21, 0), (0, 0, 29)), 0xb4, 0x2c053, 0x60e2a589b37c0c74240193885,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2749 : MoveTable := (.leaf (⟨3, 1, (18, 0, 0), ((21, 0, 20), (0, 29,
    0), (20, 0, -21)), 0x6c, 0x2c053,
    0x2dd03452c90da513d0151c93, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2750 : MoveTable := (.node moves6Part2748 moves6Part2749)
/-- Generated certificate helper. -/
noncomputable def moves6Part2751 : MoveTable := (.leaf (⟨9, 3, (11, 0, 0), ((-21, 0, 20), (20, 0,
    21), (0, 29, 0)), 0x9c, 0x2c419, 0x93d24722050b01389c6b129a6, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2752 : MoveTable := (.leaf (⟨7, 0, (18, 0, 0),
    ((21, -20, 0), (20, 21, 0), (0, 0, 29)), 0x4b, 0x25650, 0x5b4536446a31df02164e00509, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2753 : MoveTable := (.node moves6Part2751 moves6Part2752)
/-- Generated certificate helper. -/
noncomputable def moves6Part2754 : MoveTable := (.node moves6Part2750 moves6Part2753)
/-- Generated certificate helper. -/
noncomputable def moves6Part2755 : MoveTable := (.leaf (⟨0, 10, (10, 0, 0), ((3, 24, 16), (-24,
    11, -12), (16, 12, -21)), 0xc6,
    0x1a14c, 0x62c8f49461999aa80a408b8e8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2756 : MoveTable := (.leaf (⟨8, 6, (19, 0, 0), ((-3, -24, 16), (-16,
    -12, -21), (-24, 11, 12)), 0x63, 0x1942c, 0x298eb7280d1490f0c47064d24, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2757 : MoveTable := (.node moves6Part2755 moves6Part2756)
/-- Generated certificate helper. -/
noncomputable def moves6Part2758 : MoveTable := (.leaf (⟨11, 10, (10, 0, 0), ((3, 16, 24), (-24,
    -12, 11), (16, -21, 12)), 0xd2, 0x13a21,
    0x2a4235b1e49b4ca946071200e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2759 : MoveTable := (.leaf (⟨2, 8, (19, 0, 0), ((-3, -16, 24), (16,
    -21, -12),
    (-24, -12, -11)), 0x4b, 0x8953, 0x34a280a4609b5447b04e59e05, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2760 : MoveTable := (.node moves6Part2758 moves6Part2759)
/-- Generated certificate helper. -/
noncomputable def moves6Part2761 : MoveTable := (.node moves6Part2757 moves6Part2760)
/-- Generated certificate helper. -/
noncomputable def moves6Part2762 : MoveTable := (.node moves6Part2754 moves6Part2761)
/-- Generated certificate helper. -/
noncomputable def moves6Part2763 : MoveTable := (.leaf (⟨3, 5, (19, 0, 0), ((-3, 16, -24), (-24,
    12, 11), (16, 21, 12)), 0xd2, 0x14e5,
    0x431e3119440a60e3b4ab98232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2764 : MoveTable := (.leaf (⟨9, 7, (10, 0, 0), ((3, -16, -24), (16,
    21, -12),
    (-24, 12, -11)), 0x4b, 0x1a14c, 0x311470ca2b48e0e989002b58f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2765 : MoveTable := (.node moves6Part2763 moves6Part2764)
/-- Generated certificate helper. -/
noncomputable def moves6Part2766 : MoveTable := (.leaf (⟨4, 10, (10,
    0, 0), ((3, -24, 16), (-24, -11, -12), (16, -12, -21)), 0x6c, 0x13948,
    0x48ca16116f6aa663a22e90202, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2767 : MoveTable := (.leaf (⟨4, 8, (19, 0, 0), ((-3, 24, 16), (16,
    -12, 21),
    (-24, -11, 12)), 0x9c, 0x8ae2, 0x899121840954c8d58a0f2b0ee, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2768 : MoveTable := (.node moves6Part2766 moves6Part2767)
/-- Generated certificate helper. -/
noncomputable def moves6Part2769 : MoveTable := (.node moves6Part2765 moves6Part2768)
/-- Generated certificate helper. -/
noncomputable def moves6Part2770 : MoveTable := (.leaf (⟨10,
    12, (8, 0, 0), ((11, -24, -12), (-24, -3, -16), (-12, -16, 21)), 0xd8, 0xc4e8,
    0x499c8544833be705c80d60825, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2771 : MoveTable := (.leaf (⟨7, 14, (21, 0, 0), ((-11, 24, -12), (12,
    16, 21),
    (24, 3, -16)), 0xb1, 0x28711, 0x3302940e6a915ae7ae02044e4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2772 : MoveTable := (.node moves6Part2770 moves6Part2771)
/-- Generated certificate helper. -/
noncomputable def moves6Part2773 : MoveTable := (.leaf (⟨7, 17, (8, 0,
    0), ((11, -12, -24), (12, -21, 16), (24, 16, 3)), 0x27, 0x2b214, 0x7a826225701362e2c90360267,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2774 : MoveTable := (.leaf (⟨4, 17, (21, 0, 0), ((-11, 12, -24), (-12,
    21, 16), (-24, -16, 3)), 0x8d,
    0x1d284, 0x825643282f689d191468030f3, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2775 : MoveTable := (.node moves6Part2773 moves6Part2774)
/-- Generated certificate helper. -/
noncomputable def moves6Part2776 : MoveTable := (.node moves6Part2772 moves6Part2775)
/-- Generated certificate helper. -/
noncomputable def moves6Part2777 : MoveTable := (.node moves6Part2769 moves6Part2776)
/-- Generated certificate helper. -/
noncomputable def moves6Part2778 : MoveTable := (.node moves6Part2762 moves6Part2777)
/-- Generated certificate helper. -/
noncomputable def moves6Part2779 : MoveTable := (.leaf (⟨4, 13, (8,
    0, 0), ((11, 12, -24), (-24, 16, -3), (12, 21, 16)), 0x1b, 0x15843,
    0x3a5126896583ccc88dc450033, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2780 : MoveTable := (.leaf (⟨6, 16, (21, 0, 0), ((-11, -12, -24),
    (-12, -21,
    16), (24, -16, -3)), 0x8d, 0x23a42, 0x381707a9059362333033125c4, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2781 : MoveTable := (.node moves6Part2779 moves6Part2780)
/-- Generated certificate helper. -/
noncomputable def moves6Part2782 : MoveTable := (.leaf (⟨6, 17,
    (8, 0, 0), ((11, 24, -12), (12, -16, -21), (24, -3, 16)), 0xb1, 0x2b460,
    0x519e14c08b6b851182472cd0c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2783 : MoveTable := (.leaf (⟨11, 17, (21, 0, 0), ((-11, -24, -12),
    (-12, 16,
    -21), (-24, 3, 16)), 0xe4, 0x1d508, 0x5c089099ea7362200cf299588, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2784 : MoveTable := (.node moves6Part2782 moves6Part2783)
/-- Generated certificate helper. -/
noncomputable def moves6Part2785 : MoveTable := (.node moves6Part2781 moves6Part2784)
/-- Generated certificate helper. -/
noncomputable def moves6Part2786 : MoveTable := (.leaf (⟨10, 20, (18, 0, 0), ((21, -16, -12),
    (-16, -3, -24), (-12, -24, 11)), 0xb4, 0x29622,
    0x780ca99ca45c023745ac40932, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2787 : MoveTable := (.leaf (⟨7, 21, (11, 0, 0), ((-21, 16, -12), (16,
    3, -24),
    (-12, -24, -11)), 0xb4, 0x14741, 0x2988c584f07a8406ca711a5c8, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2788 : MoveTable := (.node moves6Part2786 moves6Part2787)
/-- Generated certificate helper. -/
noncomputable def moves6Part2789 : MoveTable := (.leaf (⟨6, 21,
    (11, 0, 0), ((-21, 12, 16), (16, 24, 3), (-12, 11, -24)), 0xc9, 0x140cd,
    0x330a40c167501e28a6486ba63, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2790 : MoveTable := (.leaf (⟨3, 27, (18, 0, 0), ((21, -12, 16), (16,
    24, -3),
    (12, -11, -24)), 0x9c, 0x2a644, 0xb12714060320935b94d8c8af, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2791 : MoveTable := (.node moves6Part2789 moves6Part2790)
/-- Generated certificate helper. -/
noncomputable def moves6Part2792 : MoveTable := (.node moves6Part2788 moves6Part2791)
/-- Generated certificate helper. -/
noncomputable def moves6Part2793 : MoveTable := (.node moves6Part2785 moves6Part2792)
/-- Generated certificate helper. -/
noncomputable def moves6Part2794 : MoveTable := (.leaf (⟨9, 24, (11, 0, 0), ((-21, -12, 16), (-12,
    -11, -24), (16, -24, 3)), 0x6c, 0x2b881,
    0x22da519e219012271a137a18a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2795 : MoveTable := (.leaf (⟨1, 20, (11, 0, 0), ((-21, -12, -16), (16,
    -24, -3),
    (12, 11, -24)), 0x36, 0xd898, 0x29267329e01c02b132514b90d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2796 : MoveTable := (.node moves6Part2794 moves6Part2795)
/-- Generated certificate helper. -/
noncomputable def moves6Part2797 : MoveTable := (.leaf (⟨0, 21, (11,
    0, 0), ((-21, -16, 12), (16, -3, 24), (-12, 24, 11)), 0x1e, 0x1422b,
    0x610c581c2b0094f439238ce4d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2798 : MoveTable := (.leaf (⟨7, 22, (18, 0, 0), ((21, 16, 12), (-12,
    24, -11),
    (-16, 3, 24)), 0x2d, 0x2074a, 0x48c5209cae311ab7a8088c193, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2799 : MoveTable := (.node moves6Part2797 moves6Part2798)
/-- Generated certificate helper. -/
noncomputable def moves6Part2800 : MoveTable := (.node moves6Part2796 moves6Part2799)
/-- Generated certificate helper. -/
noncomputable def moves6Part2801 : MoveTable := (.leaf (⟨11,
    28, (0, 13, 0), ((29, 0, 0), (0, -20, 21), (0, 21, 20)), 0x4e, 0x2521a,
    0x94e1101067118256290e6ad2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2802 : MoveTable := (.leaf (⟨10, 29, (0, 11, 0), ((29, 0, 0), (0, -21,
    20), (0,
    20, 21)), 0xd8, 0x25650, 0x118257b5cc21c0354a0b44e29, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2803 : MoveTable := (.node moves6Part2801 moves6Part2802)
/-- Generated certificate helper. -/
noncomputable def moves6Part2804 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2806 : MoveTable := (.node moves6Part2804 moves6Part2805)
/-- Generated certificate helper. -/
noncomputable def moves6Part2807 : MoveTable := (.node moves6Part2803 moves6Part2806)
/-- Generated certificate helper. -/
noncomputable def moves6Part2808 : MoveTable := (.node moves6Part2800 moves6Part2807)
/-- Generated certificate helper. -/
noncomputable def moves6Part2809 : MoveTable := (.node moves6Part2793 moves6Part2808)
/-- Generated certificate helper. -/
noncomputable def moves6Part2810 : MoveTable := (.node moves6Part2778 moves6Part2809)
/-- Generated certificate helper. -/
noncomputable def moves6Part2811 : MoveTable := (.node moves6Part2747 moves6Part2810)
/-- Generated certificate helper. -/
noncomputable def moves6Part2812 : MoveTable := (.node moves6Part2684 moves6Part2811)
/-- Generated certificate helper. -/
noncomputable def moves6Part2813 : MoveTable := (.leaf (⟨11, 0, (1, 0, 0), ((1, -2, -2), (-2, -2,
    1), (-2, 1, -2)), 0, 0x86ac,
    0x719271ccaa4322b849a078444, 0x2b87c25c69ba41647adbaec28509059748cd47⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2814 : MoveTable := (.leaf (⟨4, 2, (2, 0,
    0), ((-1, 2, -2), (-2, -2, -1), (2, -1, -2)), 0, 0x19115, 0x43c65081718292e6b0d23cc44,
    0x2db747ac44d5cb8a80856590ace6c0f45791a9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2815 : MoveTable := (.node moves6Part2813 moves6Part2814)
/-- Generated certificate helper. -/
noncomputable def moves6Part2816 : MoveTable := (.leaf (⟨4, 2, (2, 0, 0), ((-1, -2, 2),
    (-2, -1, -2), (2, -2, -1)), 0, 0xb82a, 0x62b7a0a38254e31da261253,
    0x376ea1ca8f193a42f2164153e03a594c323d2d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2817 : MoveTable := (.leaf (⟨5, 0, (1, 0, 0), ((1, 2, 2), (-2, 2, -1),
    (-2, -1, 2)), 0, 0x8953, 0x3a4ce516635c5882082f03650,
    0x2b8274cde4a0f65ddbd0f22a2ec04a0253aa71⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2818 : MoveTable := (.node moves6Part2816 moves6Part2817)
/-- Generated certificate helper. -/
noncomputable def moves6Part2819 : MoveTable := (.node moves6Part2815 moves6Part2818)
/-- Generated certificate helper. -/
noncomputable def moves6Part2820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2822 : MoveTable := (.node moves6Part2820 moves6Part2821)
/-- Generated certificate helper. -/
noncomputable def moves6Part2823 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2825 : MoveTable := (.node moves6Part2823 moves6Part2824)
/-- Generated certificate helper. -/
noncomputable def moves6Part2826 : MoveTable := (.node moves6Part2822 moves6Part2825)
/-- Generated certificate helper. -/
noncomputable def moves6Part2827 : MoveTable := (.node moves6Part2819 moves6Part2826)
/-- Generated certificate helper. -/
noncomputable def moves6Part2828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2829 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2830 : MoveTable := (.node moves6Part2828 moves6Part2829)
/-- Generated certificate helper. -/
noncomputable def moves6Part2831 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2832 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2833 : MoveTable := (.node moves6Part2831 moves6Part2832)
/-- Generated certificate helper. -/
noncomputable def moves6Part2834 : MoveTable := (.node moves6Part2830 moves6Part2833)
/-- Generated certificate helper. -/
noncomputable def moves6Part2835 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2837 : MoveTable := (.node moves6Part2835 moves6Part2836)
/-- Generated certificate helper. -/
noncomputable def moves6Part2838 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2839 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2840 : MoveTable := (.node moves6Part2838 moves6Part2839)
/-- Generated certificate helper. -/
noncomputable def moves6Part2841 : MoveTable := (.node moves6Part2837 moves6Part2840)
/-- Generated certificate helper. -/
noncomputable def moves6Part2842 : MoveTable := (.node moves6Part2834 moves6Part2841)
/-- Generated certificate helper. -/
noncomputable def moves6Part2843 : MoveTable := (.node moves6Part2827 moves6Part2842)
/-- Generated certificate helper. -/
noncomputable def moves6Part2844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2845 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2846 : MoveTable := (.node moves6Part2844 moves6Part2845)
/-- Generated certificate helper. -/
noncomputable def moves6Part2847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2848 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2849 : MoveTable := (.node moves6Part2847 moves6Part2848)
/-- Generated certificate helper. -/
noncomputable def moves6Part2850 : MoveTable := (.node moves6Part2846 moves6Part2849)
/-- Generated certificate helper. -/
noncomputable def moves6Part2851 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2853 : MoveTable := (.node moves6Part2851 moves6Part2852)
/-- Generated certificate helper. -/
noncomputable def moves6Part2854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2856 : MoveTable := (.node moves6Part2854 moves6Part2855)
/-- Generated certificate helper. -/
noncomputable def moves6Part2857 : MoveTable := (.node moves6Part2853 moves6Part2856)
/-- Generated certificate helper. -/
noncomputable def moves6Part2858 : MoveTable := (.node moves6Part2850 moves6Part2857)
/-- Generated certificate helper. -/
noncomputable def moves6Part2859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2860 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2861 : MoveTable := (.node moves6Part2859 moves6Part2860)
/-- Generated certificate helper. -/
noncomputable def moves6Part2862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2863 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2864 : MoveTable := (.node moves6Part2862 moves6Part2863)
/-- Generated certificate helper. -/
noncomputable def moves6Part2865 : MoveTable := (.node moves6Part2861 moves6Part2864)
/-- Generated certificate helper. -/
noncomputable def moves6Part2866 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2868 : MoveTable := (.node moves6Part2866 moves6Part2867)
/-- Generated certificate helper. -/
noncomputable def moves6Part2869 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2871 : MoveTable := (.node moves6Part2869 moves6Part2870)
/-- Generated certificate helper. -/
noncomputable def moves6Part2872 : MoveTable := (.node moves6Part2868 moves6Part2871)
/-- Generated certificate helper. -/
noncomputable def moves6Part2873 : MoveTable := (.node moves6Part2865 moves6Part2872)
/-- Generated certificate helper. -/
noncomputable def moves6Part2874 : MoveTable := (.node moves6Part2858 moves6Part2873)
/-- Generated certificate helper. -/
noncomputable def moves6Part2875 : MoveTable := (.node moves6Part2843 moves6Part2874)
/-- Generated certificate helper. -/
noncomputable def moves6Part2876 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 4, 0), (4,
    -3, 0), (0, 0, 5)), 0xe1, 0, 0x500473046b64ca483d286c5d2,
    0x16ad6eb4217388c2724a041ef1ee39ad703583⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2877 : MoveTable := (.leaf (⟨2, 0, (2, 0, 0), ((3, 0, 4), (4, 0, -3),
    (0, 5, 0)), 0xc9, 0, 0x9963028e2616644b60e7c911, 0x14ba9359de2859a6228064879fb6e5dc66806c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2878 : MoveTable := (.node moves6Part2876 moves6Part2877)
/-- Generated certificate helper. -/
noncomputable def moves6Part2879 : MoveTable := (.leaf (⟨11, 3, (2, 0, 0), ((3, 0, -4), (-4, 0,
    -3), (0, 5, 0)), 0x9c, 0,
    0x22026281271c04f92e2c6cdca, 0xa456ef4b557a3b44f0b8cc4c71ccf51098072⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2880 : MoveTable := (.leaf (⟨11, 2, (2, 0,
    0), ((3, -4, 0), (0, 0, 5), (-4, -3, 0)), 0x78, 0, 0x11caa40464301b2641f35a62e,
    0xc8d50e9cded81814483a4caed659b7bc0c5e2⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2881 : MoveTable := (.node moves6Part2879 moves6Part2880)
/-- Generated certificate helper. -/
noncomputable def moves6Part2882 : MoveTable := (.node moves6Part2878 moves6Part2881)
/-- Generated certificate helper. -/
noncomputable def moves6Part2883 : MoveTable := (.leaf (⟨10, 4, (0, 2, 0), ((5, 0,
    0), (0, 3, 4), (0, 4, -3)), 0x27, 0, 0x180e452d0973d8d894d098452,
    0x39d3040a28c499ad0f81c8c9629176eedb5759⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2884 : MoveTable := (.leaf (⟨10, 4, (0, 4, 0), ((5, 0, 0), (0, 4, 3),
    (0, -3, 4)), 0x1b, 0, 0x5a92800c87731ed34e222ca01,
    0x3bc014c20a543442645b1e7a3a57c363badb3a⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2885 : MoveTable := (.node moves6Part2883 moves6Part2884)
/-- Generated certificate helper. -/
noncomputable def moves6Part2886 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2887 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2888 : MoveTable := (.node moves6Part2886 moves6Part2887)
/-- Generated certificate helper. -/
noncomputable def moves6Part2889 : MoveTable := (.node moves6Part2885 moves6Part2888)
/-- Generated certificate helper. -/
noncomputable def moves6Part2890 : MoveTable := (.node moves6Part2882 moves6Part2889)
/-- Generated certificate helper. -/
noncomputable def moves6Part2891 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2893 : MoveTable := (.node moves6Part2891 moves6Part2892)
/-- Generated certificate helper. -/
noncomputable def moves6Part2894 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2895 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2896 : MoveTable := (.node moves6Part2894 moves6Part2895)
/-- Generated certificate helper. -/
noncomputable def moves6Part2897 : MoveTable := (.node moves6Part2893 moves6Part2896)
/-- Generated certificate helper. -/
noncomputable def moves6Part2898 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2900 : MoveTable := (.node moves6Part2898 moves6Part2899)
/-- Generated certificate helper. -/
noncomputable def moves6Part2901 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2903 : MoveTable := (.node moves6Part2901 moves6Part2902)
/-- Generated certificate helper. -/
noncomputable def moves6Part2904 : MoveTable := (.node moves6Part2900 moves6Part2903)
/-- Generated certificate helper. -/
noncomputable def moves6Part2905 : MoveTable := (.node moves6Part2897 moves6Part2904)
/-- Generated certificate helper. -/
noncomputable def moves6Part2906 : MoveTable := (.node moves6Part2890 moves6Part2905)
/-- Generated certificate helper. -/
noncomputable def moves6Part2907 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2908 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2909 : MoveTable := (.node moves6Part2907 moves6Part2908)
/-- Generated certificate helper. -/
noncomputable def moves6Part2910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2911 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2912 : MoveTable := (.node moves6Part2910 moves6Part2911)
/-- Generated certificate helper. -/
noncomputable def moves6Part2913 : MoveTable := (.node moves6Part2909 moves6Part2912)
/-- Generated certificate helper. -/
noncomputable def moves6Part2914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2915 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2916 : MoveTable := (.node moves6Part2914 moves6Part2915)
/-- Generated certificate helper. -/
noncomputable def moves6Part2917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2919 : MoveTable := (.node moves6Part2917 moves6Part2918)
/-- Generated certificate helper. -/
noncomputable def moves6Part2920 : MoveTable := (.node moves6Part2916 moves6Part2919)
/-- Generated certificate helper. -/
noncomputable def moves6Part2921 : MoveTable := (.node moves6Part2913 moves6Part2920)
/-- Generated certificate helper. -/
noncomputable def moves6Part2922 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2923 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2924 : MoveTable := (.node moves6Part2922 moves6Part2923)
/-- Generated certificate helper. -/
noncomputable def moves6Part2925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2926 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2927 : MoveTable := (.node moves6Part2925 moves6Part2926)
/-- Generated certificate helper. -/
noncomputable def moves6Part2928 : MoveTable := (.node moves6Part2924 moves6Part2927)
/-- Generated certificate helper. -/
noncomputable def moves6Part2929 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2930 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2931 : MoveTable := (.node moves6Part2929 moves6Part2930)
/-- Generated certificate helper. -/
noncomputable def moves6Part2932 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2934 : MoveTable := (.node moves6Part2932 moves6Part2933)
/-- Generated certificate helper. -/
noncomputable def moves6Part2935 : MoveTable := (.node moves6Part2931 moves6Part2934)
/-- Generated certificate helper. -/
noncomputable def moves6Part2936 : MoveTable := (.node moves6Part2928 moves6Part2935)
/-- Generated certificate helper. -/
noncomputable def moves6Part2937 : MoveTable := (.node moves6Part2921 moves6Part2936)
/-- Generated certificate helper. -/
noncomputable def moves6Part2938 : MoveTable := (.node moves6Part2906 moves6Part2937)
/-- Generated certificate helper. -/
noncomputable def moves6Part2939 : MoveTable := (.node moves6Part2875 moves6Part2938)
/-- Generated certificate helper. -/
noncomputable def moves6Part2940 : MoveTable := (.leaf (⟨9, 4, (1,
    0, 0), ((1, -18, -6), (6, 6, -17), (-18, 1, -6)), 0xd8, 0x2a80b, 0,
    0x1e5a8ee861847eaa0ba3a4dc03930c75bb2724⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2941 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, -18, 6), (-6, -6,
    -17), (-18, 1, 6)), 0xd8, 0x14a58, 0, 0x17106cd944922270ae86a6c1d9bd786b4c5cea⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2942 : MoveTable := (.node moves6Part2940 moves6Part2941)
/-- Generated certificate helper. -/
noncomputable def moves6Part2943 : MoveTable := (.leaf (⟨9, 4, (1, 0, 0), ((1, -6, -18), (6, -17,
    6), (-18, -6, 1)), 0xe4, 0x15119, 0,
    0xafbb2a219d06853b25356ee071a06e714d899⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2944 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, -6, 18), (6, -17,
    -6), (-18, -6, -1)), 0xb1, 0x2a0e1, 0, 0x1e565c5538cc8a425d6a9cb0f358d8233492d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2945 : MoveTable := (.node moves6Part2943 moves6Part2944)
/-- Generated certificate helper. -/
noncomputable def moves6Part2946 : MoveTable := (.node moves6Part2942 moves6Part2945)
/-- Generated certificate helper. -/
noncomputable def moves6Part2947 : MoveTable := (.leaf (⟨6, 2, (1, 0, 0), ((1, 6, -18), (-6, -17,
    -6), (-18, 6, 1)), 0xe4, 0x22343, 0,
    0x22b32009d8b322c093e31da6bc75b53a1be147⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2948 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -6, -18), (6, 17,
    -6), (-18, 6, -1)), 0xe4, 0xd423, 0, 0x15049d000ea78892456f76f73283adc5cb2f26⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2949 : MoveTable := (.node moves6Part2947 moves6Part2948)
/-- Generated certificate helper. -/
noncomputable def moves6Part2950 : MoveTable := (.leaf (⟨3, 4, (1, 0, 0), ((1, 18, -6), (6, -6,
    -17), (-18, -1, -6)), 0x8d, 0x1560c, 0,
    0xaf11d86ba2a39368e82faad6c31e4f0022736⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2951 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((-1, -18, -6), (6, -6,
    17), (-18, -1, 6)), 0xd8, 0x2909c, 0, 0x20a405333e01a9363b23cbda55c2670775d8d9⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2952 : MoveTable := (.node moves6Part2950 moves6Part2951)
/-- Generated certificate helper. -/
noncomputable def moves6Part2953 : MoveTable := (.node moves6Part2949 moves6Part2952)
/-- Generated certificate helper. -/
noncomputable def moves6Part2954 : MoveTable := (.node moves6Part2946 moves6Part2953)
/-- Generated certificate helper. -/
noncomputable def moves6Part2955 : MoveTable := (.leaf (⟨5, 8, (9, 0, 0), ((17, -6, -6), (-6, -18,
    1), (-6, 1, -18)), 0x27,
    0x1ab01, 0, 0x271230c071c2ae8f8515d1a5d12db661b93eb8⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2956 : MoveTable := (.leaf (⟨3, 9, (9, 0, 0), ((17, -6,
    6), (-6, 1, 18), (6, 18, 1)), 0x1b, 0x19aa0, 0, 0x25079c455b4c00f53cd8ec4ba22ad570c76674⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2957 : MoveTable := (.node moves6Part2955 moves6Part2956)
/-- Generated certificate helper. -/
noncomputable def moves6Part2958 : MoveTable := (.leaf (⟨3, 9, (9, 0, 0), ((17, 6, -6), (-6, 18,
    1), (6, 1, 18)), 0x27, 0xb544, 0,
    0x21212de6380ad4ec36e93838eaf843155cba93⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2959 : MoveTable := (.leaf (⟨1, 11, (10, 0, 0), ((-17, -6, -6), (-6,
    18, -1), (-6, -1, 18)), 0x27, 0x14e5, 0, 0x18e289111a66ba9f015701da3ed991b64bea0d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2960 : MoveTable := (.node moves6Part2958 moves6Part2959)
/-- Generated certificate helper. -/
noncomputable def moves6Part2961 : MoveTable := (.node moves6Part2957 moves6Part2960)
/-- Generated certificate helper. -/
noncomputable def moves6Part2962 : MoveTable := (.leaf (⟨7, 15, (14, 0, 0), ((15, 10, 6), (-10, 6,
    15), (-6, 15, -10)), 0x4b, 0x3a8c,
    0, 0x47d3578b868f0553b2a8c82425c9ba36667a3⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2963 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, 6, -10), (-6,
    -10, -15), (-10, 15, -6)), 0x6c, 0xa760, 0, 0x6ad26d79401542c812e0f98be66a359dd89dc⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2964 : MoveTable := (.node moves6Part2962 moves6Part2963)
/-- Generated certificate helper. -/
noncomputable def moves6Part2965 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, -6, 10), (-10,
    -15, 6), (6, -10, -15)), 0x63, 0x3529, 0,
    0x26c898edd556d2e8901d04ebe372c272e3478⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2966 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -10, -6), (-10,
    -6, -15), (-6, -15, 10)), 0xe1, 0x3855, 0, 0x477d037c2dba41945da6a0b45d3e4a041f72c⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2967 : MoveTable := (.node moves6Part2965 moves6Part2966)
/-- Generated certificate helper. -/
noncomputable def moves6Part2968 : MoveTable := (.node moves6Part2964 moves6Part2967)
/-- Generated certificate helper. -/
noncomputable def moves6Part2969 : MoveTable := (.node moves6Part2961 moves6Part2968)
/-- Generated certificate helper. -/
noncomputable def moves6Part2970 : MoveTable := (.node moves6Part2954 moves6Part2969)
/-- Generated certificate helper. -/
noncomputable def moves6Part2971 : MoveTable := (.leaf (⟨3, 18, (14, 0, 0), ((15, -10, 6), (-6,
    -15, -10), (-10,
    -6, 15)), 0x78, 0x11ac4, 0, 0x143b4b404d6f0215075e4389d22c7f4cd16f8e⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2972 : MoveTable := (.leaf (⟨7, 15, (14,
    0, 0), ((15, 6, 10), (-10, 15, 6), (-6, -10, 15)), 0x63, 0x18561, 0,
    0xe25df546bf0149406aa36a94c9185b8ecb07d⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2973 : MoveTable := (.node moves6Part2971 moves6Part2972)
/-- Generated certificate helper. -/
noncomputable def moves6Part2974 : MoveTable := (.leaf (⟨4, 15, (14, 0, 0), ((15, -6, -10),
    (-10, -15, -6), (-6, 10, -15)), 0xc9, 0x1832a, 0, 0xe20e1eda6aeb56d15300a9772d089272e8d99⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2975 : MoveTable := (.leaf (⟨8, 16, (14, 0, 0), ((15, 10, -6), (-10,
    6, -15), (6, -15, -10)), 0x4b, 0x1888d, 0,
    0xc166f2a159d5a034859127897b37caf06f303⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2976 : MoveTable := (.node moves6Part2974 moves6Part2975)
/-- Generated certificate helper. -/
noncomputable def moves6Part2977 : MoveTable := (.node moves6Part2973 moves6Part2976)
/-- Generated certificate helper. -/
noncomputable def moves6Part2978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2979 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2980 : MoveTable := (.node moves6Part2978 moves6Part2979)
/-- Generated certificate helper. -/
noncomputable def moves6Part2981 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2983 : MoveTable := (.node moves6Part2981 moves6Part2982)
/-- Generated certificate helper. -/
noncomputable def moves6Part2984 : MoveTable := (.node moves6Part2980 moves6Part2983)
/-- Generated certificate helper. -/
noncomputable def moves6Part2985 : MoveTable := (.node moves6Part2977 moves6Part2984)
/-- Generated certificate helper. -/
noncomputable def moves6Part2986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2987 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2988 : MoveTable := (.node moves6Part2986 moves6Part2987)
/-- Generated certificate helper. -/
noncomputable def moves6Part2989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2990 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2991 : MoveTable := (.node moves6Part2989 moves6Part2990)
/-- Generated certificate helper. -/
noncomputable def moves6Part2992 : MoveTable := (.node moves6Part2988 moves6Part2991)
/-- Generated certificate helper. -/
noncomputable def moves6Part2993 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2995 : MoveTable := (.node moves6Part2993 moves6Part2994)
/-- Generated certificate helper. -/
noncomputable def moves6Part2996 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2997 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part2998 : MoveTable := (.node moves6Part2996 moves6Part2997)
/-- Generated certificate helper. -/
noncomputable def moves6Part2999 : MoveTable := (.node moves6Part2995 moves6Part2998)
/-- Generated certificate helper. -/
noncomputable def moves6Part3000 : MoveTable := (.node moves6Part2992 moves6Part2999)
/-- Generated certificate helper. -/
noncomputable def moves6Part3001 : MoveTable := (.node moves6Part2985 moves6Part3000)
/-- Generated certificate helper. -/
noncomputable def moves6Part3002 : MoveTable := (.node moves6Part2970 moves6Part3001)
/-- Generated certificate helper. -/
noncomputable def moves6Part3003 : MoveTable := (.leaf (⟨0, 3, (18, 0, 0), ((21, 20, 0), (-20,
    21, 0), (0, 0, 29)), 0x1e, 0x25650, 0x815c84924f9b00152cc76c443, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3004 : MoveTable := (.leaf (⟨0, 3, (18, 0,
    0), ((21, 0, 20), (-20, 0, 21), (0, 29, 0)), 0x36, 0x2c2c2, 0x225f22c10e981813354258cf1, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3005 : MoveTable := (.node moves6Part3003 moves6Part3004)
/-- Generated certificate helper. -/
noncomputable def moves6Part3006 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21, 0, 20), (0, 29,
    0), (-20, 0, -21)), 0x39, 0x2c688,
    0x83960626262b472990ea0a1e2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3007 : MoveTable := (.leaf (⟨7, 1, (11, 0, 0), ((-21, 20, 0), (0, 0,
    29), (-20,
    -21, 0)), 0x2d, 0x254c1, 0x4b0d17400b28db23866f20948, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3008 : MoveTable := (.node moves6Part3006 moves6Part3007)
/-- Generated certificate helper. -/
noncomputable def moves6Part3009 : MoveTable := (.node moves6Part3005 moves6Part3008)
/-- Generated certificate helper. -/
noncomputable def moves6Part3010 : MoveTable := (.leaf (⟨5, 8, (10,
    0, 0), ((3, 24, 16), (-16, -12, 21), (24, -11, 12)), 0x36, 0x851d,
    0x920d1480236926a71d857c04b, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3011 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, 24, -16), (24,
    -11, -12),
    (16, 12, 21)), 0x93, 0x10665, 0x38cab9a45003d12230cd8b941, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3012 : MoveTable := (.node moves6Part3010 moves6Part3011)
/-- Generated certificate helper. -/
noncomputable def moves6Part3013 : MoveTable := (.leaf (⟨5, 5, (10, 0,
    0), ((3, 16, 24), (24, 12, -11), (-16, 21, -12)), 0x2d, 0x8ae2, 0x128c443d83838298ca602aced,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3014 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, 16, -24), (16,
    -21, -12), (24, 12, 11)), 0xe1, 0xbb10,
    0x35ca3aca67c9029c09148583, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3015 : MoveTable := (.node moves6Part3013 moves6Part3014)
/-- Generated certificate helper. -/
noncomputable def moves6Part3016 : MoveTable := (.node moves6Part3012 moves6Part3015)
/-- Generated certificate helper. -/
noncomputable def moves6Part3017 : MoveTable := (.node moves6Part3009 moves6Part3016)
/-- Generated certificate helper. -/
noncomputable def moves6Part3018 : MoveTable := (.leaf (⟨9, 4, (10, 0, 0), ((3, -16,
    24), (24, -12, -11), (16, 21, 12)), 0x87, 0x22ec, 0x4ce0219d65021f23448a605ae, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3019 : MoveTable := (.leaf (⟨9, 10, (19, 0, 0), ((-3, 16, 24), (24,
    -12, 11), (-16, -21, 12)), 0x87, 0x13305,
    0x1852523d8b519b3701023c232, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3020 : MoveTable := (.node moves6Part3018 moves6Part3019)
/-- Generated certificate helper. -/
noncomputable def moves6Part3021 : MoveTable := (.leaf (⟨10, 6, (10, 0, 0), ((3, -24, 16), (16,
    -12,
    -21), (24, 11, 12)), 0xc9, 0x19942, 0x59cc56814e7a2422266c80e21, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3022 : MoveTable := (.leaf (⟨9, 10, (19, 0,
    0), ((-3, 24, 16), (24, 11, -12), (-16, 12, -21)), 0x93, 0x1a868, 0x7916c08ca9534d341dd104850,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3023 : MoveTable := (.node moves6Part3021 moves6Part3022)
/-- Generated certificate helper. -/
noncomputable def moves6Part3024 : MoveTable := (.node moves6Part3020 moves6Part3023)
/-- Generated certificate helper. -/
noncomputable def moves6Part3025 : MoveTable := (.leaf (⟨11, 14, (8, 0, 0), ((11, -24, -12), (-12,
    -16, 21), (-24, -3,
    -16)), 0xe4, 0x56a1, 0x50e684b0262c9cd5bc5088087, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3026 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, 24,
    -12), (-24, -3, 16), (12, 16, 21)), 0xd8, 0x29503, 0x2b8485022b9858f6a64624067, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3027 : MoveTable := (.node moves6Part3025 moves6Part3026)
/-- Generated certificate helper. -/
noncomputable def moves6Part3028 : MoveTable := (.leaf (⟨11, 12, (8, 0, 0), ((11, -12, -24), (-24,
    -16, -3), (-12, 21, -16)), 0xe4, 0x21685,
    0x8a8643250e3cdf003161915a2, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3029 : MoveTable := (.leaf (⟨4, 14, (8, 0, 0), ((11, -12, 24), (-12,
    21, 16),
    (-24, -16, 3)), 0x72, 0x545c, 0x9a9030a4cc715b28888b3bc10, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3030 : MoveTable := (.node moves6Part3028 moves6Part3029)
/-- Generated certificate helper. -/
noncomputable def moves6Part3031 : MoveTable := (.node moves6Part3027 moves6Part3030)
/-- Generated certificate helper. -/
noncomputable def moves6Part3032 : MoveTable := (.node moves6Part3024 moves6Part3031)
/-- Generated certificate helper. -/
noncomputable def moves6Part3033 : MoveTable := (.node moves6Part3017 moves6Part3032)
/-- Generated certificate helper. -/
noncomputable def moves6Part3034 : MoveTable := (.leaf (⟨4, 18, (21, 0, 0), ((-11, -12, 24), (-24,
    16, -3), (12, 21, 16)), 0xe4,
    0xd898, 0x2971715029b02f911a349cd0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3035 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -12, -24),
    (-24,
    16, 3), (-12, -21, 16)), 0xe4, 0x22ac8, 0x191326ad419b2002b851321e7, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3036 : MoveTable := (.node moves6Part3034 moves6Part3035)
/-- Generated certificate helper. -/
noncomputable def moves6Part3037 : MoveTable := (.leaf (⟨4,
    14, (8, 0, 0), ((11, 24, -12), (-12, 16, 21), (-24, 3, -16)), 0x4e, 0x282a3,
    0x4858654c68734b221e201416f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3038 : MoveTable := (.leaf (⟨10, 19, (21, 0, 0), ((-11, -24, -12),
    (-24, 3, 16),
    (-12, 16, -21)), 0xd8, 0x14741, 0x5b42a20e499c180118af71e28, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3039 : MoveTable := (.node moves6Part3037 moves6Part3038)
/-- Generated certificate helper. -/
noncomputable def moves6Part3040 : MoveTable := (.node moves6Part3036 moves6Part3039)
/-- Generated certificate helper. -/
noncomputable def moves6Part3041 : MoveTable := (.leaf (⟨6,
    25, (18, 0, 0), ((21, -16, -12), (12, 24, -11), (16, 3, 24)), 0x87, 0x232a8,
    0x8948a688064386183e7259d2c, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3042 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, 16, -12), (-12,
    -24,
    -11), (16, 3, -24)), 0x78, 0x1d508, 0x38c31590ad9240283dcc32a68, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3043 : MoveTable := (.node moves6Part3041 moves6Part3042)
/-- Generated certificate helper. -/
noncomputable def moves6Part3044 : MoveTable := (.leaf (⟨6, 25,
    (18, 0, 0), ((21, -12, -16), (12, -11, 24), (16, 24, 3)), 0x93, 0x1c445,
    0x134c02c54440dc19ae097b247, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3045 : MoveTable := (.leaf (⟨2, 21, (18, 0, 0), ((21, -12, 16), (-16,
    -24, 3),
    (12, -11, -24)), 0x36, 0x2205d, 0x3c161230a60284f4c51273473, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3046 : MoveTable := (.node moves6Part3044 moves6Part3045)
/-- Generated certificate helper. -/
noncomputable def moves6Part3047 : MoveTable := (.node moves6Part3043 moves6Part3046)
/-- Generated certificate helper. -/
noncomputable def moves6Part3048 : MoveTable := (.node moves6Part3040 moves6Part3047)
/-- Generated certificate helper. -/
noncomputable def moves6Part3049 : MoveTable := (.leaf (⟨8, 24, (11, 0, 0), ((-21, -12, 16), (-12,
    -11, -24), (16, -24, 3)), 0x6c, 0x2b881,
    0x22da519e219012271a137a18a, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3050 : MoveTable := (.leaf (⟨11, 27, (18, 0, 0), ((21, 12, 16), (16,
    -24, -3),
    (12, 11, -24)), 0xc9, 0x15843, 0x10e000a58724cc82be325356e, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3051 : MoveTable := (.node moves6Part3049 moves6Part3050)
/-- Generated certificate helper. -/
noncomputable def moves6Part3052 : MoveTable := (.leaf (⟨2, 21, (18,
    0, 0), ((21, 16, -12), (-16, 3, -24), (12, -24, -11)), 0x1e, 0x1422b,
    0x610c581c2b0094f439238ce4d, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3053 : MoveTable := (.leaf (⟨11, 25, (18, 0, 0), ((21, 16, 12), (12,
    -24, 11),
    (16, -3, -24)), 0xd2, 0x23151, 0x510b13004d08dc8624eb94df0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3054 : MoveTable := (.node moves6Part3052 moves6Part3053)
/-- Generated certificate helper. -/
noncomputable def moves6Part3055 : MoveTable := (.node moves6Part3051 moves6Part3054)
/-- Generated certificate helper. -/
noncomputable def moves6Part3056 : MoveTable := (.leaf (⟨10,
    28, (0, 13, 0), ((29, 0, 0), (0, -20, 21), (0, 21, 20)), 0x4e, 0x2521a,
    0x94e1101067118256290e6ad2f, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3057 : MoveTable := (.leaf (⟨10, 28, (0, 18, 0), ((29, 0, 0), (0, 21,
    -20), (0,
    20, 21)), 0x72, 0x2c053, 0x200e39ca30104c54358953dcb, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3058 : MoveTable := (.node moves6Part3056 moves6Part3057)
/-- Generated certificate helper. -/
noncomputable def moves6Part3059 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3061 : MoveTable := (.node moves6Part3059 moves6Part3060)
/-- Generated certificate helper. -/
noncomputable def moves6Part3062 : MoveTable := (.node moves6Part3058 moves6Part3061)
/-- Generated certificate helper. -/
noncomputable def moves6Part3063 : MoveTable := (.node moves6Part3055 moves6Part3062)
/-- Generated certificate helper. -/
noncomputable def moves6Part3064 : MoveTable := (.node moves6Part3048 moves6Part3063)
/-- Generated certificate helper. -/
noncomputable def moves6Part3065 : MoveTable := (.node moves6Part3033 moves6Part3064)
/-- Generated certificate helper. -/
noncomputable def moves6Part3066 : MoveTable := (.node moves6Part3002 moves6Part3065)
/-- Generated certificate helper. -/
noncomputable def moves6Part3067 : MoveTable := (.node moves6Part2939 moves6Part3066)
/-- Generated certificate helper. -/
noncomputable def moves6Part3068 : MoveTable := (.node moves6Part2812 moves6Part3067)
/-- Generated certificate helper. -/
noncomputable def moves6Part3069 : MoveTable := (.node moves6Part2557 moves6Part3068)
/-- Generated certificate helper. -/
noncomputable def moves6Part3070 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3071 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3072 : MoveTable := (.node moves6Part3070 moves6Part3071)
/-- Generated certificate helper. -/
noncomputable def moves6Part3073 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3074 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3075 : MoveTable := (.node moves6Part3073 moves6Part3074)
/-- Generated certificate helper. -/
noncomputable def moves6Part3076 : MoveTable := (.node moves6Part3072 moves6Part3075)
/-- Generated certificate helper. -/
noncomputable def moves6Part3077 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3078 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3079 : MoveTable := (.node moves6Part3077 moves6Part3078)
/-- Generated certificate helper. -/
noncomputable def moves6Part3080 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3081 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3082 : MoveTable := (.node moves6Part3080 moves6Part3081)
/-- Generated certificate helper. -/
noncomputable def moves6Part3083 : MoveTable := (.node moves6Part3079 moves6Part3082)
/-- Generated certificate helper. -/
noncomputable def moves6Part3084 : MoveTable := (.node moves6Part3076 moves6Part3083)
/-- Generated certificate helper. -/
noncomputable def moves6Part3085 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3086 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3087 : MoveTable := (.node moves6Part3085 moves6Part3086)
/-- Generated certificate helper. -/
noncomputable def moves6Part3088 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3089 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3090 : MoveTable := (.node moves6Part3088 moves6Part3089)
/-- Generated certificate helper. -/
noncomputable def moves6Part3091 : MoveTable := (.node moves6Part3087 moves6Part3090)
/-- Generated certificate helper. -/
noncomputable def moves6Part3092 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3093 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3094 : MoveTable := (.node moves6Part3092 moves6Part3093)
/-- Generated certificate helper. -/
noncomputable def moves6Part3095 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3096 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3097 : MoveTable := (.node moves6Part3095 moves6Part3096)
/-- Generated certificate helper. -/
noncomputable def moves6Part3098 : MoveTable := (.node moves6Part3094 moves6Part3097)
/-- Generated certificate helper. -/
noncomputable def moves6Part3099 : MoveTable := (.node moves6Part3091 moves6Part3098)
/-- Generated certificate helper. -/
noncomputable def moves6Part3100 : MoveTable := (.node moves6Part3084 moves6Part3099)
/-- Generated certificate helper. -/
noncomputable def moves6Part3101 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3102 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3103 : MoveTable := (.node moves6Part3101 moves6Part3102)
/-- Generated certificate helper. -/
noncomputable def moves6Part3104 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3105 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3106 : MoveTable := (.node moves6Part3104 moves6Part3105)
/-- Generated certificate helper. -/
noncomputable def moves6Part3107 : MoveTable := (.node moves6Part3103 moves6Part3106)
/-- Generated certificate helper. -/
noncomputable def moves6Part3108 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3109 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3110 : MoveTable := (.node moves6Part3108 moves6Part3109)
/-- Generated certificate helper. -/
noncomputable def moves6Part3111 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3112 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3113 : MoveTable := (.node moves6Part3111 moves6Part3112)
/-- Generated certificate helper. -/
noncomputable def moves6Part3114 : MoveTable := (.node moves6Part3110 moves6Part3113)
/-- Generated certificate helper. -/
noncomputable def moves6Part3115 : MoveTable := (.node moves6Part3107 moves6Part3114)
/-- Generated certificate helper. -/
noncomputable def moves6Part3116 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3117 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3118 : MoveTable := (.node moves6Part3116 moves6Part3117)
/-- Generated certificate helper. -/
noncomputable def moves6Part3119 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3120 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3121 : MoveTable := (.node moves6Part3119 moves6Part3120)
/-- Generated certificate helper. -/
noncomputable def moves6Part3122 : MoveTable := (.node moves6Part3118 moves6Part3121)
/-- Generated certificate helper. -/
noncomputable def moves6Part3123 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3124 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3125 : MoveTable := (.node moves6Part3123 moves6Part3124)
/-- Generated certificate helper. -/
noncomputable def moves6Part3126 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3127 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3128 : MoveTable := (.node moves6Part3126 moves6Part3127)
/-- Generated certificate helper. -/
noncomputable def moves6Part3129 : MoveTable := (.node moves6Part3125 moves6Part3128)
/-- Generated certificate helper. -/
noncomputable def moves6Part3130 : MoveTable := (.node moves6Part3122 moves6Part3129)
/-- Generated certificate helper. -/
noncomputable def moves6Part3131 : MoveTable := (.node moves6Part3115 moves6Part3130)
/-- Generated certificate helper. -/
noncomputable def moves6Part3132 : MoveTable := (.node moves6Part3100 moves6Part3131)
/-- Generated certificate helper. -/
noncomputable def moves6Part3133 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3134 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3135 : MoveTable := (.node moves6Part3133 moves6Part3134)
/-- Generated certificate helper. -/
noncomputable def moves6Part3136 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3137 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3138 : MoveTable := (.node moves6Part3136 moves6Part3137)
/-- Generated certificate helper. -/
noncomputable def moves6Part3139 : MoveTable := (.node moves6Part3135 moves6Part3138)
/-- Generated certificate helper. -/
noncomputable def moves6Part3140 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3141 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3142 : MoveTable := (.node moves6Part3140 moves6Part3141)
/-- Generated certificate helper. -/
noncomputable def moves6Part3143 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3144 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3145 : MoveTable := (.node moves6Part3143 moves6Part3144)
/-- Generated certificate helper. -/
noncomputable def moves6Part3146 : MoveTable := (.node moves6Part3142 moves6Part3145)
/-- Generated certificate helper. -/
noncomputable def moves6Part3147 : MoveTable := (.node moves6Part3139 moves6Part3146)
/-- Generated certificate helper. -/
noncomputable def moves6Part3148 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3149 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3150 : MoveTable := (.node moves6Part3148 moves6Part3149)
/-- Generated certificate helper. -/
noncomputable def moves6Part3151 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3152 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3153 : MoveTable := (.node moves6Part3151 moves6Part3152)
/-- Generated certificate helper. -/
noncomputable def moves6Part3154 : MoveTable := (.node moves6Part3150 moves6Part3153)
/-- Generated certificate helper. -/
noncomputable def moves6Part3155 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3156 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3157 : MoveTable := (.node moves6Part3155 moves6Part3156)
/-- Generated certificate helper. -/
noncomputable def moves6Part3158 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3159 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3160 : MoveTable := (.node moves6Part3158 moves6Part3159)
/-- Generated certificate helper. -/
noncomputable def moves6Part3161 : MoveTable := (.node moves6Part3157 moves6Part3160)
/-- Generated certificate helper. -/
noncomputable def moves6Part3162 : MoveTable := (.node moves6Part3154 moves6Part3161)
/-- Generated certificate helper. -/
noncomputable def moves6Part3163 : MoveTable := (.node moves6Part3147 moves6Part3162)
/-- Generated certificate helper. -/
noncomputable def moves6Part3164 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3165 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3166 : MoveTable := (.node moves6Part3164 moves6Part3165)
/-- Generated certificate helper. -/
noncomputable def moves6Part3167 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3168 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3169 : MoveTable := (.node moves6Part3167 moves6Part3168)
/-- Generated certificate helper. -/
noncomputable def moves6Part3170 : MoveTable := (.node moves6Part3166 moves6Part3169)
/-- Generated certificate helper. -/
noncomputable def moves6Part3171 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3172 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3173 : MoveTable := (.node moves6Part3171 moves6Part3172)
/-- Generated certificate helper. -/
noncomputable def moves6Part3174 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3175 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3176 : MoveTable := (.node moves6Part3174 moves6Part3175)
/-- Generated certificate helper. -/
noncomputable def moves6Part3177 : MoveTable := (.node moves6Part3173 moves6Part3176)
/-- Generated certificate helper. -/
noncomputable def moves6Part3178 : MoveTable := (.node moves6Part3170 moves6Part3177)
/-- Generated certificate helper. -/
noncomputable def moves6Part3179 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3180 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3181 : MoveTable := (.node moves6Part3179 moves6Part3180)
/-- Generated certificate helper. -/
noncomputable def moves6Part3182 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3183 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3184 : MoveTable := (.node moves6Part3182 moves6Part3183)
/-- Generated certificate helper. -/
noncomputable def moves6Part3185 : MoveTable := (.node moves6Part3181 moves6Part3184)
/-- Generated certificate helper. -/
noncomputable def moves6Part3186 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3187 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3188 : MoveTable := (.node moves6Part3186 moves6Part3187)
/-- Generated certificate helper. -/
noncomputable def moves6Part3189 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3190 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3191 : MoveTable := (.node moves6Part3189 moves6Part3190)
/-- Generated certificate helper. -/
noncomputable def moves6Part3192 : MoveTable := (.node moves6Part3188 moves6Part3191)
/-- Generated certificate helper. -/
noncomputable def moves6Part3193 : MoveTable := (.node moves6Part3185 moves6Part3192)
/-- Generated certificate helper. -/
noncomputable def moves6Part3194 : MoveTable := (.node moves6Part3178 moves6Part3193)
/-- Generated certificate helper. -/
noncomputable def moves6Part3195 : MoveTable := (.node moves6Part3163 moves6Part3194)
/-- Generated certificate helper. -/
noncomputable def moves6Part3196 : MoveTable := (.node moves6Part3132 moves6Part3195)
/-- Generated certificate helper. -/
noncomputable def moves6Part3197 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3198 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3199 : MoveTable := (.node moves6Part3197 moves6Part3198)
/-- Generated certificate helper. -/
noncomputable def moves6Part3200 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3201 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3202 : MoveTable := (.node moves6Part3200 moves6Part3201)
/-- Generated certificate helper. -/
noncomputable def moves6Part3203 : MoveTable := (.node moves6Part3199 moves6Part3202)
/-- Generated certificate helper. -/
noncomputable def moves6Part3204 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3205 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3206 : MoveTable := (.node moves6Part3204 moves6Part3205)
/-- Generated certificate helper. -/
noncomputable def moves6Part3207 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3208 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3209 : MoveTable := (.node moves6Part3207 moves6Part3208)
/-- Generated certificate helper. -/
noncomputable def moves6Part3210 : MoveTable := (.node moves6Part3206 moves6Part3209)
/-- Generated certificate helper. -/
noncomputable def moves6Part3211 : MoveTable := (.node moves6Part3203 moves6Part3210)
/-- Generated certificate helper. -/
noncomputable def moves6Part3212 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3213 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3214 : MoveTable := (.node moves6Part3212 moves6Part3213)
/-- Generated certificate helper. -/
noncomputable def moves6Part3215 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3216 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3217 : MoveTable := (.node moves6Part3215 moves6Part3216)
/-- Generated certificate helper. -/
noncomputable def moves6Part3218 : MoveTable := (.node moves6Part3214 moves6Part3217)
/-- Generated certificate helper. -/
noncomputable def moves6Part3219 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3220 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3221 : MoveTable := (.node moves6Part3219 moves6Part3220)
/-- Generated certificate helper. -/
noncomputable def moves6Part3222 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3223 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3224 : MoveTable := (.node moves6Part3222 moves6Part3223)
/-- Generated certificate helper. -/
noncomputable def moves6Part3225 : MoveTable := (.node moves6Part3221 moves6Part3224)
/-- Generated certificate helper. -/
noncomputable def moves6Part3226 : MoveTable := (.node moves6Part3218 moves6Part3225)
/-- Generated certificate helper. -/
noncomputable def moves6Part3227 : MoveTable := (.node moves6Part3211 moves6Part3226)
/-- Generated certificate helper. -/
noncomputable def moves6Part3228 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3229 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3230 : MoveTable := (.node moves6Part3228 moves6Part3229)
/-- Generated certificate helper. -/
noncomputable def moves6Part3231 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3232 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3233 : MoveTable := (.node moves6Part3231 moves6Part3232)
/-- Generated certificate helper. -/
noncomputable def moves6Part3234 : MoveTable := (.node moves6Part3230 moves6Part3233)
/-- Generated certificate helper. -/
noncomputable def moves6Part3235 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3236 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3237 : MoveTable := (.node moves6Part3235 moves6Part3236)
/-- Generated certificate helper. -/
noncomputable def moves6Part3238 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3239 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3240 : MoveTable := (.node moves6Part3238 moves6Part3239)
/-- Generated certificate helper. -/
noncomputable def moves6Part3241 : MoveTable := (.node moves6Part3237 moves6Part3240)
/-- Generated certificate helper. -/
noncomputable def moves6Part3242 : MoveTable := (.node moves6Part3234 moves6Part3241)
/-- Generated certificate helper. -/
noncomputable def moves6Part3243 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3244 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3245 : MoveTable := (.node moves6Part3243 moves6Part3244)
/-- Generated certificate helper. -/
noncomputable def moves6Part3246 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3247 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3248 : MoveTable := (.node moves6Part3246 moves6Part3247)
/-- Generated certificate helper. -/
noncomputable def moves6Part3249 : MoveTable := (.node moves6Part3245 moves6Part3248)
/-- Generated certificate helper. -/
noncomputable def moves6Part3250 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3251 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3252 : MoveTable := (.node moves6Part3250 moves6Part3251)
/-- Generated certificate helper. -/
noncomputable def moves6Part3253 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3254 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3255 : MoveTable := (.node moves6Part3253 moves6Part3254)
/-- Generated certificate helper. -/
noncomputable def moves6Part3256 : MoveTable := (.node moves6Part3252 moves6Part3255)
/-- Generated certificate helper. -/
noncomputable def moves6Part3257 : MoveTable := (.node moves6Part3249 moves6Part3256)
/-- Generated certificate helper. -/
noncomputable def moves6Part3258 : MoveTable := (.node moves6Part3242 moves6Part3257)
/-- Generated certificate helper. -/
noncomputable def moves6Part3259 : MoveTable := (.node moves6Part3227 moves6Part3258)
/-- Generated certificate helper. -/
noncomputable def moves6Part3260 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3261 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3262 : MoveTable := (.node moves6Part3260 moves6Part3261)
/-- Generated certificate helper. -/
noncomputable def moves6Part3263 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3264 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3265 : MoveTable := (.node moves6Part3263 moves6Part3264)
/-- Generated certificate helper. -/
noncomputable def moves6Part3266 : MoveTable := (.node moves6Part3262 moves6Part3265)
/-- Generated certificate helper. -/
noncomputable def moves6Part3267 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3268 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3269 : MoveTable := (.node moves6Part3267 moves6Part3268)
/-- Generated certificate helper. -/
noncomputable def moves6Part3270 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3271 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3272 : MoveTable := (.node moves6Part3270 moves6Part3271)
/-- Generated certificate helper. -/
noncomputable def moves6Part3273 : MoveTable := (.node moves6Part3269 moves6Part3272)
/-- Generated certificate helper. -/
noncomputable def moves6Part3274 : MoveTable := (.node moves6Part3266 moves6Part3273)
/-- Generated certificate helper. -/
noncomputable def moves6Part3275 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3276 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3277 : MoveTable := (.node moves6Part3275 moves6Part3276)
/-- Generated certificate helper. -/
noncomputable def moves6Part3278 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3279 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3280 : MoveTable := (.node moves6Part3278 moves6Part3279)
/-- Generated certificate helper. -/
noncomputable def moves6Part3281 : MoveTable := (.node moves6Part3277 moves6Part3280)
/-- Generated certificate helper. -/
noncomputable def moves6Part3282 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3283 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3284 : MoveTable := (.node moves6Part3282 moves6Part3283)
/-- Generated certificate helper. -/
noncomputable def moves6Part3285 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3286 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3287 : MoveTable := (.node moves6Part3285 moves6Part3286)
/-- Generated certificate helper. -/
noncomputable def moves6Part3288 : MoveTable := (.node moves6Part3284 moves6Part3287)
/-- Generated certificate helper. -/
noncomputable def moves6Part3289 : MoveTable := (.node moves6Part3281 moves6Part3288)
/-- Generated certificate helper. -/
noncomputable def moves6Part3290 : MoveTable := (.node moves6Part3274 moves6Part3289)
/-- Generated certificate helper. -/
noncomputable def moves6Part3291 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3292 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3293 : MoveTable := (.node moves6Part3291 moves6Part3292)
/-- Generated certificate helper. -/
noncomputable def moves6Part3294 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3295 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3296 : MoveTable := (.node moves6Part3294 moves6Part3295)
/-- Generated certificate helper. -/
noncomputable def moves6Part3297 : MoveTable := (.node moves6Part3293 moves6Part3296)
/-- Generated certificate helper. -/
noncomputable def moves6Part3298 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3299 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3300 : MoveTable := (.node moves6Part3298 moves6Part3299)
/-- Generated certificate helper. -/
noncomputable def moves6Part3301 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3302 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3303 : MoveTable := (.node moves6Part3301 moves6Part3302)
/-- Generated certificate helper. -/
noncomputable def moves6Part3304 : MoveTable := (.node moves6Part3300 moves6Part3303)
/-- Generated certificate helper. -/
noncomputable def moves6Part3305 : MoveTable := (.node moves6Part3297 moves6Part3304)
/-- Generated certificate helper. -/
noncomputable def moves6Part3306 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3307 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3308 : MoveTable := (.node moves6Part3306 moves6Part3307)
/-- Generated certificate helper. -/
noncomputable def moves6Part3309 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3310 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3311 : MoveTable := (.node moves6Part3309 moves6Part3310)
/-- Generated certificate helper. -/
noncomputable def moves6Part3312 : MoveTable := (.node moves6Part3308 moves6Part3311)
/-- Generated certificate helper. -/
noncomputable def moves6Part3313 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3314 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3315 : MoveTable := (.node moves6Part3313 moves6Part3314)
/-- Generated certificate helper. -/
noncomputable def moves6Part3316 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3317 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3318 : MoveTable := (.node moves6Part3316 moves6Part3317)
/-- Generated certificate helper. -/
noncomputable def moves6Part3319 : MoveTable := (.node moves6Part3315 moves6Part3318)
/-- Generated certificate helper. -/
noncomputable def moves6Part3320 : MoveTable := (.node moves6Part3312 moves6Part3319)
/-- Generated certificate helper. -/
noncomputable def moves6Part3321 : MoveTable := (.node moves6Part3305 moves6Part3320)
/-- Generated certificate helper. -/
noncomputable def moves6Part3322 : MoveTable := (.node moves6Part3290 moves6Part3321)
/-- Generated certificate helper. -/
noncomputable def moves6Part3323 : MoveTable := (.node moves6Part3259 moves6Part3322)
/-- Generated certificate helper. -/
noncomputable def moves6Part3324 : MoveTable := (.node moves6Part3196 moves6Part3323)
/-- Generated certificate helper. -/
noncomputable def moves6Part3325 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3326 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3327 : MoveTable := (.node moves6Part3325 moves6Part3326)
/-- Generated certificate helper. -/
noncomputable def moves6Part3328 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3329 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3330 : MoveTable := (.node moves6Part3328 moves6Part3329)
/-- Generated certificate helper. -/
noncomputable def moves6Part3331 : MoveTable := (.node moves6Part3327 moves6Part3330)
/-- Generated certificate helper. -/
noncomputable def moves6Part3332 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3333 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3334 : MoveTable := (.node moves6Part3332 moves6Part3333)
/-- Generated certificate helper. -/
noncomputable def moves6Part3335 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3336 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3337 : MoveTable := (.node moves6Part3335 moves6Part3336)
/-- Generated certificate helper. -/
noncomputable def moves6Part3338 : MoveTable := (.node moves6Part3334 moves6Part3337)
/-- Generated certificate helper. -/
noncomputable def moves6Part3339 : MoveTable := (.node moves6Part3331 moves6Part3338)
/-- Generated certificate helper. -/
noncomputable def moves6Part3340 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3341 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3342 : MoveTable := (.node moves6Part3340 moves6Part3341)
/-- Generated certificate helper. -/
noncomputable def moves6Part3343 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3344 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3345 : MoveTable := (.node moves6Part3343 moves6Part3344)
/-- Generated certificate helper. -/
noncomputable def moves6Part3346 : MoveTable := (.node moves6Part3342 moves6Part3345)
/-- Generated certificate helper. -/
noncomputable def moves6Part3347 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3348 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3349 : MoveTable := (.node moves6Part3347 moves6Part3348)
/-- Generated certificate helper. -/
noncomputable def moves6Part3350 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3351 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3352 : MoveTable := (.node moves6Part3350 moves6Part3351)
/-- Generated certificate helper. -/
noncomputable def moves6Part3353 : MoveTable := (.node moves6Part3349 moves6Part3352)
/-- Generated certificate helper. -/
noncomputable def moves6Part3354 : MoveTable := (.node moves6Part3346 moves6Part3353)
/-- Generated certificate helper. -/
noncomputable def moves6Part3355 : MoveTable := (.node moves6Part3339 moves6Part3354)
/-- Generated certificate helper. -/
noncomputable def moves6Part3356 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3357 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3358 : MoveTable := (.node moves6Part3356 moves6Part3357)
/-- Generated certificate helper. -/
noncomputable def moves6Part3359 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3360 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3361 : MoveTable := (.node moves6Part3359 moves6Part3360)
/-- Generated certificate helper. -/
noncomputable def moves6Part3362 : MoveTable := (.node moves6Part3358 moves6Part3361)
/-- Generated certificate helper. -/
noncomputable def moves6Part3363 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3364 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3365 : MoveTable := (.node moves6Part3363 moves6Part3364)
/-- Generated certificate helper. -/
noncomputable def moves6Part3366 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3367 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3368 : MoveTable := (.node moves6Part3366 moves6Part3367)
/-- Generated certificate helper. -/
noncomputable def moves6Part3369 : MoveTable := (.node moves6Part3365 moves6Part3368)
/-- Generated certificate helper. -/
noncomputable def moves6Part3370 : MoveTable := (.node moves6Part3362 moves6Part3369)
/-- Generated certificate helper. -/
noncomputable def moves6Part3371 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3372 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3373 : MoveTable := (.node moves6Part3371 moves6Part3372)
/-- Generated certificate helper. -/
noncomputable def moves6Part3374 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3375 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3376 : MoveTable := (.node moves6Part3374 moves6Part3375)
/-- Generated certificate helper. -/
noncomputable def moves6Part3377 : MoveTable := (.node moves6Part3373 moves6Part3376)
/-- Generated certificate helper. -/
noncomputable def moves6Part3378 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3379 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3380 : MoveTable := (.node moves6Part3378 moves6Part3379)
/-- Generated certificate helper. -/
noncomputable def moves6Part3381 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3382 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3383 : MoveTable := (.node moves6Part3381 moves6Part3382)
/-- Generated certificate helper. -/
noncomputable def moves6Part3384 : MoveTable := (.node moves6Part3380 moves6Part3383)
/-- Generated certificate helper. -/
noncomputable def moves6Part3385 : MoveTable := (.node moves6Part3377 moves6Part3384)
/-- Generated certificate helper. -/
noncomputable def moves6Part3386 : MoveTable := (.node moves6Part3370 moves6Part3385)
/-- Generated certificate helper. -/
noncomputable def moves6Part3387 : MoveTable := (.node moves6Part3355 moves6Part3386)
/-- Generated certificate helper. -/
noncomputable def moves6Part3388 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3389 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3390 : MoveTable := (.node moves6Part3388 moves6Part3389)
/-- Generated certificate helper. -/
noncomputable def moves6Part3391 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3392 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3393 : MoveTable := (.node moves6Part3391 moves6Part3392)
/-- Generated certificate helper. -/
noncomputable def moves6Part3394 : MoveTable := (.node moves6Part3390 moves6Part3393)
/-- Generated certificate helper. -/
noncomputable def moves6Part3395 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3396 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3397 : MoveTable := (.node moves6Part3395 moves6Part3396)
/-- Generated certificate helper. -/
noncomputable def moves6Part3398 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3399 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3400 : MoveTable := (.node moves6Part3398 moves6Part3399)
/-- Generated certificate helper. -/
noncomputable def moves6Part3401 : MoveTable := (.node moves6Part3397 moves6Part3400)
/-- Generated certificate helper. -/
noncomputable def moves6Part3402 : MoveTable := (.node moves6Part3394 moves6Part3401)
/-- Generated certificate helper. -/
noncomputable def moves6Part3403 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3404 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3405 : MoveTable := (.node moves6Part3403 moves6Part3404)
/-- Generated certificate helper. -/
noncomputable def moves6Part3406 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3407 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3408 : MoveTable := (.node moves6Part3406 moves6Part3407)
/-- Generated certificate helper. -/
noncomputable def moves6Part3409 : MoveTable := (.node moves6Part3405 moves6Part3408)
/-- Generated certificate helper. -/
noncomputable def moves6Part3410 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3411 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3412 : MoveTable := (.node moves6Part3410 moves6Part3411)
/-- Generated certificate helper. -/
noncomputable def moves6Part3413 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3414 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3415 : MoveTable := (.node moves6Part3413 moves6Part3414)
/-- Generated certificate helper. -/
noncomputable def moves6Part3416 : MoveTable := (.node moves6Part3412 moves6Part3415)
/-- Generated certificate helper. -/
noncomputable def moves6Part3417 : MoveTable := (.node moves6Part3409 moves6Part3416)
/-- Generated certificate helper. -/
noncomputable def moves6Part3418 : MoveTable := (.node moves6Part3402 moves6Part3417)
/-- Generated certificate helper. -/
noncomputable def moves6Part3419 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3420 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3421 : MoveTable := (.node moves6Part3419 moves6Part3420)
/-- Generated certificate helper. -/
noncomputable def moves6Part3422 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3423 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3424 : MoveTable := (.node moves6Part3422 moves6Part3423)
/-- Generated certificate helper. -/
noncomputable def moves6Part3425 : MoveTable := (.node moves6Part3421 moves6Part3424)
/-- Generated certificate helper. -/
noncomputable def moves6Part3426 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3427 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3428 : MoveTable := (.node moves6Part3426 moves6Part3427)
/-- Generated certificate helper. -/
noncomputable def moves6Part3429 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3430 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3431 : MoveTable := (.node moves6Part3429 moves6Part3430)
/-- Generated certificate helper. -/
noncomputable def moves6Part3432 : MoveTable := (.node moves6Part3428 moves6Part3431)
/-- Generated certificate helper. -/
noncomputable def moves6Part3433 : MoveTable := (.node moves6Part3425 moves6Part3432)
/-- Generated certificate helper. -/
noncomputable def moves6Part3434 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3435 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3436 : MoveTable := (.node moves6Part3434 moves6Part3435)
/-- Generated certificate helper. -/
noncomputable def moves6Part3437 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3438 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3439 : MoveTable := (.node moves6Part3437 moves6Part3438)
/-- Generated certificate helper. -/
noncomputable def moves6Part3440 : MoveTable := (.node moves6Part3436 moves6Part3439)
/-- Generated certificate helper. -/
noncomputable def moves6Part3441 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3442 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3443 : MoveTable := (.node moves6Part3441 moves6Part3442)
/-- Generated certificate helper. -/
noncomputable def moves6Part3444 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3445 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3446 : MoveTable := (.node moves6Part3444 moves6Part3445)
/-- Generated certificate helper. -/
noncomputable def moves6Part3447 : MoveTable := (.node moves6Part3443 moves6Part3446)
/-- Generated certificate helper. -/
noncomputable def moves6Part3448 : MoveTable := (.node moves6Part3440 moves6Part3447)
/-- Generated certificate helper. -/
noncomputable def moves6Part3449 : MoveTable := (.node moves6Part3433 moves6Part3448)
/-- Generated certificate helper. -/
noncomputable def moves6Part3450 : MoveTable := (.node moves6Part3418 moves6Part3449)
/-- Generated certificate helper. -/
noncomputable def moves6Part3451 : MoveTable := (.node moves6Part3387 moves6Part3450)
/-- Generated certificate helper. -/
noncomputable def moves6Part3452 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3453 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3454 : MoveTable := (.node moves6Part3452 moves6Part3453)
/-- Generated certificate helper. -/
noncomputable def moves6Part3455 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3456 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3457 : MoveTable := (.node moves6Part3455 moves6Part3456)
/-- Generated certificate helper. -/
noncomputable def moves6Part3458 : MoveTable := (.node moves6Part3454 moves6Part3457)
/-- Generated certificate helper. -/
noncomputable def moves6Part3459 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3460 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3461 : MoveTable := (.node moves6Part3459 moves6Part3460)
/-- Generated certificate helper. -/
noncomputable def moves6Part3462 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3463 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3464 : MoveTable := (.node moves6Part3462 moves6Part3463)
/-- Generated certificate helper. -/
noncomputable def moves6Part3465 : MoveTable := (.node moves6Part3461 moves6Part3464)
/-- Generated certificate helper. -/
noncomputable def moves6Part3466 : MoveTable := (.node moves6Part3458 moves6Part3465)
/-- Generated certificate helper. -/
noncomputable def moves6Part3467 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3468 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3469 : MoveTable := (.node moves6Part3467 moves6Part3468)
/-- Generated certificate helper. -/
noncomputable def moves6Part3470 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3471 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3472 : MoveTable := (.node moves6Part3470 moves6Part3471)
/-- Generated certificate helper. -/
noncomputable def moves6Part3473 : MoveTable := (.node moves6Part3469 moves6Part3472)
/-- Generated certificate helper. -/
noncomputable def moves6Part3474 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3475 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3476 : MoveTable := (.node moves6Part3474 moves6Part3475)
/-- Generated certificate helper. -/
noncomputable def moves6Part3477 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3478 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3479 : MoveTable := (.node moves6Part3477 moves6Part3478)
/-- Generated certificate helper. -/
noncomputable def moves6Part3480 : MoveTable := (.node moves6Part3476 moves6Part3479)
/-- Generated certificate helper. -/
noncomputable def moves6Part3481 : MoveTable := (.node moves6Part3473 moves6Part3480)
/-- Generated certificate helper. -/
noncomputable def moves6Part3482 : MoveTable := (.node moves6Part3466 moves6Part3481)
/-- Generated certificate helper. -/
noncomputable def moves6Part3483 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3484 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3485 : MoveTable := (.node moves6Part3483 moves6Part3484)
/-- Generated certificate helper. -/
noncomputable def moves6Part3486 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3487 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3488 : MoveTable := (.node moves6Part3486 moves6Part3487)
/-- Generated certificate helper. -/
noncomputable def moves6Part3489 : MoveTable := (.node moves6Part3485 moves6Part3488)
/-- Generated certificate helper. -/
noncomputable def moves6Part3490 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3491 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3492 : MoveTable := (.node moves6Part3490 moves6Part3491)
/-- Generated certificate helper. -/
noncomputable def moves6Part3493 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3494 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3495 : MoveTable := (.node moves6Part3493 moves6Part3494)
/-- Generated certificate helper. -/
noncomputable def moves6Part3496 : MoveTable := (.node moves6Part3492 moves6Part3495)
/-- Generated certificate helper. -/
noncomputable def moves6Part3497 : MoveTable := (.node moves6Part3489 moves6Part3496)
/-- Generated certificate helper. -/
noncomputable def moves6Part3498 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3499 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3500 : MoveTable := (.node moves6Part3498 moves6Part3499)
/-- Generated certificate helper. -/
noncomputable def moves6Part3501 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3502 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3503 : MoveTable := (.node moves6Part3501 moves6Part3502)
/-- Generated certificate helper. -/
noncomputable def moves6Part3504 : MoveTable := (.node moves6Part3500 moves6Part3503)
/-- Generated certificate helper. -/
noncomputable def moves6Part3505 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3506 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3507 : MoveTable := (.node moves6Part3505 moves6Part3506)
/-- Generated certificate helper. -/
noncomputable def moves6Part3508 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3509 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3510 : MoveTable := (.node moves6Part3508 moves6Part3509)
/-- Generated certificate helper. -/
noncomputable def moves6Part3511 : MoveTable := (.node moves6Part3507 moves6Part3510)
/-- Generated certificate helper. -/
noncomputable def moves6Part3512 : MoveTable := (.node moves6Part3504 moves6Part3511)
/-- Generated certificate helper. -/
noncomputable def moves6Part3513 : MoveTable := (.node moves6Part3497 moves6Part3512)
/-- Generated certificate helper. -/
noncomputable def moves6Part3514 : MoveTable := (.node moves6Part3482 moves6Part3513)
/-- Generated certificate helper. -/
noncomputable def moves6Part3515 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3516 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3517 : MoveTable := (.node moves6Part3515 moves6Part3516)
/-- Generated certificate helper. -/
noncomputable def moves6Part3518 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3519 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3520 : MoveTable := (.node moves6Part3518 moves6Part3519)
/-- Generated certificate helper. -/
noncomputable def moves6Part3521 : MoveTable := (.node moves6Part3517 moves6Part3520)
/-- Generated certificate helper. -/
noncomputable def moves6Part3522 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3523 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3524 : MoveTable := (.node moves6Part3522 moves6Part3523)
/-- Generated certificate helper. -/
noncomputable def moves6Part3525 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3526 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3527 : MoveTable := (.node moves6Part3525 moves6Part3526)
/-- Generated certificate helper. -/
noncomputable def moves6Part3528 : MoveTable := (.node moves6Part3524 moves6Part3527)
/-- Generated certificate helper. -/
noncomputable def moves6Part3529 : MoveTable := (.node moves6Part3521 moves6Part3528)
/-- Generated certificate helper. -/
noncomputable def moves6Part3530 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3531 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3532 : MoveTable := (.node moves6Part3530 moves6Part3531)
/-- Generated certificate helper. -/
noncomputable def moves6Part3533 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3534 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3535 : MoveTable := (.node moves6Part3533 moves6Part3534)
/-- Generated certificate helper. -/
noncomputable def moves6Part3536 : MoveTable := (.node moves6Part3532 moves6Part3535)
/-- Generated certificate helper. -/
noncomputable def moves6Part3537 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3538 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3539 : MoveTable := (.node moves6Part3537 moves6Part3538)
/-- Generated certificate helper. -/
noncomputable def moves6Part3540 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3541 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3542 : MoveTable := (.node moves6Part3540 moves6Part3541)
/-- Generated certificate helper. -/
noncomputable def moves6Part3543 : MoveTable := (.node moves6Part3539 moves6Part3542)
/-- Generated certificate helper. -/
noncomputable def moves6Part3544 : MoveTable := (.node moves6Part3536 moves6Part3543)
/-- Generated certificate helper. -/
noncomputable def moves6Part3545 : MoveTable := (.node moves6Part3529 moves6Part3544)
/-- Generated certificate helper. -/
noncomputable def moves6Part3546 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3547 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3548 : MoveTable := (.node moves6Part3546 moves6Part3547)
/-- Generated certificate helper. -/
noncomputable def moves6Part3549 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3550 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3551 : MoveTable := (.node moves6Part3549 moves6Part3550)
/-- Generated certificate helper. -/
noncomputable def moves6Part3552 : MoveTable := (.node moves6Part3548 moves6Part3551)
/-- Generated certificate helper. -/
noncomputable def moves6Part3553 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3554 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3555 : MoveTable := (.node moves6Part3553 moves6Part3554)
/-- Generated certificate helper. -/
noncomputable def moves6Part3556 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3557 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3558 : MoveTable := (.node moves6Part3556 moves6Part3557)
/-- Generated certificate helper. -/
noncomputable def moves6Part3559 : MoveTable := (.node moves6Part3555 moves6Part3558)
/-- Generated certificate helper. -/
noncomputable def moves6Part3560 : MoveTable := (.node moves6Part3552 moves6Part3559)
/-- Generated certificate helper. -/
noncomputable def moves6Part3561 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3562 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3563 : MoveTable := (.node moves6Part3561 moves6Part3562)
/-- Generated certificate helper. -/
noncomputable def moves6Part3564 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3565 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3566 : MoveTable := (.node moves6Part3564 moves6Part3565)
/-- Generated certificate helper. -/
noncomputable def moves6Part3567 : MoveTable := (.node moves6Part3563 moves6Part3566)
/-- Generated certificate helper. -/
noncomputable def moves6Part3568 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3569 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3570 : MoveTable := (.node moves6Part3568 moves6Part3569)
/-- Generated certificate helper. -/
noncomputable def moves6Part3571 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3572 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3573 : MoveTable := (.node moves6Part3571 moves6Part3572)
/-- Generated certificate helper. -/
noncomputable def moves6Part3574 : MoveTable := (.node moves6Part3570 moves6Part3573)
/-- Generated certificate helper. -/
noncomputable def moves6Part3575 : MoveTable := (.node moves6Part3567 moves6Part3574)
/-- Generated certificate helper. -/
noncomputable def moves6Part3576 : MoveTable := (.node moves6Part3560 moves6Part3575)
/-- Generated certificate helper. -/
noncomputable def moves6Part3577 : MoveTable := (.node moves6Part3545 moves6Part3576)
/-- Generated certificate helper. -/
noncomputable def moves6Part3578 : MoveTable := (.node moves6Part3514 moves6Part3577)
/-- Generated certificate helper. -/
noncomputable def moves6Part3579 : MoveTable := (.node moves6Part3451 moves6Part3578)
/-- Generated certificate helper. -/
noncomputable def moves6Part3580 : MoveTable := (.node moves6Part3324 moves6Part3579)
/-- Generated certificate helper. -/
noncomputable def moves6Part3581 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3582 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3583 : MoveTable := (.node moves6Part3581 moves6Part3582)
/-- Generated certificate helper. -/
noncomputable def moves6Part3584 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3585 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3586 : MoveTable := (.node moves6Part3584 moves6Part3585)
/-- Generated certificate helper. -/
noncomputable def moves6Part3587 : MoveTable := (.node moves6Part3583 moves6Part3586)
/-- Generated certificate helper. -/
noncomputable def moves6Part3588 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3589 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3590 : MoveTable := (.node moves6Part3588 moves6Part3589)
/-- Generated certificate helper. -/
noncomputable def moves6Part3591 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3592 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3593 : MoveTable := (.node moves6Part3591 moves6Part3592)
/-- Generated certificate helper. -/
noncomputable def moves6Part3594 : MoveTable := (.node moves6Part3590 moves6Part3593)
/-- Generated certificate helper. -/
noncomputable def moves6Part3595 : MoveTable := (.node moves6Part3587 moves6Part3594)
/-- Generated certificate helper. -/
noncomputable def moves6Part3596 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3597 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3598 : MoveTable := (.node moves6Part3596 moves6Part3597)
/-- Generated certificate helper. -/
noncomputable def moves6Part3599 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3600 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3601 : MoveTable := (.node moves6Part3599 moves6Part3600)
/-- Generated certificate helper. -/
noncomputable def moves6Part3602 : MoveTable := (.node moves6Part3598 moves6Part3601)
/-- Generated certificate helper. -/
noncomputable def moves6Part3603 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3604 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3605 : MoveTable := (.node moves6Part3603 moves6Part3604)
/-- Generated certificate helper. -/
noncomputable def moves6Part3606 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3607 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3608 : MoveTable := (.node moves6Part3606 moves6Part3607)
/-- Generated certificate helper. -/
noncomputable def moves6Part3609 : MoveTable := (.node moves6Part3605 moves6Part3608)
/-- Generated certificate helper. -/
noncomputable def moves6Part3610 : MoveTable := (.node moves6Part3602 moves6Part3609)
/-- Generated certificate helper. -/
noncomputable def moves6Part3611 : MoveTable := (.node moves6Part3595 moves6Part3610)
/-- Generated certificate helper. -/
noncomputable def moves6Part3612 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3613 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3614 : MoveTable := (.node moves6Part3612 moves6Part3613)
/-- Generated certificate helper. -/
noncomputable def moves6Part3615 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3616 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3617 : MoveTable := (.node moves6Part3615 moves6Part3616)
/-- Generated certificate helper. -/
noncomputable def moves6Part3618 : MoveTable := (.node moves6Part3614 moves6Part3617)
/-- Generated certificate helper. -/
noncomputable def moves6Part3619 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3620 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3621 : MoveTable := (.node moves6Part3619 moves6Part3620)
/-- Generated certificate helper. -/
noncomputable def moves6Part3622 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3623 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3624 : MoveTable := (.node moves6Part3622 moves6Part3623)
/-- Generated certificate helper. -/
noncomputable def moves6Part3625 : MoveTable := (.node moves6Part3621 moves6Part3624)
/-- Generated certificate helper. -/
noncomputable def moves6Part3626 : MoveTable := (.node moves6Part3618 moves6Part3625)
/-- Generated certificate helper. -/
noncomputable def moves6Part3627 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3628 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3629 : MoveTable := (.node moves6Part3627 moves6Part3628)
/-- Generated certificate helper. -/
noncomputable def moves6Part3630 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3631 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3632 : MoveTable := (.node moves6Part3630 moves6Part3631)
/-- Generated certificate helper. -/
noncomputable def moves6Part3633 : MoveTable := (.node moves6Part3629 moves6Part3632)
/-- Generated certificate helper. -/
noncomputable def moves6Part3634 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3635 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3636 : MoveTable := (.node moves6Part3634 moves6Part3635)
/-- Generated certificate helper. -/
noncomputable def moves6Part3637 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3638 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3639 : MoveTable := (.node moves6Part3637 moves6Part3638)
/-- Generated certificate helper. -/
noncomputable def moves6Part3640 : MoveTable := (.node moves6Part3636 moves6Part3639)
/-- Generated certificate helper. -/
noncomputable def moves6Part3641 : MoveTable := (.node moves6Part3633 moves6Part3640)
/-- Generated certificate helper. -/
noncomputable def moves6Part3642 : MoveTable := (.node moves6Part3626 moves6Part3641)
/-- Generated certificate helper. -/
noncomputable def moves6Part3643 : MoveTable := (.node moves6Part3611 moves6Part3642)
/-- Generated certificate helper. -/
noncomputable def moves6Part3644 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3645 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3646 : MoveTable := (.node moves6Part3644 moves6Part3645)
/-- Generated certificate helper. -/
noncomputable def moves6Part3647 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3648 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3649 : MoveTable := (.node moves6Part3647 moves6Part3648)
/-- Generated certificate helper. -/
noncomputable def moves6Part3650 : MoveTable := (.node moves6Part3646 moves6Part3649)
/-- Generated certificate helper. -/
noncomputable def moves6Part3651 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3652 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3653 : MoveTable := (.node moves6Part3651 moves6Part3652)
/-- Generated certificate helper. -/
noncomputable def moves6Part3654 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3655 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3656 : MoveTable := (.node moves6Part3654 moves6Part3655)
/-- Generated certificate helper. -/
noncomputable def moves6Part3657 : MoveTable := (.node moves6Part3653 moves6Part3656)
/-- Generated certificate helper. -/
noncomputable def moves6Part3658 : MoveTable := (.node moves6Part3650 moves6Part3657)
/-- Generated certificate helper. -/
noncomputable def moves6Part3659 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3660 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3661 : MoveTable := (.node moves6Part3659 moves6Part3660)
/-- Generated certificate helper. -/
noncomputable def moves6Part3662 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3663 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3664 : MoveTable := (.node moves6Part3662 moves6Part3663)
/-- Generated certificate helper. -/
noncomputable def moves6Part3665 : MoveTable := (.node moves6Part3661 moves6Part3664)
/-- Generated certificate helper. -/
noncomputable def moves6Part3666 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3667 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3668 : MoveTable := (.node moves6Part3666 moves6Part3667)
/-- Generated certificate helper. -/
noncomputable def moves6Part3669 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3670 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3671 : MoveTable := (.node moves6Part3669 moves6Part3670)
/-- Generated certificate helper. -/
noncomputable def moves6Part3672 : MoveTable := (.node moves6Part3668 moves6Part3671)
/-- Generated certificate helper. -/
noncomputable def moves6Part3673 : MoveTable := (.node moves6Part3665 moves6Part3672)
/-- Generated certificate helper. -/
noncomputable def moves6Part3674 : MoveTable := (.node moves6Part3658 moves6Part3673)
/-- Generated certificate helper. -/
noncomputable def moves6Part3675 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3676 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3677 : MoveTable := (.node moves6Part3675 moves6Part3676)
/-- Generated certificate helper. -/
noncomputable def moves6Part3678 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3679 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3680 : MoveTable := (.node moves6Part3678 moves6Part3679)
/-- Generated certificate helper. -/
noncomputable def moves6Part3681 : MoveTable := (.node moves6Part3677 moves6Part3680)
/-- Generated certificate helper. -/
noncomputable def moves6Part3682 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3683 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3684 : MoveTable := (.node moves6Part3682 moves6Part3683)
/-- Generated certificate helper. -/
noncomputable def moves6Part3685 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3686 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3687 : MoveTable := (.node moves6Part3685 moves6Part3686)
/-- Generated certificate helper. -/
noncomputable def moves6Part3688 : MoveTable := (.node moves6Part3684 moves6Part3687)
/-- Generated certificate helper. -/
noncomputable def moves6Part3689 : MoveTable := (.node moves6Part3681 moves6Part3688)
/-- Generated certificate helper. -/
noncomputable def moves6Part3690 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3691 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3692 : MoveTable := (.node moves6Part3690 moves6Part3691)
/-- Generated certificate helper. -/
noncomputable def moves6Part3693 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3694 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3695 : MoveTable := (.node moves6Part3693 moves6Part3694)
/-- Generated certificate helper. -/
noncomputable def moves6Part3696 : MoveTable := (.node moves6Part3692 moves6Part3695)
/-- Generated certificate helper. -/
noncomputable def moves6Part3697 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3698 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3699 : MoveTable := (.node moves6Part3697 moves6Part3698)
/-- Generated certificate helper. -/
noncomputable def moves6Part3700 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3701 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3702 : MoveTable := (.node moves6Part3700 moves6Part3701)
/-- Generated certificate helper. -/
noncomputable def moves6Part3703 : MoveTable := (.node moves6Part3699 moves6Part3702)
/-- Generated certificate helper. -/
noncomputable def moves6Part3704 : MoveTable := (.node moves6Part3696 moves6Part3703)
/-- Generated certificate helper. -/
noncomputable def moves6Part3705 : MoveTable := (.node moves6Part3689 moves6Part3704)
/-- Generated certificate helper. -/
noncomputable def moves6Part3706 : MoveTable := (.node moves6Part3674 moves6Part3705)
/-- Generated certificate helper. -/
noncomputable def moves6Part3707 : MoveTable := (.node moves6Part3643 moves6Part3706)
/-- Generated certificate helper. -/
noncomputable def moves6Part3708 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3709 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3710 : MoveTable := (.node moves6Part3708 moves6Part3709)
/-- Generated certificate helper. -/
noncomputable def moves6Part3711 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3712 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3713 : MoveTable := (.node moves6Part3711 moves6Part3712)
/-- Generated certificate helper. -/
noncomputable def moves6Part3714 : MoveTable := (.node moves6Part3710 moves6Part3713)
/-- Generated certificate helper. -/
noncomputable def moves6Part3715 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3716 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3717 : MoveTable := (.node moves6Part3715 moves6Part3716)
/-- Generated certificate helper. -/
noncomputable def moves6Part3718 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3719 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3720 : MoveTable := (.node moves6Part3718 moves6Part3719)
/-- Generated certificate helper. -/
noncomputable def moves6Part3721 : MoveTable := (.node moves6Part3717 moves6Part3720)
/-- Generated certificate helper. -/
noncomputable def moves6Part3722 : MoveTable := (.node moves6Part3714 moves6Part3721)
/-- Generated certificate helper. -/
noncomputable def moves6Part3723 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3724 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3725 : MoveTable := (.node moves6Part3723 moves6Part3724)
/-- Generated certificate helper. -/
noncomputable def moves6Part3726 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3727 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3728 : MoveTable := (.node moves6Part3726 moves6Part3727)
/-- Generated certificate helper. -/
noncomputable def moves6Part3729 : MoveTable := (.node moves6Part3725 moves6Part3728)
/-- Generated certificate helper. -/
noncomputable def moves6Part3730 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3731 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3732 : MoveTable := (.node moves6Part3730 moves6Part3731)
/-- Generated certificate helper. -/
noncomputable def moves6Part3733 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3734 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3735 : MoveTable := (.node moves6Part3733 moves6Part3734)
/-- Generated certificate helper. -/
noncomputable def moves6Part3736 : MoveTable := (.node moves6Part3732 moves6Part3735)
/-- Generated certificate helper. -/
noncomputable def moves6Part3737 : MoveTable := (.node moves6Part3729 moves6Part3736)
/-- Generated certificate helper. -/
noncomputable def moves6Part3738 : MoveTable := (.node moves6Part3722 moves6Part3737)
/-- Generated certificate helper. -/
noncomputable def moves6Part3739 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3740 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3741 : MoveTable := (.node moves6Part3739 moves6Part3740)
/-- Generated certificate helper. -/
noncomputable def moves6Part3742 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3743 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3744 : MoveTable := (.node moves6Part3742 moves6Part3743)
/-- Generated certificate helper. -/
noncomputable def moves6Part3745 : MoveTable := (.node moves6Part3741 moves6Part3744)
/-- Generated certificate helper. -/
noncomputable def moves6Part3746 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3747 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3748 : MoveTable := (.node moves6Part3746 moves6Part3747)
/-- Generated certificate helper. -/
noncomputable def moves6Part3749 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3750 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3751 : MoveTable := (.node moves6Part3749 moves6Part3750)
/-- Generated certificate helper. -/
noncomputable def moves6Part3752 : MoveTable := (.node moves6Part3748 moves6Part3751)
/-- Generated certificate helper. -/
noncomputable def moves6Part3753 : MoveTable := (.node moves6Part3745 moves6Part3752)
/-- Generated certificate helper. -/
noncomputable def moves6Part3754 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3755 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3756 : MoveTable := (.node moves6Part3754 moves6Part3755)
/-- Generated certificate helper. -/
noncomputable def moves6Part3757 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3758 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3759 : MoveTable := (.node moves6Part3757 moves6Part3758)
/-- Generated certificate helper. -/
noncomputable def moves6Part3760 : MoveTable := (.node moves6Part3756 moves6Part3759)
/-- Generated certificate helper. -/
noncomputable def moves6Part3761 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3762 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3763 : MoveTable := (.node moves6Part3761 moves6Part3762)
/-- Generated certificate helper. -/
noncomputable def moves6Part3764 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3765 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3766 : MoveTable := (.node moves6Part3764 moves6Part3765)
/-- Generated certificate helper. -/
noncomputable def moves6Part3767 : MoveTable := (.node moves6Part3763 moves6Part3766)
/-- Generated certificate helper. -/
noncomputable def moves6Part3768 : MoveTable := (.node moves6Part3760 moves6Part3767)
/-- Generated certificate helper. -/
noncomputable def moves6Part3769 : MoveTable := (.node moves6Part3753 moves6Part3768)
/-- Generated certificate helper. -/
noncomputable def moves6Part3770 : MoveTable := (.node moves6Part3738 moves6Part3769)
/-- Generated certificate helper. -/
noncomputable def moves6Part3771 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3772 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3773 : MoveTable := (.node moves6Part3771 moves6Part3772)
/-- Generated certificate helper. -/
noncomputable def moves6Part3774 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3775 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3776 : MoveTable := (.node moves6Part3774 moves6Part3775)
/-- Generated certificate helper. -/
noncomputable def moves6Part3777 : MoveTable := (.node moves6Part3773 moves6Part3776)
/-- Generated certificate helper. -/
noncomputable def moves6Part3778 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3779 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3780 : MoveTable := (.node moves6Part3778 moves6Part3779)
/-- Generated certificate helper. -/
noncomputable def moves6Part3781 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3782 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3783 : MoveTable := (.node moves6Part3781 moves6Part3782)
/-- Generated certificate helper. -/
noncomputable def moves6Part3784 : MoveTable := (.node moves6Part3780 moves6Part3783)
/-- Generated certificate helper. -/
noncomputable def moves6Part3785 : MoveTable := (.node moves6Part3777 moves6Part3784)
/-- Generated certificate helper. -/
noncomputable def moves6Part3786 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3787 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3788 : MoveTable := (.node moves6Part3786 moves6Part3787)
/-- Generated certificate helper. -/
noncomputable def moves6Part3789 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3790 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3791 : MoveTable := (.node moves6Part3789 moves6Part3790)
/-- Generated certificate helper. -/
noncomputable def moves6Part3792 : MoveTable := (.node moves6Part3788 moves6Part3791)
/-- Generated certificate helper. -/
noncomputable def moves6Part3793 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3794 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3795 : MoveTable := (.node moves6Part3793 moves6Part3794)
/-- Generated certificate helper. -/
noncomputable def moves6Part3796 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3797 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3798 : MoveTable := (.node moves6Part3796 moves6Part3797)
/-- Generated certificate helper. -/
noncomputable def moves6Part3799 : MoveTable := (.node moves6Part3795 moves6Part3798)
/-- Generated certificate helper. -/
noncomputable def moves6Part3800 : MoveTable := (.node moves6Part3792 moves6Part3799)
/-- Generated certificate helper. -/
noncomputable def moves6Part3801 : MoveTable := (.node moves6Part3785 moves6Part3800)
/-- Generated certificate helper. -/
noncomputable def moves6Part3802 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3803 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3804 : MoveTable := (.node moves6Part3802 moves6Part3803)
/-- Generated certificate helper. -/
noncomputable def moves6Part3805 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3806 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3807 : MoveTable := (.node moves6Part3805 moves6Part3806)
/-- Generated certificate helper. -/
noncomputable def moves6Part3808 : MoveTable := (.node moves6Part3804 moves6Part3807)
/-- Generated certificate helper. -/
noncomputable def moves6Part3809 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3810 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3811 : MoveTable := (.node moves6Part3809 moves6Part3810)
/-- Generated certificate helper. -/
noncomputable def moves6Part3812 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3813 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3814 : MoveTable := (.node moves6Part3812 moves6Part3813)
/-- Generated certificate helper. -/
noncomputable def moves6Part3815 : MoveTable := (.node moves6Part3811 moves6Part3814)
/-- Generated certificate helper. -/
noncomputable def moves6Part3816 : MoveTable := (.node moves6Part3808 moves6Part3815)
/-- Generated certificate helper. -/
noncomputable def moves6Part3817 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3818 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3819 : MoveTable := (.node moves6Part3817 moves6Part3818)
/-- Generated certificate helper. -/
noncomputable def moves6Part3820 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3821 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3822 : MoveTable := (.node moves6Part3820 moves6Part3821)
/-- Generated certificate helper. -/
noncomputable def moves6Part3823 : MoveTable := (.node moves6Part3819 moves6Part3822)
/-- Generated certificate helper. -/
noncomputable def moves6Part3824 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3825 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3826 : MoveTable := (.node moves6Part3824 moves6Part3825)
/-- Generated certificate helper. -/
noncomputable def moves6Part3827 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3828 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3829 : MoveTable := (.node moves6Part3827 moves6Part3828)
/-- Generated certificate helper. -/
noncomputable def moves6Part3830 : MoveTable := (.node moves6Part3826 moves6Part3829)
/-- Generated certificate helper. -/
noncomputable def moves6Part3831 : MoveTable := (.node moves6Part3823 moves6Part3830)
/-- Generated certificate helper. -/
noncomputable def moves6Part3832 : MoveTable := (.node moves6Part3816 moves6Part3831)
/-- Generated certificate helper. -/
noncomputable def moves6Part3833 : MoveTable := (.node moves6Part3801 moves6Part3832)
/-- Generated certificate helper. -/
noncomputable def moves6Part3834 : MoveTable := (.node moves6Part3770 moves6Part3833)
/-- Generated certificate helper. -/
noncomputable def moves6Part3835 : MoveTable := (.node moves6Part3707 moves6Part3834)
/-- Generated certificate helper. -/
noncomputable def moves6Part3836 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3837 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3838 : MoveTable := (.node moves6Part3836 moves6Part3837)
/-- Generated certificate helper. -/
noncomputable def moves6Part3839 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3840 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3841 : MoveTable := (.node moves6Part3839 moves6Part3840)
/-- Generated certificate helper. -/
noncomputable def moves6Part3842 : MoveTable := (.node moves6Part3838 moves6Part3841)
/-- Generated certificate helper. -/
noncomputable def moves6Part3843 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3844 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3845 : MoveTable := (.node moves6Part3843 moves6Part3844)
/-- Generated certificate helper. -/
noncomputable def moves6Part3846 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3847 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3848 : MoveTable := (.node moves6Part3846 moves6Part3847)
/-- Generated certificate helper. -/
noncomputable def moves6Part3849 : MoveTable := (.node moves6Part3845 moves6Part3848)
/-- Generated certificate helper. -/
noncomputable def moves6Part3850 : MoveTable := (.node moves6Part3842 moves6Part3849)
/-- Generated certificate helper. -/
noncomputable def moves6Part3851 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3852 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3853 : MoveTable := (.node moves6Part3851 moves6Part3852)
/-- Generated certificate helper. -/
noncomputable def moves6Part3854 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3855 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3856 : MoveTable := (.node moves6Part3854 moves6Part3855)
/-- Generated certificate helper. -/
noncomputable def moves6Part3857 : MoveTable := (.node moves6Part3853 moves6Part3856)
/-- Generated certificate helper. -/
noncomputable def moves6Part3858 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3859 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3860 : MoveTable := (.node moves6Part3858 moves6Part3859)
/-- Generated certificate helper. -/
noncomputable def moves6Part3861 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3862 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3863 : MoveTable := (.node moves6Part3861 moves6Part3862)
/-- Generated certificate helper. -/
noncomputable def moves6Part3864 : MoveTable := (.node moves6Part3860 moves6Part3863)
/-- Generated certificate helper. -/
noncomputable def moves6Part3865 : MoveTable := (.node moves6Part3857 moves6Part3864)
/-- Generated certificate helper. -/
noncomputable def moves6Part3866 : MoveTable := (.node moves6Part3850 moves6Part3865)
/-- Generated certificate helper. -/
noncomputable def moves6Part3867 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3868 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3869 : MoveTable := (.node moves6Part3867 moves6Part3868)
/-- Generated certificate helper. -/
noncomputable def moves6Part3870 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3871 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3872 : MoveTable := (.node moves6Part3870 moves6Part3871)
/-- Generated certificate helper. -/
noncomputable def moves6Part3873 : MoveTable := (.node moves6Part3869 moves6Part3872)
/-- Generated certificate helper. -/
noncomputable def moves6Part3874 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3875 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3876 : MoveTable := (.node moves6Part3874 moves6Part3875)
/-- Generated certificate helper. -/
noncomputable def moves6Part3877 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3878 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3879 : MoveTable := (.node moves6Part3877 moves6Part3878)
/-- Generated certificate helper. -/
noncomputable def moves6Part3880 : MoveTable := (.node moves6Part3876 moves6Part3879)
/-- Generated certificate helper. -/
noncomputable def moves6Part3881 : MoveTable := (.node moves6Part3873 moves6Part3880)
/-- Generated certificate helper. -/
noncomputable def moves6Part3882 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3883 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3884 : MoveTable := (.node moves6Part3882 moves6Part3883)
/-- Generated certificate helper. -/
noncomputable def moves6Part3885 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3886 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3887 : MoveTable := (.node moves6Part3885 moves6Part3886)
/-- Generated certificate helper. -/
noncomputable def moves6Part3888 : MoveTable := (.node moves6Part3884 moves6Part3887)
/-- Generated certificate helper. -/
noncomputable def moves6Part3889 : MoveTable := (.leaf (⟨0, 0,
    (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3890 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3891 : MoveTable := (.node moves6Part3889 moves6Part3890)
/-- Generated certificate helper. -/
noncomputable def moves6Part3892 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3893 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3894 : MoveTable := (.node moves6Part3892 moves6Part3893)
/-- Generated certificate helper. -/
noncomputable def moves6Part3895 : MoveTable := (.node moves6Part3891 moves6Part3894)
/-- Generated certificate helper. -/
noncomputable def moves6Part3896 : MoveTable := (.node moves6Part3888 moves6Part3895)
/-- Generated certificate helper. -/
noncomputable def moves6Part3897 : MoveTable := (.node moves6Part3881 moves6Part3896)
/-- Generated certificate helper. -/
noncomputable def moves6Part3898 : MoveTable := (.node moves6Part3866 moves6Part3897)
/-- Generated certificate helper. -/
noncomputable def moves6Part3899 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3900 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)),
    0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3901 : MoveTable := (.node moves6Part3899 moves6Part3900)
/-- Generated certificate helper. -/
noncomputable def moves6Part3902 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3903 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3904 : MoveTable := (.node moves6Part3902 moves6Part3903)
/-- Generated certificate helper. -/
noncomputable def moves6Part3905 : MoveTable := (.node moves6Part3901 moves6Part3904)
/-- Generated certificate helper. -/
noncomputable def moves6Part3906 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3907 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3908 : MoveTable := (.node moves6Part3906 moves6Part3907)
/-- Generated certificate helper. -/
noncomputable def moves6Part3909 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3910 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3911 : MoveTable := (.node moves6Part3909 moves6Part3910)
/-- Generated certificate helper. -/
noncomputable def moves6Part3912 : MoveTable := (.node moves6Part3908 moves6Part3911)
/-- Generated certificate helper. -/
noncomputable def moves6Part3913 : MoveTable := (.node moves6Part3905 moves6Part3912)
/-- Generated certificate helper. -/
noncomputable def moves6Part3914 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3915 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3916 : MoveTable := (.node moves6Part3914 moves6Part3915)
/-- Generated certificate helper. -/
noncomputable def moves6Part3917 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3918 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3919 : MoveTable := (.node moves6Part3917 moves6Part3918)
/-- Generated certificate helper. -/
noncomputable def moves6Part3920 : MoveTable := (.node moves6Part3916 moves6Part3919)
/-- Generated certificate helper. -/
noncomputable def moves6Part3921 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3922 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3923 : MoveTable := (.node moves6Part3921 moves6Part3922)
/-- Generated certificate helper. -/
noncomputable def moves6Part3924 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3925 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3926 : MoveTable := (.node moves6Part3924 moves6Part3925)
/-- Generated certificate helper. -/
noncomputable def moves6Part3927 : MoveTable := (.node moves6Part3923 moves6Part3926)
/-- Generated certificate helper. -/
noncomputable def moves6Part3928 : MoveTable := (.node moves6Part3920 moves6Part3927)
/-- Generated certificate helper. -/
noncomputable def moves6Part3929 : MoveTable := (.node moves6Part3913 moves6Part3928)
/-- Generated certificate helper. -/
noncomputable def moves6Part3930 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3931 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3932 : MoveTable := (.node moves6Part3930 moves6Part3931)
/-- Generated certificate helper. -/
noncomputable def moves6Part3933 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3934 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3935 : MoveTable := (.node moves6Part3933 moves6Part3934)
/-- Generated certificate helper. -/
noncomputable def moves6Part3936 : MoveTable := (.node moves6Part3932 moves6Part3935)
/-- Generated certificate helper. -/
noncomputable def moves6Part3937 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3938 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3939 : MoveTable := (.node moves6Part3937 moves6Part3938)
/-- Generated certificate helper. -/
noncomputable def moves6Part3940 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3941 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3942 : MoveTable := (.node moves6Part3940 moves6Part3941)
/-- Generated certificate helper. -/
noncomputable def moves6Part3943 : MoveTable := (.node moves6Part3939 moves6Part3942)
/-- Generated certificate helper. -/
noncomputable def moves6Part3944 : MoveTable := (.node moves6Part3936 moves6Part3943)
/-- Generated certificate helper. -/
noncomputable def moves6Part3945 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3946 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3947 : MoveTable := (.node moves6Part3945 moves6Part3946)
/-- Generated certificate helper. -/
noncomputable def moves6Part3948 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3949 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3950 : MoveTable := (.node moves6Part3948 moves6Part3949)
/-- Generated certificate helper. -/
noncomputable def moves6Part3951 : MoveTable := (.node moves6Part3947 moves6Part3950)
/-- Generated certificate helper. -/
noncomputable def moves6Part3952 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3953 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3954 : MoveTable := (.node moves6Part3952 moves6Part3953)
/-- Generated certificate helper. -/
noncomputable def moves6Part3955 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3956 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3957 : MoveTable := (.node moves6Part3955 moves6Part3956)
/-- Generated certificate helper. -/
noncomputable def moves6Part3958 : MoveTable := (.node moves6Part3954 moves6Part3957)
/-- Generated certificate helper. -/
noncomputable def moves6Part3959 : MoveTable := (.node moves6Part3951 moves6Part3958)
/-- Generated certificate helper. -/
noncomputable def moves6Part3960 : MoveTable := (.node moves6Part3944 moves6Part3959)
/-- Generated certificate helper. -/
noncomputable def moves6Part3961 : MoveTable := (.node moves6Part3929 moves6Part3960)
/-- Generated certificate helper. -/
noncomputable def moves6Part3962 : MoveTable := (.node moves6Part3898 moves6Part3961)
/-- Generated certificate helper. -/
noncomputable def moves6Part3963 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3964 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3965 : MoveTable := (.node moves6Part3963 moves6Part3964)
/-- Generated certificate helper. -/
noncomputable def moves6Part3966 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3967 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3968 : MoveTable := (.node moves6Part3966 moves6Part3967)
/-- Generated certificate helper. -/
noncomputable def moves6Part3969 : MoveTable := (.node moves6Part3965 moves6Part3968)
/-- Generated certificate helper. -/
noncomputable def moves6Part3970 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3971 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3972 : MoveTable := (.node moves6Part3970 moves6Part3971)
/-- Generated certificate helper. -/
noncomputable def moves6Part3973 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3974 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3975 : MoveTable := (.node moves6Part3973 moves6Part3974)
/-- Generated certificate helper. -/
noncomputable def moves6Part3976 : MoveTable := (.node moves6Part3972 moves6Part3975)
/-- Generated certificate helper. -/
noncomputable def moves6Part3977 : MoveTable := (.node moves6Part3969 moves6Part3976)
/-- Generated certificate helper. -/
noncomputable def moves6Part3978 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3979 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3980 : MoveTable := (.node moves6Part3978 moves6Part3979)
/-- Generated certificate helper. -/
noncomputable def moves6Part3981 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3982 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3983 : MoveTable := (.node moves6Part3981 moves6Part3982)
/-- Generated certificate helper. -/
noncomputable def moves6Part3984 : MoveTable := (.node moves6Part3980 moves6Part3983)
/-- Generated certificate helper. -/
noncomputable def moves6Part3985 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3986 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3987 : MoveTable := (.node moves6Part3985 moves6Part3986)
/-- Generated certificate helper. -/
noncomputable def moves6Part3988 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3989 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3990 : MoveTable := (.node moves6Part3988 moves6Part3989)
/-- Generated certificate helper. -/
noncomputable def moves6Part3991 : MoveTable := (.node moves6Part3987 moves6Part3990)
/-- Generated certificate helper. -/
noncomputable def moves6Part3992 : MoveTable := (.node moves6Part3984 moves6Part3991)
/-- Generated certificate helper. -/
noncomputable def moves6Part3993 : MoveTable := (.node moves6Part3977 moves6Part3992)
/-- Generated certificate helper. -/
noncomputable def moves6Part3994 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3995 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3996 : MoveTable := (.node moves6Part3994 moves6Part3995)
/-- Generated certificate helper. -/
noncomputable def moves6Part3997 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3998 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part3999 : MoveTable := (.node moves6Part3997 moves6Part3998)
/-- Generated certificate helper. -/
noncomputable def moves6Part4000 : MoveTable := (.node moves6Part3996 moves6Part3999)
/-- Generated certificate helper. -/
noncomputable def moves6Part4001 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4002 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4003 : MoveTable := (.node moves6Part4001 moves6Part4002)
/-- Generated certificate helper. -/
noncomputable def moves6Part4004 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4005 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4006 : MoveTable := (.node moves6Part4004 moves6Part4005)
/-- Generated certificate helper. -/
noncomputable def moves6Part4007 : MoveTable := (.node moves6Part4003 moves6Part4006)
/-- Generated certificate helper. -/
noncomputable def moves6Part4008 : MoveTable := (.node moves6Part4000 moves6Part4007)
/-- Generated certificate helper. -/
noncomputable def moves6Part4009 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4010 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4011 : MoveTable := (.node moves6Part4009 moves6Part4010)
/-- Generated certificate helper. -/
noncomputable def moves6Part4012 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4013 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4014 : MoveTable := (.node moves6Part4012 moves6Part4013)
/-- Generated certificate helper. -/
noncomputable def moves6Part4015 : MoveTable := (.node moves6Part4011 moves6Part4014)
/-- Generated certificate helper. -/
noncomputable def moves6Part4016 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0),
    ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4017 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4018 : MoveTable := (.node moves6Part4016 moves6Part4017)
/-- Generated certificate helper. -/
noncomputable def moves6Part4019 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4020 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0,
    0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4021 : MoveTable := (.node moves6Part4019 moves6Part4020)
/-- Generated certificate helper. -/
noncomputable def moves6Part4022 : MoveTable := (.node moves6Part4018 moves6Part4021)
/-- Generated certificate helper. -/
noncomputable def moves6Part4023 : MoveTable := (.node moves6Part4015 moves6Part4022)
/-- Generated certificate helper. -/
noncomputable def moves6Part4024 : MoveTable := (.node moves6Part4008 moves6Part4023)
/-- Generated certificate helper. -/
noncomputable def moves6Part4025 : MoveTable := (.node moves6Part3993 moves6Part4024)
/-- Generated certificate helper. -/
noncomputable def moves6Part4026 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4027 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4028 : MoveTable := (.node moves6Part4026 moves6Part4027)
/-- Generated certificate helper. -/
noncomputable def moves6Part4029 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4030 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4031 : MoveTable := (.node moves6Part4029 moves6Part4030)
/-- Generated certificate helper. -/
noncomputable def moves6Part4032 : MoveTable := (.node moves6Part4028 moves6Part4031)
/-- Generated certificate helper. -/
noncomputable def moves6Part4033 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4034 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4035 : MoveTable := (.node moves6Part4033 moves6Part4034)
/-- Generated certificate helper. -/
noncomputable def moves6Part4036 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4037 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4038 : MoveTable := (.node moves6Part4036 moves6Part4037)
/-- Generated certificate helper. -/
noncomputable def moves6Part4039 : MoveTable := (.node moves6Part4035 moves6Part4038)
/-- Generated certificate helper. -/
noncomputable def moves6Part4040 : MoveTable := (.node moves6Part4032 moves6Part4039)
/-- Generated certificate helper. -/
noncomputable def moves6Part4041 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0,
    0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4042 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4043 : MoveTable := (.node moves6Part4041 moves6Part4042)
/-- Generated certificate helper. -/
noncomputable def moves6Part4044 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4045 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4046 : MoveTable := (.node moves6Part4044 moves6Part4045)
/-- Generated certificate helper. -/
noncomputable def moves6Part4047 : MoveTable := (.node moves6Part4043 moves6Part4046)
/-- Generated certificate helper. -/
noncomputable def moves6Part4048 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4049 : MoveTable := (.leaf (⟨0, 0, (0,
    0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4050 : MoveTable := (.node moves6Part4048 moves6Part4049)
/-- Generated certificate helper. -/
noncomputable def moves6Part4051 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0,
    0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4052 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4053 : MoveTable := (.node moves6Part4051 moves6Part4052)
/-- Generated certificate helper. -/
noncomputable def moves6Part4054 : MoveTable := (.node moves6Part4050 moves6Part4053)
/-- Generated certificate helper. -/
noncomputable def moves6Part4055 : MoveTable := (.node moves6Part4047 moves6Part4054)
/-- Generated certificate helper. -/
noncomputable def moves6Part4056 : MoveTable := (.node moves6Part4040 moves6Part4055)
/-- Generated certificate helper. -/
noncomputable def moves6Part4057 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0,
    0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4058 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0,
    0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4059 : MoveTable := (.node moves6Part4057 moves6Part4058)
/-- Generated certificate helper. -/
noncomputable def moves6Part4060 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0,
    0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4061 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4062 : MoveTable := (.node moves6Part4060 moves6Part4061)
/-- Generated certificate helper. -/
noncomputable def moves6Part4063 : MoveTable := (.node moves6Part4059 moves6Part4062)
/-- Generated certificate helper. -/
noncomputable def moves6Part4064 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4065 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4066 : MoveTable := (.node moves6Part4064 moves6Part4065)
/-- Generated certificate helper. -/
noncomputable def moves6Part4067 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4068 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4069 : MoveTable := (.node moves6Part4067 moves6Part4068)
/-- Generated certificate helper. -/
noncomputable def moves6Part4070 : MoveTable := (.node moves6Part4066 moves6Part4069)
/-- Generated certificate helper. -/
noncomputable def moves6Part4071 : MoveTable := (.node moves6Part4063 moves6Part4070)
/-- Generated certificate helper. -/
noncomputable def moves6Part4072 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0),
    (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4073 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0,
    0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4074 : MoveTable := (.node moves6Part4072 moves6Part4073)
/-- Generated certificate helper. -/
noncomputable def moves6Part4075 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0,
    0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4076 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4077 : MoveTable := (.node moves6Part4075 moves6Part4076)
/-- Generated certificate helper. -/
noncomputable def moves6Part4078 : MoveTable := (.node moves6Part4074 moves6Part4077)
/-- Generated certificate helper. -/
noncomputable def moves6Part4079 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0, 0, 0),
    (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4080 : MoveTable := (.leaf (⟨0,
    0, (0, 0, 0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4081 : MoveTable := (.node moves6Part4079 moves6Part4080)
/-- Generated certificate helper. -/
noncomputable def moves6Part4082 : MoveTable := (.leaf (⟨0, 0, (0, 0,
    0), ((0, 0, 0), (0, 0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4083 : MoveTable := (.leaf (⟨0, 0, (0, 0, 0), ((0, 0, 0), (0,
    0, 0), (0, 0, 0)), 0, 0, 0, 0⟩))
/-- Generated certificate helper. -/
noncomputable def moves6Part4084 : MoveTable := (.node moves6Part4082 moves6Part4083)
/-- Generated certificate helper. -/
noncomputable def moves6Part4085 : MoveTable := (.node moves6Part4081 moves6Part4084)
/-- Generated certificate helper. -/
noncomputable def moves6Part4086 : MoveTable := (.node moves6Part4078 moves6Part4085)
/-- Generated certificate helper. -/
noncomputable def moves6Part4087 : MoveTable := (.node moves6Part4071 moves6Part4086)
/-- Generated certificate helper. -/
noncomputable def moves6Part4088 : MoveTable := (.node moves6Part4056 moves6Part4087)
/-- Generated certificate helper. -/
noncomputable def moves6Part4089 : MoveTable := (.node moves6Part4025 moves6Part4088)
/-- Generated certificate helper. -/
noncomputable def moves6Part4090 : MoveTable := (.node moves6Part3962 moves6Part4089)
/-- Generated certificate helper. -/
noncomputable def moves6Part4091 : MoveTable := (.node moves6Part3835 moves6Part4090)
/-- Generated certificate helper. -/
noncomputable def moves6Part4092 : MoveTable := (.node moves6Part3580 moves6Part4091)
/-- Generated certificate helper. -/
noncomputable def moves6Part4093 : MoveTable := (.node moves6Part3069 moves6Part4092)
/-- Generated certificate helper. -/
noncomputable def moves6Part4094 : MoveTable := (.node moves6Part2046 moves6Part4093)

/-- Generated certificate root. -/
noncomputable def moves : MoveTable := moves6Part4094
private theorem moves_x0 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 0 k l (moves.get 11 (0 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x1 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 1 k l (moves.get 11 (1 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x2 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 2 k l (moves.get 11 (2 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x3 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 3 k l (moves.get 11 (3 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x4 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 4 k l (moves.get 11 (4 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x5 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 5 k l (moves.get 11 (5 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x6 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 6 k l (moves.get 11 (6 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x7 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 7 k l (moves.get 11 (7 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x8 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 8 k l (moves.get 11 (8 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x9 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 9 k l (moves.get 11 (9 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x10 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 10 k l (moves.get 11 (10 * 128 + k * 32 +
  l)))) = true := by decide +kernel
private theorem moves_x11 : (List.range 4).all (fun k => (List.range (dirsOf dirs19 dirs29
  k).length).all (fun l => validMove 19 29 dirs19 dirs29 11 k l (moves.get 11 (11 * 128 + k * 32 +
  l)))) = true := by decide +kernel

theorem moves_ok : validMoveTable 19 29 dirs19 dirs29 moves = true := by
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

end Sun273568.Quad.Prune6
