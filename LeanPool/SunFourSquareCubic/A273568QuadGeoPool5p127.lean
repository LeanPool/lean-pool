/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p127 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool127` for the quad geo pool5p127 case. -/
noncomputable abbrev gPool5p127_pool127_part_0000 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0001 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0002 : BasePool := (.node gPool5p127_pool127_part_0000
    gPool5p127_pool127_part_0001)
noncomputable abbrev gPool5p127_pool127_part_0003 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0004 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0005 : BasePool := (.node gPool5p127_pool127_part_0003
    gPool5p127_pool127_part_0004)
noncomputable abbrev gPool5p127_pool127_part_0006 : BasePool := (.node gPool5p127_pool127_part_0002
    gPool5p127_pool127_part_0005)
noncomputable abbrev gPool5p127_pool127_part_0007 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0008 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0009 : BasePool := (.node gPool5p127_pool127_part_0007
    gPool5p127_pool127_part_0008)
noncomputable abbrev gPool5p127_pool127_part_0010 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0011 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0012 : BasePool := (.node gPool5p127_pool127_part_0010
    gPool5p127_pool127_part_0011)
noncomputable abbrev gPool5p127_pool127_part_0013 : BasePool := (.node gPool5p127_pool127_part_0009
    gPool5p127_pool127_part_0012)
noncomputable abbrev gPool5p127_pool127_part_0014 : BasePool := (.node gPool5p127_pool127_part_0006
    gPool5p127_pool127_part_0013)
noncomputable abbrev gPool5p127_pool127_part_0015 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0016 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0017 : BasePool := (.node gPool5p127_pool127_part_0015
    gPool5p127_pool127_part_0016)
noncomputable abbrev gPool5p127_pool127_part_0018 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0019 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0020 : BasePool := (.node gPool5p127_pool127_part_0018
    gPool5p127_pool127_part_0019)
noncomputable abbrev gPool5p127_pool127_part_0021 : BasePool := (.node gPool5p127_pool127_part_0017
    gPool5p127_pool127_part_0020)
noncomputable abbrev gPool5p127_pool127_part_0022 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0023 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0024 : BasePool := (.node gPool5p127_pool127_part_0022
    gPool5p127_pool127_part_0023)
noncomputable abbrev gPool5p127_pool127_part_0025 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0026 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0027 : BasePool := (.node gPool5p127_pool127_part_0025
    gPool5p127_pool127_part_0026)
noncomputable abbrev gPool5p127_pool127_part_0028 : BasePool := (.node gPool5p127_pool127_part_0024
    gPool5p127_pool127_part_0027)
noncomputable abbrev gPool5p127_pool127_part_0029 : BasePool := (.node gPool5p127_pool127_part_0021
    gPool5p127_pool127_part_0028)
noncomputable abbrev gPool5p127_pool127_part_0030 : BasePool := (.node gPool5p127_pool127_part_0014
    gPool5p127_pool127_part_0029)
noncomputable abbrev gPool5p127_pool127_part_0031 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0032 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0033 : BasePool := (.node gPool5p127_pool127_part_0031
    gPool5p127_pool127_part_0032)
noncomputable abbrev gPool5p127_pool127_part_0034 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0035 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0036 : BasePool := (.node gPool5p127_pool127_part_0034
    gPool5p127_pool127_part_0035)
noncomputable abbrev gPool5p127_pool127_part_0037 : BasePool := (.node gPool5p127_pool127_part_0033
    gPool5p127_pool127_part_0036)
noncomputable abbrev gPool5p127_pool127_part_0038 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0039 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0040 : BasePool := (.node gPool5p127_pool127_part_0038
    gPool5p127_pool127_part_0039)
noncomputable abbrev gPool5p127_pool127_part_0041 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0042 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0043 : BasePool := (.node gPool5p127_pool127_part_0041
    gPool5p127_pool127_part_0042)
noncomputable abbrev gPool5p127_pool127_part_0044 : BasePool := (.node gPool5p127_pool127_part_0040
    gPool5p127_pool127_part_0043)
noncomputable abbrev gPool5p127_pool127_part_0045 : BasePool := (.node gPool5p127_pool127_part_0037
    gPool5p127_pool127_part_0044)
noncomputable abbrev gPool5p127_pool127_part_0046 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0047 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0048 : BasePool := (.node gPool5p127_pool127_part_0046
    gPool5p127_pool127_part_0047)
noncomputable abbrev gPool5p127_pool127_part_0049 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0050 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0051 : BasePool := (.node gPool5p127_pool127_part_0049
    gPool5p127_pool127_part_0050)
noncomputable abbrev gPool5p127_pool127_part_0052 : BasePool := (.node gPool5p127_pool127_part_0048
    gPool5p127_pool127_part_0051)
noncomputable abbrev gPool5p127_pool127_part_0053 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0054 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0055 : BasePool := (.node gPool5p127_pool127_part_0053
    gPool5p127_pool127_part_0054)
noncomputable abbrev gPool5p127_pool127_part_0056 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0057 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0058 : BasePool := (.node gPool5p127_pool127_part_0056
    gPool5p127_pool127_part_0057)
noncomputable abbrev gPool5p127_pool127_part_0059 : BasePool := (.node gPool5p127_pool127_part_0055
    gPool5p127_pool127_part_0058)
noncomputable abbrev gPool5p127_pool127_part_0060 : BasePool := (.node gPool5p127_pool127_part_0052
    gPool5p127_pool127_part_0059)
noncomputable abbrev gPool5p127_pool127_part_0061 : BasePool := (.node gPool5p127_pool127_part_0045
    gPool5p127_pool127_part_0060)
noncomputable abbrev gPool5p127_pool127_part_0062 : BasePool := (.node gPool5p127_pool127_part_0030
    gPool5p127_pool127_part_0061)
noncomputable abbrev gPool5p127_pool127_part_0063 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0064 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0065 : BasePool := (.node gPool5p127_pool127_part_0063
    gPool5p127_pool127_part_0064)
noncomputable abbrev gPool5p127_pool127_part_0066 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0067 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0068 : BasePool := (.node gPool5p127_pool127_part_0066
    gPool5p127_pool127_part_0067)
noncomputable abbrev gPool5p127_pool127_part_0069 : BasePool := (.node gPool5p127_pool127_part_0065
    gPool5p127_pool127_part_0068)
noncomputable abbrev gPool5p127_pool127_part_0070 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0071 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0072 : BasePool := (.node gPool5p127_pool127_part_0070
    gPool5p127_pool127_part_0071)
noncomputable abbrev gPool5p127_pool127_part_0073 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0074 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0075 : BasePool := (.node gPool5p127_pool127_part_0073
    gPool5p127_pool127_part_0074)
noncomputable abbrev gPool5p127_pool127_part_0076 : BasePool := (.node gPool5p127_pool127_part_0072
    gPool5p127_pool127_part_0075)
noncomputable abbrev gPool5p127_pool127_part_0077 : BasePool := (.node gPool5p127_pool127_part_0069
    gPool5p127_pool127_part_0076)
noncomputable abbrev gPool5p127_pool127_part_0078 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0079 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0080 : BasePool := (.node gPool5p127_pool127_part_0078
    gPool5p127_pool127_part_0079)
noncomputable abbrev gPool5p127_pool127_part_0081 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0082 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0083 : BasePool := (.node gPool5p127_pool127_part_0081
    gPool5p127_pool127_part_0082)
noncomputable abbrev gPool5p127_pool127_part_0084 : BasePool := (.node gPool5p127_pool127_part_0080
    gPool5p127_pool127_part_0083)
noncomputable abbrev gPool5p127_pool127_part_0085 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0086 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0087 : BasePool := (.node gPool5p127_pool127_part_0085
    gPool5p127_pool127_part_0086)
noncomputable abbrev gPool5p127_pool127_part_0088 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0089 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0090 : BasePool := (.node gPool5p127_pool127_part_0088
    gPool5p127_pool127_part_0089)
noncomputable abbrev gPool5p127_pool127_part_0091 : BasePool := (.node gPool5p127_pool127_part_0087
    gPool5p127_pool127_part_0090)
noncomputable abbrev gPool5p127_pool127_part_0092 : BasePool := (.node gPool5p127_pool127_part_0084
    gPool5p127_pool127_part_0091)
noncomputable abbrev gPool5p127_pool127_part_0093 : BasePool := (.node gPool5p127_pool127_part_0077
    gPool5p127_pool127_part_0092)
noncomputable abbrev gPool5p127_pool127_part_0094 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0095 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0096 : BasePool := (.node gPool5p127_pool127_part_0094
    gPool5p127_pool127_part_0095)
noncomputable abbrev gPool5p127_pool127_part_0097 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0098 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0099 : BasePool := (.node gPool5p127_pool127_part_0097
    gPool5p127_pool127_part_0098)
noncomputable abbrev gPool5p127_pool127_part_0100 : BasePool := (.node gPool5p127_pool127_part_0096
    gPool5p127_pool127_part_0099)
noncomputable abbrev gPool5p127_pool127_part_0101 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0102 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0103 : BasePool := (.node gPool5p127_pool127_part_0101
    gPool5p127_pool127_part_0102)
noncomputable abbrev gPool5p127_pool127_part_0104 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0105 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0106 : BasePool := (.node gPool5p127_pool127_part_0104
    gPool5p127_pool127_part_0105)
noncomputable abbrev gPool5p127_pool127_part_0107 : BasePool := (.node gPool5p127_pool127_part_0103
    gPool5p127_pool127_part_0106)
noncomputable abbrev gPool5p127_pool127_part_0108 : BasePool := (.node gPool5p127_pool127_part_0100
    gPool5p127_pool127_part_0107)
noncomputable abbrev gPool5p127_pool127_part_0109 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0110 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0111 : BasePool := (.node gPool5p127_pool127_part_0109
    gPool5p127_pool127_part_0110)
noncomputable abbrev gPool5p127_pool127_part_0112 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0113 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0114 : BasePool := (.node gPool5p127_pool127_part_0112
    gPool5p127_pool127_part_0113)
noncomputable abbrev gPool5p127_pool127_part_0115 : BasePool := (.node gPool5p127_pool127_part_0111
    gPool5p127_pool127_part_0114)
noncomputable abbrev gPool5p127_pool127_part_0116 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0117 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0118 : BasePool := (.node gPool5p127_pool127_part_0116
    gPool5p127_pool127_part_0117)
noncomputable abbrev gPool5p127_pool127_part_0119 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0120 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0121 : BasePool := (.node gPool5p127_pool127_part_0119
    gPool5p127_pool127_part_0120)
noncomputable abbrev gPool5p127_pool127_part_0122 : BasePool := (.node gPool5p127_pool127_part_0118
    gPool5p127_pool127_part_0121)
noncomputable abbrev gPool5p127_pool127_part_0123 : BasePool := (.node gPool5p127_pool127_part_0115
    gPool5p127_pool127_part_0122)
noncomputable abbrev gPool5p127_pool127_part_0124 : BasePool := (.node gPool5p127_pool127_part_0108
    gPool5p127_pool127_part_0123)
noncomputable abbrev gPool5p127_pool127_part_0125 : BasePool := (.node gPool5p127_pool127_part_0093
    gPool5p127_pool127_part_0124)
noncomputable abbrev gPool5p127_pool127_part_0126 : BasePool := (.node gPool5p127_pool127_part_0062
    gPool5p127_pool127_part_0125)
noncomputable abbrev gPool5p127_pool127_part_0127 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0128 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0129 : BasePool := (.node gPool5p127_pool127_part_0127
    gPool5p127_pool127_part_0128)
noncomputable abbrev gPool5p127_pool127_part_0130 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0131 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0132 : BasePool := (.node gPool5p127_pool127_part_0130
    gPool5p127_pool127_part_0131)
noncomputable abbrev gPool5p127_pool127_part_0133 : BasePool := (.node gPool5p127_pool127_part_0129
    gPool5p127_pool127_part_0132)
noncomputable abbrev gPool5p127_pool127_part_0134 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0135 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0136 : BasePool := (.node gPool5p127_pool127_part_0134
    gPool5p127_pool127_part_0135)
noncomputable abbrev gPool5p127_pool127_part_0137 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0138 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0139 : BasePool := (.node gPool5p127_pool127_part_0137
    gPool5p127_pool127_part_0138)
noncomputable abbrev gPool5p127_pool127_part_0140 : BasePool := (.node gPool5p127_pool127_part_0136
    gPool5p127_pool127_part_0139)
noncomputable abbrev gPool5p127_pool127_part_0141 : BasePool := (.node gPool5p127_pool127_part_0133
    gPool5p127_pool127_part_0140)
noncomputable abbrev gPool5p127_pool127_part_0142 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0143 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0144 : BasePool := (.node gPool5p127_pool127_part_0142
    gPool5p127_pool127_part_0143)
noncomputable abbrev gPool5p127_pool127_part_0145 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0146 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0147 : BasePool := (.node gPool5p127_pool127_part_0145
    gPool5p127_pool127_part_0146)
noncomputable abbrev gPool5p127_pool127_part_0148 : BasePool := (.node gPool5p127_pool127_part_0144
    gPool5p127_pool127_part_0147)
noncomputable abbrev gPool5p127_pool127_part_0149 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0150 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0151 : BasePool := (.node gPool5p127_pool127_part_0149
    gPool5p127_pool127_part_0150)
noncomputable abbrev gPool5p127_pool127_part_0152 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0153 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0154 : BasePool := (.node gPool5p127_pool127_part_0152
    gPool5p127_pool127_part_0153)
noncomputable abbrev gPool5p127_pool127_part_0155 : BasePool := (.node gPool5p127_pool127_part_0151
    gPool5p127_pool127_part_0154)
noncomputable abbrev gPool5p127_pool127_part_0156 : BasePool := (.node gPool5p127_pool127_part_0148
    gPool5p127_pool127_part_0155)
noncomputable abbrev gPool5p127_pool127_part_0157 : BasePool := (.node gPool5p127_pool127_part_0141
    gPool5p127_pool127_part_0156)
noncomputable abbrev gPool5p127_pool127_part_0158 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0159 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0160 : BasePool := (.node gPool5p127_pool127_part_0158
    gPool5p127_pool127_part_0159)
noncomputable abbrev gPool5p127_pool127_part_0161 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0162 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0163 : BasePool := (.node gPool5p127_pool127_part_0161
    gPool5p127_pool127_part_0162)
noncomputable abbrev gPool5p127_pool127_part_0164 : BasePool := (.node gPool5p127_pool127_part_0160
    gPool5p127_pool127_part_0163)
noncomputable abbrev gPool5p127_pool127_part_0165 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0166 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0167 : BasePool := (.node gPool5p127_pool127_part_0165
    gPool5p127_pool127_part_0166)
noncomputable abbrev gPool5p127_pool127_part_0168 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0169 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0170 : BasePool := (.node gPool5p127_pool127_part_0168
    gPool5p127_pool127_part_0169)
noncomputable abbrev gPool5p127_pool127_part_0171 : BasePool := (.node gPool5p127_pool127_part_0167
    gPool5p127_pool127_part_0170)
noncomputable abbrev gPool5p127_pool127_part_0172 : BasePool := (.node gPool5p127_pool127_part_0164
    gPool5p127_pool127_part_0171)
noncomputable abbrev gPool5p127_pool127_part_0173 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0174 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0175 : BasePool := (.node gPool5p127_pool127_part_0173
    gPool5p127_pool127_part_0174)
noncomputable abbrev gPool5p127_pool127_part_0176 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0177 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0178 : BasePool := (.node gPool5p127_pool127_part_0176
    gPool5p127_pool127_part_0177)
noncomputable abbrev gPool5p127_pool127_part_0179 : BasePool := (.node gPool5p127_pool127_part_0175
    gPool5p127_pool127_part_0178)
noncomputable abbrev gPool5p127_pool127_part_0180 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0181 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0182 : BasePool := (.node gPool5p127_pool127_part_0180
    gPool5p127_pool127_part_0181)
noncomputable abbrev gPool5p127_pool127_part_0183 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0184 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0185 : BasePool := (.node gPool5p127_pool127_part_0183
    gPool5p127_pool127_part_0184)
noncomputable abbrev gPool5p127_pool127_part_0186 : BasePool := (.node gPool5p127_pool127_part_0182
    gPool5p127_pool127_part_0185)
noncomputable abbrev gPool5p127_pool127_part_0187 : BasePool := (.node gPool5p127_pool127_part_0179
    gPool5p127_pool127_part_0186)
noncomputable abbrev gPool5p127_pool127_part_0188 : BasePool := (.node gPool5p127_pool127_part_0172
    gPool5p127_pool127_part_0187)
noncomputable abbrev gPool5p127_pool127_part_0189 : BasePool := (.node gPool5p127_pool127_part_0157
    gPool5p127_pool127_part_0188)
noncomputable abbrev gPool5p127_pool127_part_0190 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0191 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0192 : BasePool := (.node gPool5p127_pool127_part_0190
    gPool5p127_pool127_part_0191)
noncomputable abbrev gPool5p127_pool127_part_0193 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0194 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0195 : BasePool := (.node gPool5p127_pool127_part_0193
    gPool5p127_pool127_part_0194)
noncomputable abbrev gPool5p127_pool127_part_0196 : BasePool := (.node gPool5p127_pool127_part_0192
    gPool5p127_pool127_part_0195)
noncomputable abbrev gPool5p127_pool127_part_0197 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0198 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0199 : BasePool := (.node gPool5p127_pool127_part_0197
    gPool5p127_pool127_part_0198)
noncomputable abbrev gPool5p127_pool127_part_0200 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0201 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0202 : BasePool := (.node gPool5p127_pool127_part_0200
    gPool5p127_pool127_part_0201)
noncomputable abbrev gPool5p127_pool127_part_0203 : BasePool := (.node gPool5p127_pool127_part_0199
    gPool5p127_pool127_part_0202)
noncomputable abbrev gPool5p127_pool127_part_0204 : BasePool := (.node gPool5p127_pool127_part_0196
    gPool5p127_pool127_part_0203)
noncomputable abbrev gPool5p127_pool127_part_0205 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0206 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0207 : BasePool := (.node gPool5p127_pool127_part_0205
    gPool5p127_pool127_part_0206)
noncomputable abbrev gPool5p127_pool127_part_0208 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0209 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0210 : BasePool := (.node gPool5p127_pool127_part_0208
    gPool5p127_pool127_part_0209)
noncomputable abbrev gPool5p127_pool127_part_0211 : BasePool := (.node gPool5p127_pool127_part_0207
    gPool5p127_pool127_part_0210)
noncomputable abbrev gPool5p127_pool127_part_0212 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0213 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0214 : BasePool := (.node gPool5p127_pool127_part_0212
    gPool5p127_pool127_part_0213)
noncomputable abbrev gPool5p127_pool127_part_0215 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0216 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0217 : BasePool := (.node gPool5p127_pool127_part_0215
    gPool5p127_pool127_part_0216)
noncomputable abbrev gPool5p127_pool127_part_0218 : BasePool := (.node gPool5p127_pool127_part_0214
    gPool5p127_pool127_part_0217)
noncomputable abbrev gPool5p127_pool127_part_0219 : BasePool := (.node gPool5p127_pool127_part_0211
    gPool5p127_pool127_part_0218)
noncomputable abbrev gPool5p127_pool127_part_0220 : BasePool := (.node gPool5p127_pool127_part_0204
    gPool5p127_pool127_part_0219)
noncomputable abbrev gPool5p127_pool127_part_0221 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0222 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0223 : BasePool := (.node gPool5p127_pool127_part_0221
    gPool5p127_pool127_part_0222)
noncomputable abbrev gPool5p127_pool127_part_0224 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0225 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0226 : BasePool := (.node gPool5p127_pool127_part_0224
    gPool5p127_pool127_part_0225)
noncomputable abbrev gPool5p127_pool127_part_0227 : BasePool := (.node gPool5p127_pool127_part_0223
    gPool5p127_pool127_part_0226)
noncomputable abbrev gPool5p127_pool127_part_0228 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0229 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0230 : BasePool := (.node gPool5p127_pool127_part_0228
    gPool5p127_pool127_part_0229)
noncomputable abbrev gPool5p127_pool127_part_0231 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0232 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0233 : BasePool := (.node gPool5p127_pool127_part_0231
    gPool5p127_pool127_part_0232)
noncomputable abbrev gPool5p127_pool127_part_0234 : BasePool := (.node gPool5p127_pool127_part_0230
    gPool5p127_pool127_part_0233)
noncomputable abbrev gPool5p127_pool127_part_0235 : BasePool := (.node gPool5p127_pool127_part_0227
    gPool5p127_pool127_part_0234)
noncomputable abbrev gPool5p127_pool127_part_0236 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0237 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0238 : BasePool := (.node gPool5p127_pool127_part_0236
    gPool5p127_pool127_part_0237)
noncomputable abbrev gPool5p127_pool127_part_0239 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0240 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0241 : BasePool := (.node gPool5p127_pool127_part_0239
    gPool5p127_pool127_part_0240)
noncomputable abbrev gPool5p127_pool127_part_0242 : BasePool := (.node gPool5p127_pool127_part_0238
    gPool5p127_pool127_part_0241)
noncomputable abbrev gPool5p127_pool127_part_0243 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0244 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0245 : BasePool := (.node gPool5p127_pool127_part_0243
    gPool5p127_pool127_part_0244)
noncomputable abbrev gPool5p127_pool127_part_0246 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0247 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0248 : BasePool := (.node gPool5p127_pool127_part_0246
    gPool5p127_pool127_part_0247)
noncomputable abbrev gPool5p127_pool127_part_0249 : BasePool := (.node gPool5p127_pool127_part_0245
    gPool5p127_pool127_part_0248)
noncomputable abbrev gPool5p127_pool127_part_0250 : BasePool := (.node gPool5p127_pool127_part_0242
    gPool5p127_pool127_part_0249)
noncomputable abbrev gPool5p127_pool127_part_0251 : BasePool := (.node gPool5p127_pool127_part_0235
    gPool5p127_pool127_part_0250)
noncomputable abbrev gPool5p127_pool127_part_0252 : BasePool := (.node gPool5p127_pool127_part_0220
    gPool5p127_pool127_part_0251)
noncomputable abbrev gPool5p127_pool127_part_0253 : BasePool := (.node gPool5p127_pool127_part_0189
    gPool5p127_pool127_part_0252)
noncomputable abbrev gPool5p127_pool127_part_0254 : BasePool := (.node gPool5p127_pool127_part_0126
    gPool5p127_pool127_part_0253)
noncomputable abbrev gPool5p127_pool127_part_0255 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0256 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0257 : BasePool := (.node gPool5p127_pool127_part_0255
    gPool5p127_pool127_part_0256)
noncomputable abbrev gPool5p127_pool127_part_0258 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0259 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0260 : BasePool := (.node gPool5p127_pool127_part_0258
    gPool5p127_pool127_part_0259)
noncomputable abbrev gPool5p127_pool127_part_0261 : BasePool := (.node gPool5p127_pool127_part_0257
    gPool5p127_pool127_part_0260)
noncomputable abbrev gPool5p127_pool127_part_0262 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0263 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0264 : BasePool := (.node gPool5p127_pool127_part_0262
    gPool5p127_pool127_part_0263)
noncomputable abbrev gPool5p127_pool127_part_0265 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0266 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0267 : BasePool := (.node gPool5p127_pool127_part_0265
    gPool5p127_pool127_part_0266)
noncomputable abbrev gPool5p127_pool127_part_0268 : BasePool := (.node gPool5p127_pool127_part_0264
    gPool5p127_pool127_part_0267)
noncomputable abbrev gPool5p127_pool127_part_0269 : BasePool := (.node gPool5p127_pool127_part_0261
    gPool5p127_pool127_part_0268)
noncomputable abbrev gPool5p127_pool127_part_0270 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0271 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0272 : BasePool := (.node gPool5p127_pool127_part_0270
    gPool5p127_pool127_part_0271)
noncomputable abbrev gPool5p127_pool127_part_0273 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0274 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0275 : BasePool := (.node gPool5p127_pool127_part_0273
    gPool5p127_pool127_part_0274)
noncomputable abbrev gPool5p127_pool127_part_0276 : BasePool := (.node gPool5p127_pool127_part_0272
    gPool5p127_pool127_part_0275)
noncomputable abbrev gPool5p127_pool127_part_0277 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0278 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0279 : BasePool := (.node gPool5p127_pool127_part_0277
    gPool5p127_pool127_part_0278)
noncomputable abbrev gPool5p127_pool127_part_0280 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0281 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0282 : BasePool := (.node gPool5p127_pool127_part_0280
    gPool5p127_pool127_part_0281)
noncomputable abbrev gPool5p127_pool127_part_0283 : BasePool := (.node gPool5p127_pool127_part_0279
    gPool5p127_pool127_part_0282)
noncomputable abbrev gPool5p127_pool127_part_0284 : BasePool := (.node gPool5p127_pool127_part_0276
    gPool5p127_pool127_part_0283)
noncomputable abbrev gPool5p127_pool127_part_0285 : BasePool := (.node gPool5p127_pool127_part_0269
    gPool5p127_pool127_part_0284)
noncomputable abbrev gPool5p127_pool127_part_0286 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0287 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0288 : BasePool := (.node gPool5p127_pool127_part_0286
    gPool5p127_pool127_part_0287)
noncomputable abbrev gPool5p127_pool127_part_0289 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0290 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0291 : BasePool := (.node gPool5p127_pool127_part_0289
    gPool5p127_pool127_part_0290)
noncomputable abbrev gPool5p127_pool127_part_0292 : BasePool := (.node gPool5p127_pool127_part_0288
    gPool5p127_pool127_part_0291)
noncomputable abbrev gPool5p127_pool127_part_0293 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0294 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0295 : BasePool := (.node gPool5p127_pool127_part_0293
    gPool5p127_pool127_part_0294)
noncomputable abbrev gPool5p127_pool127_part_0296 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0297 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0298 : BasePool := (.node gPool5p127_pool127_part_0296
    gPool5p127_pool127_part_0297)
noncomputable abbrev gPool5p127_pool127_part_0299 : BasePool := (.node gPool5p127_pool127_part_0295
    gPool5p127_pool127_part_0298)
noncomputable abbrev gPool5p127_pool127_part_0300 : BasePool := (.node gPool5p127_pool127_part_0292
    gPool5p127_pool127_part_0299)
noncomputable abbrev gPool5p127_pool127_part_0301 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0302 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0303 : BasePool := (.node gPool5p127_pool127_part_0301
    gPool5p127_pool127_part_0302)
noncomputable abbrev gPool5p127_pool127_part_0304 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0305 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0306 : BasePool := (.node gPool5p127_pool127_part_0304
    gPool5p127_pool127_part_0305)
noncomputable abbrev gPool5p127_pool127_part_0307 : BasePool := (.node gPool5p127_pool127_part_0303
    gPool5p127_pool127_part_0306)
noncomputable abbrev gPool5p127_pool127_part_0308 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0309 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0310 : BasePool := (.node gPool5p127_pool127_part_0308
    gPool5p127_pool127_part_0309)
noncomputable abbrev gPool5p127_pool127_part_0311 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0312 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0313 : BasePool := (.node gPool5p127_pool127_part_0311
    gPool5p127_pool127_part_0312)
noncomputable abbrev gPool5p127_pool127_part_0314 : BasePool := (.node gPool5p127_pool127_part_0310
    gPool5p127_pool127_part_0313)
noncomputable abbrev gPool5p127_pool127_part_0315 : BasePool := (.node gPool5p127_pool127_part_0307
    gPool5p127_pool127_part_0314)
noncomputable abbrev gPool5p127_pool127_part_0316 : BasePool := (.node gPool5p127_pool127_part_0300
    gPool5p127_pool127_part_0315)
noncomputable abbrev gPool5p127_pool127_part_0317 : BasePool := (.node gPool5p127_pool127_part_0285
    gPool5p127_pool127_part_0316)
noncomputable abbrev gPool5p127_pool127_part_0318 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0319 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0320 : BasePool := (.node gPool5p127_pool127_part_0318
    gPool5p127_pool127_part_0319)
noncomputable abbrev gPool5p127_pool127_part_0321 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0322 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0323 : BasePool := (.node gPool5p127_pool127_part_0321
    gPool5p127_pool127_part_0322)
noncomputable abbrev gPool5p127_pool127_part_0324 : BasePool := (.node gPool5p127_pool127_part_0320
    gPool5p127_pool127_part_0323)
noncomputable abbrev gPool5p127_pool127_part_0325 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0326 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0327 : BasePool := (.node gPool5p127_pool127_part_0325
    gPool5p127_pool127_part_0326)
noncomputable abbrev gPool5p127_pool127_part_0328 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0329 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0330 : BasePool := (.node gPool5p127_pool127_part_0328
    gPool5p127_pool127_part_0329)
noncomputable abbrev gPool5p127_pool127_part_0331 : BasePool := (.node gPool5p127_pool127_part_0327
    gPool5p127_pool127_part_0330)
noncomputable abbrev gPool5p127_pool127_part_0332 : BasePool := (.node gPool5p127_pool127_part_0324
    gPool5p127_pool127_part_0331)
noncomputable abbrev gPool5p127_pool127_part_0333 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0334 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0335 : BasePool := (.node gPool5p127_pool127_part_0333
    gPool5p127_pool127_part_0334)
noncomputable abbrev gPool5p127_pool127_part_0336 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0337 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0338 : BasePool := (.node gPool5p127_pool127_part_0336
    gPool5p127_pool127_part_0337)
noncomputable abbrev gPool5p127_pool127_part_0339 : BasePool := (.node gPool5p127_pool127_part_0335
    gPool5p127_pool127_part_0338)
noncomputable abbrev gPool5p127_pool127_part_0340 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0341 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0342 : BasePool := (.node gPool5p127_pool127_part_0340
    gPool5p127_pool127_part_0341)
noncomputable abbrev gPool5p127_pool127_part_0343 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0344 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0345 : BasePool := (.node gPool5p127_pool127_part_0343
    gPool5p127_pool127_part_0344)
noncomputable abbrev gPool5p127_pool127_part_0346 : BasePool := (.node gPool5p127_pool127_part_0342
    gPool5p127_pool127_part_0345)
noncomputable abbrev gPool5p127_pool127_part_0347 : BasePool := (.node gPool5p127_pool127_part_0339
    gPool5p127_pool127_part_0346)
noncomputable abbrev gPool5p127_pool127_part_0348 : BasePool := (.node gPool5p127_pool127_part_0332
    gPool5p127_pool127_part_0347)
noncomputable abbrev gPool5p127_pool127_part_0349 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0350 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0351 : BasePool := (.node gPool5p127_pool127_part_0349
    gPool5p127_pool127_part_0350)
noncomputable abbrev gPool5p127_pool127_part_0352 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0353 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0354 : BasePool := (.node gPool5p127_pool127_part_0352
    gPool5p127_pool127_part_0353)
noncomputable abbrev gPool5p127_pool127_part_0355 : BasePool := (.node gPool5p127_pool127_part_0351
    gPool5p127_pool127_part_0354)
noncomputable abbrev gPool5p127_pool127_part_0356 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0357 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0358 : BasePool := (.node gPool5p127_pool127_part_0356
    gPool5p127_pool127_part_0357)
noncomputable abbrev gPool5p127_pool127_part_0359 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0360 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0361 : BasePool := (.node gPool5p127_pool127_part_0359
    gPool5p127_pool127_part_0360)
noncomputable abbrev gPool5p127_pool127_part_0362 : BasePool := (.node gPool5p127_pool127_part_0358
    gPool5p127_pool127_part_0361)
noncomputable abbrev gPool5p127_pool127_part_0363 : BasePool := (.node gPool5p127_pool127_part_0355
    gPool5p127_pool127_part_0362)
noncomputable abbrev gPool5p127_pool127_part_0364 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0365 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0366 : BasePool := (.node gPool5p127_pool127_part_0364
    gPool5p127_pool127_part_0365)
noncomputable abbrev gPool5p127_pool127_part_0367 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0368 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0369 : BasePool := (.node gPool5p127_pool127_part_0367
    gPool5p127_pool127_part_0368)
noncomputable abbrev gPool5p127_pool127_part_0370 : BasePool := (.node gPool5p127_pool127_part_0366
    gPool5p127_pool127_part_0369)
noncomputable abbrev gPool5p127_pool127_part_0371 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0372 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0373 : BasePool := (.node gPool5p127_pool127_part_0371
    gPool5p127_pool127_part_0372)
noncomputable abbrev gPool5p127_pool127_part_0374 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0375 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0376 : BasePool := (.node gPool5p127_pool127_part_0374
    gPool5p127_pool127_part_0375)
noncomputable abbrev gPool5p127_pool127_part_0377 : BasePool := (.node gPool5p127_pool127_part_0373
    gPool5p127_pool127_part_0376)
noncomputable abbrev gPool5p127_pool127_part_0378 : BasePool := (.node gPool5p127_pool127_part_0370
    gPool5p127_pool127_part_0377)
noncomputable abbrev gPool5p127_pool127_part_0379 : BasePool := (.node gPool5p127_pool127_part_0363
    gPool5p127_pool127_part_0378)
noncomputable abbrev gPool5p127_pool127_part_0380 : BasePool := (.node gPool5p127_pool127_part_0348
    gPool5p127_pool127_part_0379)
noncomputable abbrev gPool5p127_pool127_part_0381 : BasePool := (.node gPool5p127_pool127_part_0317
    gPool5p127_pool127_part_0380)
noncomputable abbrev gPool5p127_pool127_part_0382 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0383 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0384 : BasePool := (.node gPool5p127_pool127_part_0382
    gPool5p127_pool127_part_0383)
noncomputable abbrev gPool5p127_pool127_part_0385 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0386 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0387 : BasePool := (.node gPool5p127_pool127_part_0385
    gPool5p127_pool127_part_0386)
noncomputable abbrev gPool5p127_pool127_part_0388 : BasePool := (.node gPool5p127_pool127_part_0384
    gPool5p127_pool127_part_0387)
noncomputable abbrev gPool5p127_pool127_part_0389 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0390 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0391 : BasePool := (.node gPool5p127_pool127_part_0389
    gPool5p127_pool127_part_0390)
noncomputable abbrev gPool5p127_pool127_part_0392 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0393 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0394 : BasePool := (.node gPool5p127_pool127_part_0392
    gPool5p127_pool127_part_0393)
noncomputable abbrev gPool5p127_pool127_part_0395 : BasePool := (.node gPool5p127_pool127_part_0391
    gPool5p127_pool127_part_0394)
noncomputable abbrev gPool5p127_pool127_part_0396 : BasePool := (.node gPool5p127_pool127_part_0388
    gPool5p127_pool127_part_0395)
noncomputable abbrev gPool5p127_pool127_part_0397 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0398 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0399 : BasePool := (.node gPool5p127_pool127_part_0397
    gPool5p127_pool127_part_0398)
noncomputable abbrev gPool5p127_pool127_part_0400 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0401 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0402 : BasePool := (.node gPool5p127_pool127_part_0400
    gPool5p127_pool127_part_0401)
noncomputable abbrev gPool5p127_pool127_part_0403 : BasePool := (.node gPool5p127_pool127_part_0399
    gPool5p127_pool127_part_0402)
noncomputable abbrev gPool5p127_pool127_part_0404 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0405 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0406 : BasePool := (.node gPool5p127_pool127_part_0404
    gPool5p127_pool127_part_0405)
noncomputable abbrev gPool5p127_pool127_part_0407 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0408 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0409 : BasePool := (.node gPool5p127_pool127_part_0407
    gPool5p127_pool127_part_0408)
noncomputable abbrev gPool5p127_pool127_part_0410 : BasePool := (.node gPool5p127_pool127_part_0406
    gPool5p127_pool127_part_0409)
noncomputable abbrev gPool5p127_pool127_part_0411 : BasePool := (.node gPool5p127_pool127_part_0403
    gPool5p127_pool127_part_0410)
noncomputable abbrev gPool5p127_pool127_part_0412 : BasePool := (.node gPool5p127_pool127_part_0396
    gPool5p127_pool127_part_0411)
noncomputable abbrev gPool5p127_pool127_part_0413 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0414 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0415 : BasePool := (.node gPool5p127_pool127_part_0413
    gPool5p127_pool127_part_0414)
noncomputable abbrev gPool5p127_pool127_part_0416 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0417 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0418 : BasePool := (.node gPool5p127_pool127_part_0416
    gPool5p127_pool127_part_0417)
noncomputable abbrev gPool5p127_pool127_part_0419 : BasePool := (.node gPool5p127_pool127_part_0415
    gPool5p127_pool127_part_0418)
noncomputable abbrev gPool5p127_pool127_part_0420 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0421 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0422 : BasePool := (.node gPool5p127_pool127_part_0420
    gPool5p127_pool127_part_0421)
noncomputable abbrev gPool5p127_pool127_part_0423 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0424 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0425 : BasePool := (.node gPool5p127_pool127_part_0423
    gPool5p127_pool127_part_0424)
noncomputable abbrev gPool5p127_pool127_part_0426 : BasePool := (.node gPool5p127_pool127_part_0422
    gPool5p127_pool127_part_0425)
noncomputable abbrev gPool5p127_pool127_part_0427 : BasePool := (.node gPool5p127_pool127_part_0419
    gPool5p127_pool127_part_0426)
noncomputable abbrev gPool5p127_pool127_part_0428 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0429 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0430 : BasePool := (.node gPool5p127_pool127_part_0428
    gPool5p127_pool127_part_0429)
noncomputable abbrev gPool5p127_pool127_part_0431 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0432 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0433 : BasePool := (.node gPool5p127_pool127_part_0431
    gPool5p127_pool127_part_0432)
noncomputable abbrev gPool5p127_pool127_part_0434 : BasePool := (.node gPool5p127_pool127_part_0430
    gPool5p127_pool127_part_0433)
noncomputable abbrev gPool5p127_pool127_part_0435 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0436 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0437 : BasePool := (.node gPool5p127_pool127_part_0435
    gPool5p127_pool127_part_0436)
noncomputable abbrev gPool5p127_pool127_part_0438 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0439 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0440 : BasePool := (.node gPool5p127_pool127_part_0438
    gPool5p127_pool127_part_0439)
noncomputable abbrev gPool5p127_pool127_part_0441 : BasePool := (.node gPool5p127_pool127_part_0437
    gPool5p127_pool127_part_0440)
noncomputable abbrev gPool5p127_pool127_part_0442 : BasePool := (.node gPool5p127_pool127_part_0434
    gPool5p127_pool127_part_0441)
noncomputable abbrev gPool5p127_pool127_part_0443 : BasePool := (.node gPool5p127_pool127_part_0427
    gPool5p127_pool127_part_0442)
noncomputable abbrev gPool5p127_pool127_part_0444 : BasePool := (.node gPool5p127_pool127_part_0412
    gPool5p127_pool127_part_0443)
noncomputable abbrev gPool5p127_pool127_part_0445 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0446 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0447 : BasePool := (.node gPool5p127_pool127_part_0445
    gPool5p127_pool127_part_0446)
noncomputable abbrev gPool5p127_pool127_part_0448 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0449 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0450 : BasePool := (.node gPool5p127_pool127_part_0448
    gPool5p127_pool127_part_0449)
noncomputable abbrev gPool5p127_pool127_part_0451 : BasePool := (.node gPool5p127_pool127_part_0447
    gPool5p127_pool127_part_0450)
noncomputable abbrev gPool5p127_pool127_part_0452 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0453 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0454 : BasePool := (.node gPool5p127_pool127_part_0452
    gPool5p127_pool127_part_0453)
noncomputable abbrev gPool5p127_pool127_part_0455 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0456 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0457 : BasePool := (.node gPool5p127_pool127_part_0455
    gPool5p127_pool127_part_0456)
noncomputable abbrev gPool5p127_pool127_part_0458 : BasePool := (.node gPool5p127_pool127_part_0454
    gPool5p127_pool127_part_0457)
noncomputable abbrev gPool5p127_pool127_part_0459 : BasePool := (.node gPool5p127_pool127_part_0451
    gPool5p127_pool127_part_0458)
noncomputable abbrev gPool5p127_pool127_part_0460 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0461 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0462 : BasePool := (.node gPool5p127_pool127_part_0460
    gPool5p127_pool127_part_0461)
noncomputable abbrev gPool5p127_pool127_part_0463 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0464 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0465 : BasePool := (.node gPool5p127_pool127_part_0463
    gPool5p127_pool127_part_0464)
noncomputable abbrev gPool5p127_pool127_part_0466 : BasePool := (.node gPool5p127_pool127_part_0462
    gPool5p127_pool127_part_0465)
noncomputable abbrev gPool5p127_pool127_part_0467 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0468 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0469 : BasePool := (.node gPool5p127_pool127_part_0467
    gPool5p127_pool127_part_0468)
noncomputable abbrev gPool5p127_pool127_part_0470 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0471 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0472 : BasePool := (.node gPool5p127_pool127_part_0470
    gPool5p127_pool127_part_0471)
noncomputable abbrev gPool5p127_pool127_part_0473 : BasePool := (.node gPool5p127_pool127_part_0469
    gPool5p127_pool127_part_0472)
noncomputable abbrev gPool5p127_pool127_part_0474 : BasePool := (.node gPool5p127_pool127_part_0466
    gPool5p127_pool127_part_0473)
noncomputable abbrev gPool5p127_pool127_part_0475 : BasePool := (.node gPool5p127_pool127_part_0459
    gPool5p127_pool127_part_0474)
noncomputable abbrev gPool5p127_pool127_part_0476 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0477 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0478 : BasePool := (.node gPool5p127_pool127_part_0476
    gPool5p127_pool127_part_0477)
noncomputable abbrev gPool5p127_pool127_part_0479 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0480 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0481 : BasePool := (.node gPool5p127_pool127_part_0479
    gPool5p127_pool127_part_0480)
noncomputable abbrev gPool5p127_pool127_part_0482 : BasePool := (.node gPool5p127_pool127_part_0478
    gPool5p127_pool127_part_0481)
noncomputable abbrev gPool5p127_pool127_part_0483 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0484 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0485 : BasePool := (.node gPool5p127_pool127_part_0483
    gPool5p127_pool127_part_0484)
noncomputable abbrev gPool5p127_pool127_part_0486 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0487 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0488 : BasePool := (.node gPool5p127_pool127_part_0486
    gPool5p127_pool127_part_0487)
noncomputable abbrev gPool5p127_pool127_part_0489 : BasePool := (.node gPool5p127_pool127_part_0485
    gPool5p127_pool127_part_0488)
noncomputable abbrev gPool5p127_pool127_part_0490 : BasePool := (.node gPool5p127_pool127_part_0482
    gPool5p127_pool127_part_0489)
noncomputable abbrev gPool5p127_pool127_part_0491 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0492 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0493 : BasePool := (.node gPool5p127_pool127_part_0491
    gPool5p127_pool127_part_0492)
noncomputable abbrev gPool5p127_pool127_part_0494 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0495 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0496 : BasePool := (.node gPool5p127_pool127_part_0494
    gPool5p127_pool127_part_0495)
noncomputable abbrev gPool5p127_pool127_part_0497 : BasePool := (.node gPool5p127_pool127_part_0493
    gPool5p127_pool127_part_0496)
noncomputable abbrev gPool5p127_pool127_part_0498 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0499 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
noncomputable abbrev gPool5p127_pool127_part_0500 : BasePool := (.node gPool5p127_pool127_part_0498
    gPool5p127_pool127_part_0499)
noncomputable abbrev gPool5p127_pool127_part_0501 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0502 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
noncomputable abbrev gPool5p127_pool127_part_0503 : BasePool := (.node gPool5p127_pool127_part_0501
    gPool5p127_pool127_part_0502)
noncomputable abbrev gPool5p127_pool127_part_0504 : BasePool := (.node gPool5p127_pool127_part_0500
    gPool5p127_pool127_part_0503)
noncomputable abbrev gPool5p127_pool127_part_0505 : BasePool := (.node gPool5p127_pool127_part_0497
    gPool5p127_pool127_part_0504)
noncomputable abbrev gPool5p127_pool127_part_0506 : BasePool := (.node gPool5p127_pool127_part_0490
    gPool5p127_pool127_part_0505)
noncomputable abbrev gPool5p127_pool127_part_0507 : BasePool := (.node gPool5p127_pool127_part_0475
    gPool5p127_pool127_part_0506)
noncomputable abbrev gPool5p127_pool127_part_0508 : BasePool := (.node gPool5p127_pool127_part_0444
    gPool5p127_pool127_part_0507)
noncomputable abbrev gPool5p127_pool127_part_0509 : BasePool := (.node gPool5p127_pool127_part_0381
    gPool5p127_pool127_part_0508)
noncomputable abbrev gPool5p127_pool127_part_0510 : BasePool := (.node gPool5p127_pool127_part_0254
    gPool5p127_pool127_part_0509)

noncomputable def pool127 : BasePool := gPool5p127_pool127_part_0510

theorem pool127_ok : poolValid 19 23 dirs19 dirs23 pool127 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
