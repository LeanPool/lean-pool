/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p125 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool125` for the quad geo pool5p125 case. -/
noncomputable abbrev gPool5p125_pool125Part0000 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0001 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0002 : BasePool := (.node gPool5p125_pool125Part0000
    gPool5p125_pool125Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0003 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0004 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0005 : BasePool := (.node gPool5p125_pool125Part0003
    gPool5p125_pool125Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0006 : BasePool := (.node gPool5p125_pool125Part0002
    gPool5p125_pool125Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0007 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0008 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0009 : BasePool := (.node gPool5p125_pool125Part0007
    gPool5p125_pool125Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0010 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0011 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0012 : BasePool := (.node gPool5p125_pool125Part0010
    gPool5p125_pool125Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0013 : BasePool := (.node gPool5p125_pool125Part0009
    gPool5p125_pool125Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0014 : BasePool := (.node gPool5p125_pool125Part0006
    gPool5p125_pool125Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0015 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0016 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0017 : BasePool := (.node gPool5p125_pool125Part0015
    gPool5p125_pool125Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0018 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0019 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0020 : BasePool := (.node gPool5p125_pool125Part0018
    gPool5p125_pool125Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0021 : BasePool := (.node gPool5p125_pool125Part0017
    gPool5p125_pool125Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0022 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0023 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0024 : BasePool := (.node gPool5p125_pool125Part0022
    gPool5p125_pool125Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0025 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0026 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0027 : BasePool := (.node gPool5p125_pool125Part0025
    gPool5p125_pool125Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0028 : BasePool := (.node gPool5p125_pool125Part0024
    gPool5p125_pool125Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0029 : BasePool := (.node gPool5p125_pool125Part0021
    gPool5p125_pool125Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0030 : BasePool := (.node gPool5p125_pool125Part0014
    gPool5p125_pool125Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0031 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0032 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0033 : BasePool := (.node gPool5p125_pool125Part0031
    gPool5p125_pool125Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0034 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0035 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0036 : BasePool := (.node gPool5p125_pool125Part0034
    gPool5p125_pool125Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0037 : BasePool := (.node gPool5p125_pool125Part0033
    gPool5p125_pool125Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0038 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0039 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0040 : BasePool := (.node gPool5p125_pool125Part0038
    gPool5p125_pool125Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0041 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0042 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0043 : BasePool := (.node gPool5p125_pool125Part0041
    gPool5p125_pool125Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0044 : BasePool := (.node gPool5p125_pool125Part0040
    gPool5p125_pool125Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0045 : BasePool := (.node gPool5p125_pool125Part0037
    gPool5p125_pool125Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0046 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0047 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0048 : BasePool := (.node gPool5p125_pool125Part0046
    gPool5p125_pool125Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0049 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0050 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0051 : BasePool := (.node gPool5p125_pool125Part0049
    gPool5p125_pool125Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0052 : BasePool := (.node gPool5p125_pool125Part0048
    gPool5p125_pool125Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0053 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0054 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0055 : BasePool := (.node gPool5p125_pool125Part0053
    gPool5p125_pool125Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0056 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0057 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0058 : BasePool := (.node gPool5p125_pool125Part0056
    gPool5p125_pool125Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0059 : BasePool := (.node gPool5p125_pool125Part0055
    gPool5p125_pool125Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0060 : BasePool := (.node gPool5p125_pool125Part0052
    gPool5p125_pool125Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0061 : BasePool := (.node gPool5p125_pool125Part0045
    gPool5p125_pool125Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0062 : BasePool := (.node gPool5p125_pool125Part0030
    gPool5p125_pool125Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0063 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0064 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0065 : BasePool := (.node gPool5p125_pool125Part0063
    gPool5p125_pool125Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0066 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0067 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0068 : BasePool := (.node gPool5p125_pool125Part0066
    gPool5p125_pool125Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0069 : BasePool := (.node gPool5p125_pool125Part0065
    gPool5p125_pool125Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0070 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0071 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0072 : BasePool := (.node gPool5p125_pool125Part0070
    gPool5p125_pool125Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0073 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0074 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0075 : BasePool := (.node gPool5p125_pool125Part0073
    gPool5p125_pool125Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0076 : BasePool := (.node gPool5p125_pool125Part0072
    gPool5p125_pool125Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0077 : BasePool := (.node gPool5p125_pool125Part0069
    gPool5p125_pool125Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0078 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0079 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0080 : BasePool := (.node gPool5p125_pool125Part0078
    gPool5p125_pool125Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0081 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0082 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0083 : BasePool := (.node gPool5p125_pool125Part0081
    gPool5p125_pool125Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0084 : BasePool := (.node gPool5p125_pool125Part0080
    gPool5p125_pool125Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0085 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0086 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0087 : BasePool := (.node gPool5p125_pool125Part0085
    gPool5p125_pool125Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0088 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0089 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0090 : BasePool := (.node gPool5p125_pool125Part0088
    gPool5p125_pool125Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0091 : BasePool := (.node gPool5p125_pool125Part0087
    gPool5p125_pool125Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0092 : BasePool := (.node gPool5p125_pool125Part0084
    gPool5p125_pool125Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0093 : BasePool := (.node gPool5p125_pool125Part0077
    gPool5p125_pool125Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0094 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0095 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0096 : BasePool := (.node gPool5p125_pool125Part0094
    gPool5p125_pool125Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0097 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0098 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0099 : BasePool := (.node gPool5p125_pool125Part0097
    gPool5p125_pool125Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0100 : BasePool := (.node gPool5p125_pool125Part0096
    gPool5p125_pool125Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0101 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0102 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0103 : BasePool := (.node gPool5p125_pool125Part0101
    gPool5p125_pool125Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0104 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0105 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0106 : BasePool := (.node gPool5p125_pool125Part0104
    gPool5p125_pool125Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0107 : BasePool := (.node gPool5p125_pool125Part0103
    gPool5p125_pool125Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0108 : BasePool := (.node gPool5p125_pool125Part0100
    gPool5p125_pool125Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0109 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0110 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0111 : BasePool := (.node gPool5p125_pool125Part0109
    gPool5p125_pool125Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0112 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0113 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0114 : BasePool := (.node gPool5p125_pool125Part0112
    gPool5p125_pool125Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0115 : BasePool := (.node gPool5p125_pool125Part0111
    gPool5p125_pool125Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0116 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0117 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0118 : BasePool := (.node gPool5p125_pool125Part0116
    gPool5p125_pool125Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0119 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0120 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0121 : BasePool := (.node gPool5p125_pool125Part0119
    gPool5p125_pool125Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0122 : BasePool := (.node gPool5p125_pool125Part0118
    gPool5p125_pool125Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0123 : BasePool := (.node gPool5p125_pool125Part0115
    gPool5p125_pool125Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0124 : BasePool := (.node gPool5p125_pool125Part0108
    gPool5p125_pool125Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0125 : BasePool := (.node gPool5p125_pool125Part0093
    gPool5p125_pool125Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0126 : BasePool := (.node gPool5p125_pool125Part0062
    gPool5p125_pool125Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0127 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0128 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0129 : BasePool := (.node gPool5p125_pool125Part0127
    gPool5p125_pool125Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0130 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0131 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0132 : BasePool := (.node gPool5p125_pool125Part0130
    gPool5p125_pool125Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0133 : BasePool := (.node gPool5p125_pool125Part0129
    gPool5p125_pool125Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0134 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0135 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0136 : BasePool := (.node gPool5p125_pool125Part0134
    gPool5p125_pool125Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0137 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0138 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0139 : BasePool := (.node gPool5p125_pool125Part0137
    gPool5p125_pool125Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0140 : BasePool := (.node gPool5p125_pool125Part0136
    gPool5p125_pool125Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0141 : BasePool := (.node gPool5p125_pool125Part0133
    gPool5p125_pool125Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0142 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0143 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0144 : BasePool := (.node gPool5p125_pool125Part0142
    gPool5p125_pool125Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0145 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0146 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0147 : BasePool := (.node gPool5p125_pool125Part0145
    gPool5p125_pool125Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0148 : BasePool := (.node gPool5p125_pool125Part0144
    gPool5p125_pool125Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0149 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0150 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0151 : BasePool := (.node gPool5p125_pool125Part0149
    gPool5p125_pool125Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0152 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0153 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0154 : BasePool := (.node gPool5p125_pool125Part0152
    gPool5p125_pool125Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0155 : BasePool := (.node gPool5p125_pool125Part0151
    gPool5p125_pool125Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0156 : BasePool := (.node gPool5p125_pool125Part0148
    gPool5p125_pool125Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0157 : BasePool := (.node gPool5p125_pool125Part0141
    gPool5p125_pool125Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0158 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0159 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0160 : BasePool := (.node gPool5p125_pool125Part0158
    gPool5p125_pool125Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0161 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0162 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0163 : BasePool := (.node gPool5p125_pool125Part0161
    gPool5p125_pool125Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0164 : BasePool := (.node gPool5p125_pool125Part0160
    gPool5p125_pool125Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0165 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0166 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0167 : BasePool := (.node gPool5p125_pool125Part0165
    gPool5p125_pool125Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0168 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0169 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0170 : BasePool := (.node gPool5p125_pool125Part0168
    gPool5p125_pool125Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0171 : BasePool := (.node gPool5p125_pool125Part0167
    gPool5p125_pool125Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0172 : BasePool := (.node gPool5p125_pool125Part0164
    gPool5p125_pool125Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0173 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0174 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0175 : BasePool := (.node gPool5p125_pool125Part0173
    gPool5p125_pool125Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0176 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0177 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0178 : BasePool := (.node gPool5p125_pool125Part0176
    gPool5p125_pool125Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0179 : BasePool := (.node gPool5p125_pool125Part0175
    gPool5p125_pool125Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0180 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0181 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0182 : BasePool := (.node gPool5p125_pool125Part0180
    gPool5p125_pool125Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0183 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0184 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0185 : BasePool := (.node gPool5p125_pool125Part0183
    gPool5p125_pool125Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0186 : BasePool := (.node gPool5p125_pool125Part0182
    gPool5p125_pool125Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0187 : BasePool := (.node gPool5p125_pool125Part0179
    gPool5p125_pool125Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0188 : BasePool := (.node gPool5p125_pool125Part0172
    gPool5p125_pool125Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0189 : BasePool := (.node gPool5p125_pool125Part0157
    gPool5p125_pool125Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0190 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0191 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0192 : BasePool := (.node gPool5p125_pool125Part0190
    gPool5p125_pool125Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0193 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0194 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0195 : BasePool := (.node gPool5p125_pool125Part0193
    gPool5p125_pool125Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0196 : BasePool := (.node gPool5p125_pool125Part0192
    gPool5p125_pool125Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0197 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0198 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0199 : BasePool := (.node gPool5p125_pool125Part0197
    gPool5p125_pool125Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0200 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0201 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0202 : BasePool := (.node gPool5p125_pool125Part0200
    gPool5p125_pool125Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0203 : BasePool := (.node gPool5p125_pool125Part0199
    gPool5p125_pool125Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0204 : BasePool := (.node gPool5p125_pool125Part0196
    gPool5p125_pool125Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0205 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0206 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0207 : BasePool := (.node gPool5p125_pool125Part0205
    gPool5p125_pool125Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0208 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0209 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0210 : BasePool := (.node gPool5p125_pool125Part0208
    gPool5p125_pool125Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0211 : BasePool := (.node gPool5p125_pool125Part0207
    gPool5p125_pool125Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0212 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0213 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0214 : BasePool := (.node gPool5p125_pool125Part0212
    gPool5p125_pool125Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0215 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0216 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0217 : BasePool := (.node gPool5p125_pool125Part0215
    gPool5p125_pool125Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0218 : BasePool := (.node gPool5p125_pool125Part0214
    gPool5p125_pool125Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0219 : BasePool := (.node gPool5p125_pool125Part0211
    gPool5p125_pool125Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0220 : BasePool := (.node gPool5p125_pool125Part0204
    gPool5p125_pool125Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0221 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0222 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0223 : BasePool := (.node gPool5p125_pool125Part0221
    gPool5p125_pool125Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0224 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0225 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0226 : BasePool := (.node gPool5p125_pool125Part0224
    gPool5p125_pool125Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0227 : BasePool := (.node gPool5p125_pool125Part0223
    gPool5p125_pool125Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0228 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0229 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0230 : BasePool := (.node gPool5p125_pool125Part0228
    gPool5p125_pool125Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0231 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0232 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0233 : BasePool := (.node gPool5p125_pool125Part0231
    gPool5p125_pool125Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0234 : BasePool := (.node gPool5p125_pool125Part0230
    gPool5p125_pool125Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0235 : BasePool := (.node gPool5p125_pool125Part0227
    gPool5p125_pool125Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0236 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0237 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0238 : BasePool := (.node gPool5p125_pool125Part0236
    gPool5p125_pool125Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0239 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0240 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0241 : BasePool := (.node gPool5p125_pool125Part0239
    gPool5p125_pool125Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0242 : BasePool := (.node gPool5p125_pool125Part0238
    gPool5p125_pool125Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0243 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0244 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0245 : BasePool := (.node gPool5p125_pool125Part0243
    gPool5p125_pool125Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0246 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0247 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0248 : BasePool := (.node gPool5p125_pool125Part0246
    gPool5p125_pool125Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0249 : BasePool := (.node gPool5p125_pool125Part0245
    gPool5p125_pool125Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0250 : BasePool := (.node gPool5p125_pool125Part0242
    gPool5p125_pool125Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0251 : BasePool := (.node gPool5p125_pool125Part0235
    gPool5p125_pool125Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0252 : BasePool := (.node gPool5p125_pool125Part0220
    gPool5p125_pool125Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0253 : BasePool := (.node gPool5p125_pool125Part0189
    gPool5p125_pool125Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0254 : BasePool := (.node gPool5p125_pool125Part0126
    gPool5p125_pool125Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0255 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0256 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0257 : BasePool := (.node gPool5p125_pool125Part0255
    gPool5p125_pool125Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0258 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0259 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0260 : BasePool := (.node gPool5p125_pool125Part0258
    gPool5p125_pool125Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0261 : BasePool := (.node gPool5p125_pool125Part0257
    gPool5p125_pool125Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0262 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0263 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0264 : BasePool := (.node gPool5p125_pool125Part0262
    gPool5p125_pool125Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0265 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0266 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0267 : BasePool := (.node gPool5p125_pool125Part0265
    gPool5p125_pool125Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0268 : BasePool := (.node gPool5p125_pool125Part0264
    gPool5p125_pool125Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0269 : BasePool := (.node gPool5p125_pool125Part0261
    gPool5p125_pool125Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0270 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0271 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0272 : BasePool := (.node gPool5p125_pool125Part0270
    gPool5p125_pool125Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0273 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0274 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0275 : BasePool := (.node gPool5p125_pool125Part0273
    gPool5p125_pool125Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0276 : BasePool := (.node gPool5p125_pool125Part0272
    gPool5p125_pool125Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0277 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0278 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0279 : BasePool := (.node gPool5p125_pool125Part0277
    gPool5p125_pool125Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0280 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0281 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0282 : BasePool := (.node gPool5p125_pool125Part0280
    gPool5p125_pool125Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0283 : BasePool := (.node gPool5p125_pool125Part0279
    gPool5p125_pool125Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0284 : BasePool := (.node gPool5p125_pool125Part0276
    gPool5p125_pool125Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0285 : BasePool := (.node gPool5p125_pool125Part0269
    gPool5p125_pool125Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0286 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0287 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0288 : BasePool := (.node gPool5p125_pool125Part0286
    gPool5p125_pool125Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0289 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0290 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0291 : BasePool := (.node gPool5p125_pool125Part0289
    gPool5p125_pool125Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0292 : BasePool := (.node gPool5p125_pool125Part0288
    gPool5p125_pool125Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0293 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0294 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0295 : BasePool := (.node gPool5p125_pool125Part0293
    gPool5p125_pool125Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0296 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0297 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0298 : BasePool := (.node gPool5p125_pool125Part0296
    gPool5p125_pool125Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0299 : BasePool := (.node gPool5p125_pool125Part0295
    gPool5p125_pool125Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0300 : BasePool := (.node gPool5p125_pool125Part0292
    gPool5p125_pool125Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0301 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0302 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0303 : BasePool := (.node gPool5p125_pool125Part0301
    gPool5p125_pool125Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0304 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0305 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0306 : BasePool := (.node gPool5p125_pool125Part0304
    gPool5p125_pool125Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0307 : BasePool := (.node gPool5p125_pool125Part0303
    gPool5p125_pool125Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0308 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0309 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0310 : BasePool := (.node gPool5p125_pool125Part0308
    gPool5p125_pool125Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0311 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0312 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0313 : BasePool := (.node gPool5p125_pool125Part0311
    gPool5p125_pool125Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0314 : BasePool := (.node gPool5p125_pool125Part0310
    gPool5p125_pool125Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0315 : BasePool := (.node gPool5p125_pool125Part0307
    gPool5p125_pool125Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0316 : BasePool := (.node gPool5p125_pool125Part0300
    gPool5p125_pool125Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0317 : BasePool := (.node gPool5p125_pool125Part0285
    gPool5p125_pool125Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0318 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0319 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0320 : BasePool := (.node gPool5p125_pool125Part0318
    gPool5p125_pool125Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0321 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0322 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0323 : BasePool := (.node gPool5p125_pool125Part0321
    gPool5p125_pool125Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0324 : BasePool := (.node gPool5p125_pool125Part0320
    gPool5p125_pool125Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0325 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0326 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0327 : BasePool := (.node gPool5p125_pool125Part0325
    gPool5p125_pool125Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0328 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0329 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0330 : BasePool := (.node gPool5p125_pool125Part0328
    gPool5p125_pool125Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0331 : BasePool := (.node gPool5p125_pool125Part0327
    gPool5p125_pool125Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0332 : BasePool := (.node gPool5p125_pool125Part0324
    gPool5p125_pool125Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0333 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0334 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0335 : BasePool := (.node gPool5p125_pool125Part0333
    gPool5p125_pool125Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0336 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0337 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0338 : BasePool := (.node gPool5p125_pool125Part0336
    gPool5p125_pool125Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0339 : BasePool := (.node gPool5p125_pool125Part0335
    gPool5p125_pool125Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0340 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0341 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0342 : BasePool := (.node gPool5p125_pool125Part0340
    gPool5p125_pool125Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0343 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0344 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0345 : BasePool := (.node gPool5p125_pool125Part0343
    gPool5p125_pool125Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0346 : BasePool := (.node gPool5p125_pool125Part0342
    gPool5p125_pool125Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0347 : BasePool := (.node gPool5p125_pool125Part0339
    gPool5p125_pool125Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0348 : BasePool := (.node gPool5p125_pool125Part0332
    gPool5p125_pool125Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0349 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0350 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0351 : BasePool := (.node gPool5p125_pool125Part0349
    gPool5p125_pool125Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0352 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0353 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0354 : BasePool := (.node gPool5p125_pool125Part0352
    gPool5p125_pool125Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0355 : BasePool := (.node gPool5p125_pool125Part0351
    gPool5p125_pool125Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0356 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0357 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0358 : BasePool := (.node gPool5p125_pool125Part0356
    gPool5p125_pool125Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0359 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0360 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0361 : BasePool := (.node gPool5p125_pool125Part0359
    gPool5p125_pool125Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0362 : BasePool := (.node gPool5p125_pool125Part0358
    gPool5p125_pool125Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0363 : BasePool := (.node gPool5p125_pool125Part0355
    gPool5p125_pool125Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0364 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0365 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0366 : BasePool := (.node gPool5p125_pool125Part0364
    gPool5p125_pool125Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0367 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0368 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0369 : BasePool := (.node gPool5p125_pool125Part0367
    gPool5p125_pool125Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0370 : BasePool := (.node gPool5p125_pool125Part0366
    gPool5p125_pool125Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0371 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0372 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0373 : BasePool := (.node gPool5p125_pool125Part0371
    gPool5p125_pool125Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0374 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0375 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0376 : BasePool := (.node gPool5p125_pool125Part0374
    gPool5p125_pool125Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0377 : BasePool := (.node gPool5p125_pool125Part0373
    gPool5p125_pool125Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0378 : BasePool := (.node gPool5p125_pool125Part0370
    gPool5p125_pool125Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0379 : BasePool := (.node gPool5p125_pool125Part0363
    gPool5p125_pool125Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0380 : BasePool := (.node gPool5p125_pool125Part0348
    gPool5p125_pool125Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0381 : BasePool := (.node gPool5p125_pool125Part0317
    gPool5p125_pool125Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0382 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0383 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0384 : BasePool := (.node gPool5p125_pool125Part0382
    gPool5p125_pool125Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0385 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0386 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0387 : BasePool := (.node gPool5p125_pool125Part0385
    gPool5p125_pool125Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0388 : BasePool := (.node gPool5p125_pool125Part0384
    gPool5p125_pool125Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0389 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0390 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0391 : BasePool := (.node gPool5p125_pool125Part0389
    gPool5p125_pool125Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0392 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0393 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0394 : BasePool := (.node gPool5p125_pool125Part0392
    gPool5p125_pool125Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0395 : BasePool := (.node gPool5p125_pool125Part0391
    gPool5p125_pool125Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0396 : BasePool := (.node gPool5p125_pool125Part0388
    gPool5p125_pool125Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0397 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0398 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0399 : BasePool := (.node gPool5p125_pool125Part0397
    gPool5p125_pool125Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0400 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0401 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0402 : BasePool := (.node gPool5p125_pool125Part0400
    gPool5p125_pool125Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0403 : BasePool := (.node gPool5p125_pool125Part0399
    gPool5p125_pool125Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0404 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0405 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0406 : BasePool := (.node gPool5p125_pool125Part0404
    gPool5p125_pool125Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0407 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0408 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0409 : BasePool := (.node gPool5p125_pool125Part0407
    gPool5p125_pool125Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0410 : BasePool := (.node gPool5p125_pool125Part0406
    gPool5p125_pool125Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0411 : BasePool := (.node gPool5p125_pool125Part0403
    gPool5p125_pool125Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0412 : BasePool := (.node gPool5p125_pool125Part0396
    gPool5p125_pool125Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0413 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0414 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0415 : BasePool := (.node gPool5p125_pool125Part0413
    gPool5p125_pool125Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0416 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0417 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0418 : BasePool := (.node gPool5p125_pool125Part0416
    gPool5p125_pool125Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0419 : BasePool := (.node gPool5p125_pool125Part0415
    gPool5p125_pool125Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0420 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0421 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0422 : BasePool := (.node gPool5p125_pool125Part0420
    gPool5p125_pool125Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0423 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0424 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0425 : BasePool := (.node gPool5p125_pool125Part0423
    gPool5p125_pool125Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0426 : BasePool := (.node gPool5p125_pool125Part0422
    gPool5p125_pool125Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0427 : BasePool := (.node gPool5p125_pool125Part0419
    gPool5p125_pool125Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0428 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0429 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0430 : BasePool := (.node gPool5p125_pool125Part0428
    gPool5p125_pool125Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0431 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0432 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0433 : BasePool := (.node gPool5p125_pool125Part0431
    gPool5p125_pool125Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0434 : BasePool := (.node gPool5p125_pool125Part0430
    gPool5p125_pool125Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0435 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0436 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0437 : BasePool := (.node gPool5p125_pool125Part0435
    gPool5p125_pool125Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0438 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0439 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0440 : BasePool := (.node gPool5p125_pool125Part0438
    gPool5p125_pool125Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0441 : BasePool := (.node gPool5p125_pool125Part0437
    gPool5p125_pool125Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0442 : BasePool := (.node gPool5p125_pool125Part0434
    gPool5p125_pool125Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0443 : BasePool := (.node gPool5p125_pool125Part0427
    gPool5p125_pool125Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0444 : BasePool := (.node gPool5p125_pool125Part0412
    gPool5p125_pool125Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0445 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0446 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0447 : BasePool := (.node gPool5p125_pool125Part0445
    gPool5p125_pool125Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0448 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0449 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0450 : BasePool := (.node gPool5p125_pool125Part0448
    gPool5p125_pool125Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0451 : BasePool := (.node gPool5p125_pool125Part0447
    gPool5p125_pool125Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0452 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0453 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0454 : BasePool := (.node gPool5p125_pool125Part0452
    gPool5p125_pool125Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0455 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0456 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0457 : BasePool := (.node gPool5p125_pool125Part0455
    gPool5p125_pool125Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0458 : BasePool := (.node gPool5p125_pool125Part0454
    gPool5p125_pool125Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0459 : BasePool := (.node gPool5p125_pool125Part0451
    gPool5p125_pool125Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0460 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0461 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0462 : BasePool := (.node gPool5p125_pool125Part0460
    gPool5p125_pool125Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0463 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0464 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0465 : BasePool := (.node gPool5p125_pool125Part0463
    gPool5p125_pool125Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0466 : BasePool := (.node gPool5p125_pool125Part0462
    gPool5p125_pool125Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0467 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0468 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0469 : BasePool := (.node gPool5p125_pool125Part0467
    gPool5p125_pool125Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0470 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0471 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0472 : BasePool := (.node gPool5p125_pool125Part0470
    gPool5p125_pool125Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0473 : BasePool := (.node gPool5p125_pool125Part0469
    gPool5p125_pool125Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0474 : BasePool := (.node gPool5p125_pool125Part0466
    gPool5p125_pool125Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0475 : BasePool := (.node gPool5p125_pool125Part0459
    gPool5p125_pool125Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0476 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0477 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0478 : BasePool := (.node gPool5p125_pool125Part0476
    gPool5p125_pool125Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0479 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0480 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0481 : BasePool := (.node gPool5p125_pool125Part0479
    gPool5p125_pool125Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0482 : BasePool := (.node gPool5p125_pool125Part0478
    gPool5p125_pool125Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0483 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0484 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0485 : BasePool := (.node gPool5p125_pool125Part0483
    gPool5p125_pool125Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0486 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0487 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0488 : BasePool := (.node gPool5p125_pool125Part0486
    gPool5p125_pool125Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0489 : BasePool := (.node gPool5p125_pool125Part0485
    gPool5p125_pool125Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0490 : BasePool := (.node gPool5p125_pool125Part0482
    gPool5p125_pool125Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0491 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0492 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0493 : BasePool := (.node gPool5p125_pool125Part0491
    gPool5p125_pool125Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0494 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0495 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0496 : BasePool := (.node gPool5p125_pool125Part0494
    gPool5p125_pool125Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0497 : BasePool := (.node gPool5p125_pool125Part0493
    gPool5p125_pool125Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0498 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0499 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0500 : BasePool := (.node gPool5p125_pool125Part0498
    gPool5p125_pool125Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0501 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0502 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0503 : BasePool := (.node gPool5p125_pool125Part0501
    gPool5p125_pool125Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0504 : BasePool := (.node gPool5p125_pool125Part0500
    gPool5p125_pool125Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0505 : BasePool := (.node gPool5p125_pool125Part0497
    gPool5p125_pool125Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0506 : BasePool := (.node gPool5p125_pool125Part0490
    gPool5p125_pool125Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0507 : BasePool := (.node gPool5p125_pool125Part0475
    gPool5p125_pool125Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0508 : BasePool := (.node gPool5p125_pool125Part0444
    gPool5p125_pool125Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0509 : BasePool := (.node gPool5p125_pool125Part0381
    gPool5p125_pool125Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p125_pool125Part0510 : BasePool := (.node gPool5p125_pool125Part0254
    gPool5p125_pool125Part0509)

/-- Generated certificate root. -/
noncomputable def pool125 : BasePool := gPool5p125_pool125Part0510

theorem pool125_ok : poolValid 19 23 dirs19 dirs23 pool125 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
