/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p111 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool111` for the quad geo pool5p111 case. -/
noncomputable abbrev gPool5p111_pool111Part0000 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0001 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0002 : BasePool := (.node gPool5p111_pool111Part0000
    gPool5p111_pool111Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0003 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0004 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0005 : BasePool := (.node gPool5p111_pool111Part0003
    gPool5p111_pool111Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0006 : BasePool := (.node gPool5p111_pool111Part0002
    gPool5p111_pool111Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0007 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0008 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0009 : BasePool := (.node gPool5p111_pool111Part0007
    gPool5p111_pool111Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0010 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0011 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0012 : BasePool := (.node gPool5p111_pool111Part0010
    gPool5p111_pool111Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0013 : BasePool := (.node gPool5p111_pool111Part0009
    gPool5p111_pool111Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0014 : BasePool := (.node gPool5p111_pool111Part0006
    gPool5p111_pool111Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0015 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0016 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0017 : BasePool := (.node gPool5p111_pool111Part0015
    gPool5p111_pool111Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0018 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0019 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0020 : BasePool := (.node gPool5p111_pool111Part0018
    gPool5p111_pool111Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0021 : BasePool := (.node gPool5p111_pool111Part0017
    gPool5p111_pool111Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0022 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0023 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0024 : BasePool := (.node gPool5p111_pool111Part0022
    gPool5p111_pool111Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0025 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0026 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0027 : BasePool := (.node gPool5p111_pool111Part0025
    gPool5p111_pool111Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0028 : BasePool := (.node gPool5p111_pool111Part0024
    gPool5p111_pool111Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0029 : BasePool := (.node gPool5p111_pool111Part0021
    gPool5p111_pool111Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0030 : BasePool := (.node gPool5p111_pool111Part0014
    gPool5p111_pool111Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0031 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0032 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0033 : BasePool := (.node gPool5p111_pool111Part0031
    gPool5p111_pool111Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0034 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0035 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0036 : BasePool := (.node gPool5p111_pool111Part0034
    gPool5p111_pool111Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0037 : BasePool := (.node gPool5p111_pool111Part0033
    gPool5p111_pool111Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0038 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0039 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0040 : BasePool := (.node gPool5p111_pool111Part0038
    gPool5p111_pool111Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0041 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0042 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0043 : BasePool := (.node gPool5p111_pool111Part0041
    gPool5p111_pool111Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0044 : BasePool := (.node gPool5p111_pool111Part0040
    gPool5p111_pool111Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0045 : BasePool := (.node gPool5p111_pool111Part0037
    gPool5p111_pool111Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0046 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0047 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0048 : BasePool := (.node gPool5p111_pool111Part0046
    gPool5p111_pool111Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0049 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0050 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0051 : BasePool := (.node gPool5p111_pool111Part0049
    gPool5p111_pool111Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0052 : BasePool := (.node gPool5p111_pool111Part0048
    gPool5p111_pool111Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0053 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0054 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0055 : BasePool := (.node gPool5p111_pool111Part0053
    gPool5p111_pool111Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0056 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0057 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0058 : BasePool := (.node gPool5p111_pool111Part0056
    gPool5p111_pool111Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0059 : BasePool := (.node gPool5p111_pool111Part0055
    gPool5p111_pool111Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0060 : BasePool := (.node gPool5p111_pool111Part0052
    gPool5p111_pool111Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0061 : BasePool := (.node gPool5p111_pool111Part0045
    gPool5p111_pool111Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0062 : BasePool := (.node gPool5p111_pool111Part0030
    gPool5p111_pool111Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0063 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0064 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0065 : BasePool := (.node gPool5p111_pool111Part0063
    gPool5p111_pool111Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0066 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0067 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0068 : BasePool := (.node gPool5p111_pool111Part0066
    gPool5p111_pool111Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0069 : BasePool := (.node gPool5p111_pool111Part0065
    gPool5p111_pool111Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0070 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0071 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0072 : BasePool := (.node gPool5p111_pool111Part0070
    gPool5p111_pool111Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0073 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0074 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0075 : BasePool := (.node gPool5p111_pool111Part0073
    gPool5p111_pool111Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0076 : BasePool := (.node gPool5p111_pool111Part0072
    gPool5p111_pool111Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0077 : BasePool := (.node gPool5p111_pool111Part0069
    gPool5p111_pool111Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0078 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0079 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0080 : BasePool := (.node gPool5p111_pool111Part0078
    gPool5p111_pool111Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0081 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0082 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0083 : BasePool := (.node gPool5p111_pool111Part0081
    gPool5p111_pool111Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0084 : BasePool := (.node gPool5p111_pool111Part0080
    gPool5p111_pool111Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0085 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0086 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0087 : BasePool := (.node gPool5p111_pool111Part0085
    gPool5p111_pool111Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0088 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0089 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0090 : BasePool := (.node gPool5p111_pool111Part0088
    gPool5p111_pool111Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0091 : BasePool := (.node gPool5p111_pool111Part0087
    gPool5p111_pool111Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0092 : BasePool := (.node gPool5p111_pool111Part0084
    gPool5p111_pool111Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0093 : BasePool := (.node gPool5p111_pool111Part0077
    gPool5p111_pool111Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0094 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0095 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0096 : BasePool := (.node gPool5p111_pool111Part0094
    gPool5p111_pool111Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0097 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0098 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0099 : BasePool := (.node gPool5p111_pool111Part0097
    gPool5p111_pool111Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0100 : BasePool := (.node gPool5p111_pool111Part0096
    gPool5p111_pool111Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0101 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0102 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0103 : BasePool := (.node gPool5p111_pool111Part0101
    gPool5p111_pool111Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0104 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0105 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0106 : BasePool := (.node gPool5p111_pool111Part0104
    gPool5p111_pool111Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0107 : BasePool := (.node gPool5p111_pool111Part0103
    gPool5p111_pool111Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0108 : BasePool := (.node gPool5p111_pool111Part0100
    gPool5p111_pool111Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0109 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0110 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0111 : BasePool := (.node gPool5p111_pool111Part0109
    gPool5p111_pool111Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0112 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0113 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0114 : BasePool := (.node gPool5p111_pool111Part0112
    gPool5p111_pool111Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0115 : BasePool := (.node gPool5p111_pool111Part0111
    gPool5p111_pool111Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0116 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0117 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0118 : BasePool := (.node gPool5p111_pool111Part0116
    gPool5p111_pool111Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0119 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0120 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0121 : BasePool := (.node gPool5p111_pool111Part0119
    gPool5p111_pool111Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0122 : BasePool := (.node gPool5p111_pool111Part0118
    gPool5p111_pool111Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0123 : BasePool := (.node gPool5p111_pool111Part0115
    gPool5p111_pool111Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0124 : BasePool := (.node gPool5p111_pool111Part0108
    gPool5p111_pool111Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0125 : BasePool := (.node gPool5p111_pool111Part0093
    gPool5p111_pool111Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0126 : BasePool := (.node gPool5p111_pool111Part0062
    gPool5p111_pool111Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0127 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0128 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0129 : BasePool := (.node gPool5p111_pool111Part0127
    gPool5p111_pool111Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0130 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0131 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0132 : BasePool := (.node gPool5p111_pool111Part0130
    gPool5p111_pool111Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0133 : BasePool := (.node gPool5p111_pool111Part0129
    gPool5p111_pool111Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0134 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0135 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0136 : BasePool := (.node gPool5p111_pool111Part0134
    gPool5p111_pool111Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0137 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0138 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0139 : BasePool := (.node gPool5p111_pool111Part0137
    gPool5p111_pool111Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0140 : BasePool := (.node gPool5p111_pool111Part0136
    gPool5p111_pool111Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0141 : BasePool := (.node gPool5p111_pool111Part0133
    gPool5p111_pool111Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0142 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0143 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0144 : BasePool := (.node gPool5p111_pool111Part0142
    gPool5p111_pool111Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0145 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0146 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0147 : BasePool := (.node gPool5p111_pool111Part0145
    gPool5p111_pool111Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0148 : BasePool := (.node gPool5p111_pool111Part0144
    gPool5p111_pool111Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0149 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0150 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0151 : BasePool := (.node gPool5p111_pool111Part0149
    gPool5p111_pool111Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0152 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0153 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0154 : BasePool := (.node gPool5p111_pool111Part0152
    gPool5p111_pool111Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0155 : BasePool := (.node gPool5p111_pool111Part0151
    gPool5p111_pool111Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0156 : BasePool := (.node gPool5p111_pool111Part0148
    gPool5p111_pool111Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0157 : BasePool := (.node gPool5p111_pool111Part0141
    gPool5p111_pool111Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0158 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0159 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0160 : BasePool := (.node gPool5p111_pool111Part0158
    gPool5p111_pool111Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0161 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0162 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0163 : BasePool := (.node gPool5p111_pool111Part0161
    gPool5p111_pool111Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0164 : BasePool := (.node gPool5p111_pool111Part0160
    gPool5p111_pool111Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0165 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0166 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0167 : BasePool := (.node gPool5p111_pool111Part0165
    gPool5p111_pool111Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0168 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0169 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0170 : BasePool := (.node gPool5p111_pool111Part0168
    gPool5p111_pool111Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0171 : BasePool := (.node gPool5p111_pool111Part0167
    gPool5p111_pool111Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0172 : BasePool := (.node gPool5p111_pool111Part0164
    gPool5p111_pool111Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0173 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0174 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0175 : BasePool := (.node gPool5p111_pool111Part0173
    gPool5p111_pool111Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0176 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0177 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0178 : BasePool := (.node gPool5p111_pool111Part0176
    gPool5p111_pool111Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0179 : BasePool := (.node gPool5p111_pool111Part0175
    gPool5p111_pool111Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0180 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0181 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0182 : BasePool := (.node gPool5p111_pool111Part0180
    gPool5p111_pool111Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0183 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0184 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0185 : BasePool := (.node gPool5p111_pool111Part0183
    gPool5p111_pool111Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0186 : BasePool := (.node gPool5p111_pool111Part0182
    gPool5p111_pool111Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0187 : BasePool := (.node gPool5p111_pool111Part0179
    gPool5p111_pool111Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0188 : BasePool := (.node gPool5p111_pool111Part0172
    gPool5p111_pool111Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0189 : BasePool := (.node gPool5p111_pool111Part0157
    gPool5p111_pool111Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0190 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0191 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0192 : BasePool := (.node gPool5p111_pool111Part0190
    gPool5p111_pool111Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0193 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0194 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0195 : BasePool := (.node gPool5p111_pool111Part0193
    gPool5p111_pool111Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0196 : BasePool := (.node gPool5p111_pool111Part0192
    gPool5p111_pool111Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0197 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0198 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0199 : BasePool := (.node gPool5p111_pool111Part0197
    gPool5p111_pool111Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0200 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0201 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0202 : BasePool := (.node gPool5p111_pool111Part0200
    gPool5p111_pool111Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0203 : BasePool := (.node gPool5p111_pool111Part0199
    gPool5p111_pool111Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0204 : BasePool := (.node gPool5p111_pool111Part0196
    gPool5p111_pool111Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0205 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0206 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0207 : BasePool := (.node gPool5p111_pool111Part0205
    gPool5p111_pool111Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0208 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0209 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0210 : BasePool := (.node gPool5p111_pool111Part0208
    gPool5p111_pool111Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0211 : BasePool := (.node gPool5p111_pool111Part0207
    gPool5p111_pool111Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0212 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0213 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0214 : BasePool := (.node gPool5p111_pool111Part0212
    gPool5p111_pool111Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0215 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0216 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0217 : BasePool := (.node gPool5p111_pool111Part0215
    gPool5p111_pool111Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0218 : BasePool := (.node gPool5p111_pool111Part0214
    gPool5p111_pool111Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0219 : BasePool := (.node gPool5p111_pool111Part0211
    gPool5p111_pool111Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0220 : BasePool := (.node gPool5p111_pool111Part0204
    gPool5p111_pool111Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0221 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0222 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0223 : BasePool := (.node gPool5p111_pool111Part0221
    gPool5p111_pool111Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0224 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0225 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0226 : BasePool := (.node gPool5p111_pool111Part0224
    gPool5p111_pool111Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0227 : BasePool := (.node gPool5p111_pool111Part0223
    gPool5p111_pool111Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0228 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0229 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0230 : BasePool := (.node gPool5p111_pool111Part0228
    gPool5p111_pool111Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0231 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0232 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0233 : BasePool := (.node gPool5p111_pool111Part0231
    gPool5p111_pool111Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0234 : BasePool := (.node gPool5p111_pool111Part0230
    gPool5p111_pool111Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0235 : BasePool := (.node gPool5p111_pool111Part0227
    gPool5p111_pool111Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0236 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0237 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0238 : BasePool := (.node gPool5p111_pool111Part0236
    gPool5p111_pool111Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0239 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0240 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0241 : BasePool := (.node gPool5p111_pool111Part0239
    gPool5p111_pool111Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0242 : BasePool := (.node gPool5p111_pool111Part0238
    gPool5p111_pool111Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0243 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0244 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0245 : BasePool := (.node gPool5p111_pool111Part0243
    gPool5p111_pool111Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0246 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0247 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0248 : BasePool := (.node gPool5p111_pool111Part0246
    gPool5p111_pool111Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0249 : BasePool := (.node gPool5p111_pool111Part0245
    gPool5p111_pool111Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0250 : BasePool := (.node gPool5p111_pool111Part0242
    gPool5p111_pool111Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0251 : BasePool := (.node gPool5p111_pool111Part0235
    gPool5p111_pool111Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0252 : BasePool := (.node gPool5p111_pool111Part0220
    gPool5p111_pool111Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0253 : BasePool := (.node gPool5p111_pool111Part0189
    gPool5p111_pool111Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0254 : BasePool := (.node gPool5p111_pool111Part0126
    gPool5p111_pool111Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0255 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0256 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0257 : BasePool := (.node gPool5p111_pool111Part0255
    gPool5p111_pool111Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0258 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0259 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0260 : BasePool := (.node gPool5p111_pool111Part0258
    gPool5p111_pool111Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0261 : BasePool := (.node gPool5p111_pool111Part0257
    gPool5p111_pool111Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0262 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0263 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0264 : BasePool := (.node gPool5p111_pool111Part0262
    gPool5p111_pool111Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0265 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0266 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0267 : BasePool := (.node gPool5p111_pool111Part0265
    gPool5p111_pool111Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0268 : BasePool := (.node gPool5p111_pool111Part0264
    gPool5p111_pool111Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0269 : BasePool := (.node gPool5p111_pool111Part0261
    gPool5p111_pool111Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0270 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0271 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0272 : BasePool := (.node gPool5p111_pool111Part0270
    gPool5p111_pool111Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0273 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0274 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0275 : BasePool := (.node gPool5p111_pool111Part0273
    gPool5p111_pool111Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0276 : BasePool := (.node gPool5p111_pool111Part0272
    gPool5p111_pool111Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0277 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0278 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0279 : BasePool := (.node gPool5p111_pool111Part0277
    gPool5p111_pool111Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0280 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0281 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0282 : BasePool := (.node gPool5p111_pool111Part0280
    gPool5p111_pool111Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0283 : BasePool := (.node gPool5p111_pool111Part0279
    gPool5p111_pool111Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0284 : BasePool := (.node gPool5p111_pool111Part0276
    gPool5p111_pool111Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0285 : BasePool := (.node gPool5p111_pool111Part0269
    gPool5p111_pool111Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0286 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0287 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0288 : BasePool := (.node gPool5p111_pool111Part0286
    gPool5p111_pool111Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0289 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0290 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0291 : BasePool := (.node gPool5p111_pool111Part0289
    gPool5p111_pool111Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0292 : BasePool := (.node gPool5p111_pool111Part0288
    gPool5p111_pool111Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0293 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0294 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0295 : BasePool := (.node gPool5p111_pool111Part0293
    gPool5p111_pool111Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0296 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0297 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0298 : BasePool := (.node gPool5p111_pool111Part0296
    gPool5p111_pool111Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0299 : BasePool := (.node gPool5p111_pool111Part0295
    gPool5p111_pool111Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0300 : BasePool := (.node gPool5p111_pool111Part0292
    gPool5p111_pool111Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0301 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0302 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0303 : BasePool := (.node gPool5p111_pool111Part0301
    gPool5p111_pool111Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0304 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0305 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370),
    (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0306 : BasePool := (.node gPool5p111_pool111Part0304
    gPool5p111_pool111Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0307 : BasePool := (.node gPool5p111_pool111Part0303
    gPool5p111_pool111Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0308 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0309 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0310 : BasePool := (.node gPool5p111_pool111Part0308
    gPool5p111_pool111Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0311 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0312 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0313 : BasePool := (.node gPool5p111_pool111Part0311
    gPool5p111_pool111Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0314 : BasePool := (.node gPool5p111_pool111Part0310
    gPool5p111_pool111Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0315 : BasePool := (.node gPool5p111_pool111Part0307
    gPool5p111_pool111Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0316 : BasePool := (.node gPool5p111_pool111Part0300
    gPool5p111_pool111Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0317 : BasePool := (.node gPool5p111_pool111Part0285
    gPool5p111_pool111Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0318 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0319 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0320 : BasePool := (.node gPool5p111_pool111Part0318
    gPool5p111_pool111Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0321 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0322 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0323 : BasePool := (.node gPool5p111_pool111Part0321
    gPool5p111_pool111Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0324 : BasePool := (.node gPool5p111_pool111Part0320
    gPool5p111_pool111Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0325 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0326 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0327 : BasePool := (.node gPool5p111_pool111Part0325
    gPool5p111_pool111Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0328 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0329 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0330 : BasePool := (.node gPool5p111_pool111Part0328
    gPool5p111_pool111Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0331 : BasePool := (.node gPool5p111_pool111Part0327
    gPool5p111_pool111Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0332 : BasePool := (.node gPool5p111_pool111Part0324
    gPool5p111_pool111Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0333 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0334 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0335 : BasePool := (.node gPool5p111_pool111Part0333
    gPool5p111_pool111Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0336 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0337 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0338 : BasePool := (.node gPool5p111_pool111Part0336
    gPool5p111_pool111Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0339 : BasePool := (.node gPool5p111_pool111Part0335
    gPool5p111_pool111Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0340 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0341 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0342 : BasePool := (.node gPool5p111_pool111Part0340
    gPool5p111_pool111Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0343 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0344 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0345 : BasePool := (.node gPool5p111_pool111Part0343
    gPool5p111_pool111Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0346 : BasePool := (.node gPool5p111_pool111Part0342
    gPool5p111_pool111Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0347 : BasePool := (.node gPool5p111_pool111Part0339
    gPool5p111_pool111Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0348 : BasePool := (.node gPool5p111_pool111Part0332
    gPool5p111_pool111Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0349 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0350 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0351 : BasePool := (.node gPool5p111_pool111Part0349
    gPool5p111_pool111Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0352 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0353 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0354 : BasePool := (.node gPool5p111_pool111Part0352
    gPool5p111_pool111Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0355 : BasePool := (.node gPool5p111_pool111Part0351
    gPool5p111_pool111Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0356 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0357 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0358 : BasePool := (.node gPool5p111_pool111Part0356
    gPool5p111_pool111Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0359 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0360 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0361 : BasePool := (.node gPool5p111_pool111Part0359
    gPool5p111_pool111Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0362 : BasePool := (.node gPool5p111_pool111Part0358
    gPool5p111_pool111Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0363 : BasePool := (.node gPool5p111_pool111Part0355
    gPool5p111_pool111Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0364 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0365 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0366 : BasePool := (.node gPool5p111_pool111Part0364
    gPool5p111_pool111Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0367 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0368 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0369 : BasePool := (.node gPool5p111_pool111Part0367
    gPool5p111_pool111Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0370 : BasePool := (.node gPool5p111_pool111Part0366
    gPool5p111_pool111Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0371 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0372 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0373 : BasePool := (.node gPool5p111_pool111Part0371
    gPool5p111_pool111Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0374 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0375 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0376 : BasePool := (.node gPool5p111_pool111Part0374
    gPool5p111_pool111Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0377 : BasePool := (.node gPool5p111_pool111Part0373
    gPool5p111_pool111Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0378 : BasePool := (.node gPool5p111_pool111Part0370
    gPool5p111_pool111Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0379 : BasePool := (.node gPool5p111_pool111Part0363
    gPool5p111_pool111Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0380 : BasePool := (.node gPool5p111_pool111Part0348
    gPool5p111_pool111Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0381 : BasePool := (.node gPool5p111_pool111Part0317
    gPool5p111_pool111Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0382 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0383 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0384 : BasePool := (.node gPool5p111_pool111Part0382
    gPool5p111_pool111Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0385 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0386 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0387 : BasePool := (.node gPool5p111_pool111Part0385
    gPool5p111_pool111Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0388 : BasePool := (.node gPool5p111_pool111Part0384
    gPool5p111_pool111Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0389 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0390 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0391 : BasePool := (.node gPool5p111_pool111Part0389
    gPool5p111_pool111Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0392 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0393 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0394 : BasePool := (.node gPool5p111_pool111Part0392
    gPool5p111_pool111Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0395 : BasePool := (.node gPool5p111_pool111Part0391
    gPool5p111_pool111Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0396 : BasePool := (.node gPool5p111_pool111Part0388
    gPool5p111_pool111Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0397 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0398 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0399 : BasePool := (.node gPool5p111_pool111Part0397
    gPool5p111_pool111Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0400 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0401 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0402 : BasePool := (.node gPool5p111_pool111Part0400
    gPool5p111_pool111Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0403 : BasePool := (.node gPool5p111_pool111Part0399
    gPool5p111_pool111Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0404 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0405 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0406 : BasePool := (.node gPool5p111_pool111Part0404
    gPool5p111_pool111Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0407 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0408 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0409 : BasePool := (.node gPool5p111_pool111Part0407
    gPool5p111_pool111Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0410 : BasePool := (.node gPool5p111_pool111Part0406
    gPool5p111_pool111Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0411 : BasePool := (.node gPool5p111_pool111Part0403
    gPool5p111_pool111Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0412 : BasePool := (.node gPool5p111_pool111Part0396
    gPool5p111_pool111Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0413 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0414 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0415 : BasePool := (.node gPool5p111_pool111Part0413
    gPool5p111_pool111Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0416 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0417 : BasePool := (.leaf ⟨((-2185, -4370,
    -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0418 : BasePool := (.node gPool5p111_pool111Part0416
    gPool5p111_pool111Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0419 : BasePool := (.node gPool5p111_pool111Part0415
    gPool5p111_pool111Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0420 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0421 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0422 : BasePool := (.node gPool5p111_pool111Part0420
    gPool5p111_pool111Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0423 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0424 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0425 : BasePool := (.node gPool5p111_pool111Part0423
    gPool5p111_pool111Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0426 : BasePool := (.node gPool5p111_pool111Part0422
    gPool5p111_pool111Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0427 : BasePool := (.node gPool5p111_pool111Part0419
    gPool5p111_pool111Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0428 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0429 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0430 : BasePool := (.node gPool5p111_pool111Part0428
    gPool5p111_pool111Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0431 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0432 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0433 : BasePool := (.node gPool5p111_pool111Part0431
    gPool5p111_pool111Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0434 : BasePool := (.node gPool5p111_pool111Part0430
    gPool5p111_pool111Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0435 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0436 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0437 : BasePool := (.node gPool5p111_pool111Part0435
    gPool5p111_pool111Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0438 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0439 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0440 : BasePool := (.node gPool5p111_pool111Part0438
    gPool5p111_pool111Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0441 : BasePool := (.node gPool5p111_pool111Part0437
    gPool5p111_pool111Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0442 : BasePool := (.node gPool5p111_pool111Part0434
    gPool5p111_pool111Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0443 : BasePool := (.node gPool5p111_pool111Part0427
    gPool5p111_pool111Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0444 : BasePool := (.node gPool5p111_pool111Part0412
    gPool5p111_pool111Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0445 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0446 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0447 : BasePool := (.node gPool5p111_pool111Part0445
    gPool5p111_pool111Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0448 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0449 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0450 : BasePool := (.node gPool5p111_pool111Part0448
    gPool5p111_pool111Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0451 : BasePool := (.node gPool5p111_pool111Part0447
    gPool5p111_pool111Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0452 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0453 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0454 : BasePool := (.node gPool5p111_pool111Part0452
    gPool5p111_pool111Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0455 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0456 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0457 : BasePool := (.node gPool5p111_pool111Part0455
    gPool5p111_pool111Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0458 : BasePool := (.node gPool5p111_pool111Part0454
    gPool5p111_pool111Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0459 : BasePool := (.node gPool5p111_pool111Part0451
    gPool5p111_pool111Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0460 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0461 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0462 : BasePool := (.node gPool5p111_pool111Part0460
    gPool5p111_pool111Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0463 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0464 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0465 : BasePool := (.node gPool5p111_pool111Part0463
    gPool5p111_pool111Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0466 : BasePool := (.node gPool5p111_pool111Part0462
    gPool5p111_pool111Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0467 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0468 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0469 : BasePool := (.node gPool5p111_pool111Part0467
    gPool5p111_pool111Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0470 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0471 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0472 : BasePool := (.node gPool5p111_pool111Part0470
    gPool5p111_pool111Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0473 : BasePool := (.node gPool5p111_pool111Part0469
    gPool5p111_pool111Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0474 : BasePool := (.node gPool5p111_pool111Part0466
    gPool5p111_pool111Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0475 : BasePool := (.node gPool5p111_pool111Part0459
    gPool5p111_pool111Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0476 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0477 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370,
    -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0478 : BasePool := (.node gPool5p111_pool111Part0476
    gPool5p111_pool111Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0479 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0480 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370,
    4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0481 : BasePool := (.node gPool5p111_pool111Part0479
    gPool5p111_pool111Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0482 : BasePool := (.node gPool5p111_pool111Part0478
    gPool5p111_pool111Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0483 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0484 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185,
    4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0485 : BasePool := (.node gPool5p111_pool111Part0483
    gPool5p111_pool111Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0486 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0487 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0488 : BasePool := (.node gPool5p111_pool111Part0486
    gPool5p111_pool111Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0489 : BasePool := (.node gPool5p111_pool111Part0485
    gPool5p111_pool111Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0490 : BasePool := (.node gPool5p111_pool111Part0482
    gPool5p111_pool111Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0491 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0492 : BasePool := (.leaf ⟨((-2185,
    -4370, -4370), (-4370, -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0493 : BasePool := (.node gPool5p111_pool111Part0491
    gPool5p111_pool111Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0494 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0495 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0496 : BasePool := (.node gPool5p111_pool111Part0494
    gPool5p111_pool111Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0497 : BasePool := (.node gPool5p111_pool111Part0493
    gPool5p111_pool111Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0498 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0499 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0500 : BasePool := (.node gPool5p111_pool111Part0498
    gPool5p111_pool111Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0501 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0502 : BasePool := (.leaf ⟨((-2185, -4370, -4370),
    (-4370,
    -2185, 4370), (-4370, 4370, -2185)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0503 : BasePool := (.node gPool5p111_pool111Part0501
    gPool5p111_pool111Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0504 : BasePool := (.node gPool5p111_pool111Part0500
    gPool5p111_pool111Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0505 : BasePool := (.node gPool5p111_pool111Part0497
    gPool5p111_pool111Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0506 : BasePool := (.node gPool5p111_pool111Part0490
    gPool5p111_pool111Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0507 : BasePool := (.node gPool5p111_pool111Part0475
    gPool5p111_pool111Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0508 : BasePool := (.node gPool5p111_pool111Part0444
    gPool5p111_pool111Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0509 : BasePool := (.node gPool5p111_pool111Part0381
    gPool5p111_pool111Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p111_pool111Part0510 : BasePool := (.node gPool5p111_pool111Part0254
    gPool5p111_pool111Part0509)

/-- Generated certificate root. -/
noncomputable def pool111 : BasePool := gPool5p111_pool111Part0510

theorem pool111_ok : poolValid 19 23 dirs19 dirs23 pool111 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
