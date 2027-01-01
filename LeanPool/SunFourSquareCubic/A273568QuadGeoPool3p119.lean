/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p119 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool119` for the quad geo pool3p119 case. -/
noncomputable abbrev gPool3p119_pool119_part_0000 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0001 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0002 : BasePool := (.node gPool3p119_pool119_part_0000
    gPool3p119_pool119_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0003 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0004 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0005 : BasePool := (.node gPool3p119_pool119_part_0003
    gPool3p119_pool119_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0006 : BasePool := (.node gPool3p119_pool119_part_0002
    gPool3p119_pool119_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0007 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0008 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0009 : BasePool := (.node gPool3p119_pool119_part_0007
    gPool3p119_pool119_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0010 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0011 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0012 : BasePool := (.node gPool3p119_pool119_part_0010
    gPool3p119_pool119_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0013 : BasePool := (.node gPool3p119_pool119_part_0009
    gPool3p119_pool119_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0014 : BasePool := (.node gPool3p119_pool119_part_0006
    gPool3p119_pool119_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0015 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0016 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0017 : BasePool := (.node gPool3p119_pool119_part_0015
    gPool3p119_pool119_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0018 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0019 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0020 : BasePool := (.node gPool3p119_pool119_part_0018
    gPool3p119_pool119_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0021 : BasePool := (.node gPool3p119_pool119_part_0017
    gPool3p119_pool119_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0022 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0023 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0024 : BasePool := (.node gPool3p119_pool119_part_0022
    gPool3p119_pool119_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0025 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0026 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0027 : BasePool := (.node gPool3p119_pool119_part_0025
    gPool3p119_pool119_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0028 : BasePool := (.node gPool3p119_pool119_part_0024
    gPool3p119_pool119_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0029 : BasePool := (.node gPool3p119_pool119_part_0021
    gPool3p119_pool119_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0030 : BasePool := (.node gPool3p119_pool119_part_0014
    gPool3p119_pool119_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0031 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0032 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0033 : BasePool := (.node gPool3p119_pool119_part_0031
    gPool3p119_pool119_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0034 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0035 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0036 : BasePool := (.node gPool3p119_pool119_part_0034
    gPool3p119_pool119_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0037 : BasePool := (.node gPool3p119_pool119_part_0033
    gPool3p119_pool119_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0038 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0039 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0040 : BasePool := (.node gPool3p119_pool119_part_0038
    gPool3p119_pool119_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0041 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0042 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0043 : BasePool := (.node gPool3p119_pool119_part_0041
    gPool3p119_pool119_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0044 : BasePool := (.node gPool3p119_pool119_part_0040
    gPool3p119_pool119_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0045 : BasePool := (.node gPool3p119_pool119_part_0037
    gPool3p119_pool119_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0046 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0047 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0048 : BasePool := (.node gPool3p119_pool119_part_0046
    gPool3p119_pool119_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0049 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0050 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0051 : BasePool := (.node gPool3p119_pool119_part_0049
    gPool3p119_pool119_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0052 : BasePool := (.node gPool3p119_pool119_part_0048
    gPool3p119_pool119_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0053 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0054 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0055 : BasePool := (.node gPool3p119_pool119_part_0053
    gPool3p119_pool119_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0056 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0057 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0058 : BasePool := (.node gPool3p119_pool119_part_0056
    gPool3p119_pool119_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0059 : BasePool := (.node gPool3p119_pool119_part_0055
    gPool3p119_pool119_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0060 : BasePool := (.node gPool3p119_pool119_part_0052
    gPool3p119_pool119_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0061 : BasePool := (.node gPool3p119_pool119_part_0045
    gPool3p119_pool119_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0062 : BasePool := (.node gPool3p119_pool119_part_0030
    gPool3p119_pool119_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0063 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0064 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0065 : BasePool := (.node gPool3p119_pool119_part_0063
    gPool3p119_pool119_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0066 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0067 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0068 : BasePool := (.node gPool3p119_pool119_part_0066
    gPool3p119_pool119_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0069 : BasePool := (.node gPool3p119_pool119_part_0065
    gPool3p119_pool119_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0070 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0071 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0072 : BasePool := (.node gPool3p119_pool119_part_0070
    gPool3p119_pool119_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0073 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0074 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0075 : BasePool := (.node gPool3p119_pool119_part_0073
    gPool3p119_pool119_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0076 : BasePool := (.node gPool3p119_pool119_part_0072
    gPool3p119_pool119_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0077 : BasePool := (.node gPool3p119_pool119_part_0069
    gPool3p119_pool119_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0078 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0079 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0080 : BasePool := (.node gPool3p119_pool119_part_0078
    gPool3p119_pool119_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0081 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0082 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0083 : BasePool := (.node gPool3p119_pool119_part_0081
    gPool3p119_pool119_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0084 : BasePool := (.node gPool3p119_pool119_part_0080
    gPool3p119_pool119_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0085 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0086 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0087 : BasePool := (.node gPool3p119_pool119_part_0085
    gPool3p119_pool119_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0088 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0089 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0090 : BasePool := (.node gPool3p119_pool119_part_0088
    gPool3p119_pool119_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0091 : BasePool := (.node gPool3p119_pool119_part_0087
    gPool3p119_pool119_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0092 : BasePool := (.node gPool3p119_pool119_part_0084
    gPool3p119_pool119_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0093 : BasePool := (.node gPool3p119_pool119_part_0077
    gPool3p119_pool119_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0094 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0095 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0096 : BasePool := (.node gPool3p119_pool119_part_0094
    gPool3p119_pool119_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0097 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0098 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0099 : BasePool := (.node gPool3p119_pool119_part_0097
    gPool3p119_pool119_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0100 : BasePool := (.node gPool3p119_pool119_part_0096
    gPool3p119_pool119_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0101 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0102 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0103 : BasePool := (.node gPool3p119_pool119_part_0101
    gPool3p119_pool119_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0104 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0105 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0106 : BasePool := (.node gPool3p119_pool119_part_0104
    gPool3p119_pool119_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0107 : BasePool := (.node gPool3p119_pool119_part_0103
    gPool3p119_pool119_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0108 : BasePool := (.node gPool3p119_pool119_part_0100
    gPool3p119_pool119_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0109 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0110 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0111 : BasePool := (.node gPool3p119_pool119_part_0109
    gPool3p119_pool119_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0112 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0113 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0114 : BasePool := (.node gPool3p119_pool119_part_0112
    gPool3p119_pool119_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0115 : BasePool := (.node gPool3p119_pool119_part_0111
    gPool3p119_pool119_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0116 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0117 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0118 : BasePool := (.node gPool3p119_pool119_part_0116
    gPool3p119_pool119_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0119 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0120 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0121 : BasePool := (.node gPool3p119_pool119_part_0119
    gPool3p119_pool119_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0122 : BasePool := (.node gPool3p119_pool119_part_0118
    gPool3p119_pool119_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0123 : BasePool := (.node gPool3p119_pool119_part_0115
    gPool3p119_pool119_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0124 : BasePool := (.node gPool3p119_pool119_part_0108
    gPool3p119_pool119_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0125 : BasePool := (.node gPool3p119_pool119_part_0093
    gPool3p119_pool119_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0126 : BasePool := (.node gPool3p119_pool119_part_0062
    gPool3p119_pool119_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0127 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0128 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0129 : BasePool := (.node gPool3p119_pool119_part_0127
    gPool3p119_pool119_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0130 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0131 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0132 : BasePool := (.node gPool3p119_pool119_part_0130
    gPool3p119_pool119_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0133 : BasePool := (.node gPool3p119_pool119_part_0129
    gPool3p119_pool119_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0134 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0135 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0136 : BasePool := (.node gPool3p119_pool119_part_0134
    gPool3p119_pool119_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0137 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0138 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0139 : BasePool := (.node gPool3p119_pool119_part_0137
    gPool3p119_pool119_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0140 : BasePool := (.node gPool3p119_pool119_part_0136
    gPool3p119_pool119_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0141 : BasePool := (.node gPool3p119_pool119_part_0133
    gPool3p119_pool119_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0142 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0143 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0144 : BasePool := (.node gPool3p119_pool119_part_0142
    gPool3p119_pool119_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0145 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0146 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0147 : BasePool := (.node gPool3p119_pool119_part_0145
    gPool3p119_pool119_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0148 : BasePool := (.node gPool3p119_pool119_part_0144
    gPool3p119_pool119_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0149 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0150 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0151 : BasePool := (.node gPool3p119_pool119_part_0149
    gPool3p119_pool119_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0152 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0153 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0154 : BasePool := (.node gPool3p119_pool119_part_0152
    gPool3p119_pool119_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0155 : BasePool := (.node gPool3p119_pool119_part_0151
    gPool3p119_pool119_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0156 : BasePool := (.node gPool3p119_pool119_part_0148
    gPool3p119_pool119_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0157 : BasePool := (.node gPool3p119_pool119_part_0141
    gPool3p119_pool119_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0158 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0159 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0160 : BasePool := (.node gPool3p119_pool119_part_0158
    gPool3p119_pool119_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0161 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0162 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0163 : BasePool := (.node gPool3p119_pool119_part_0161
    gPool3p119_pool119_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0164 : BasePool := (.node gPool3p119_pool119_part_0160
    gPool3p119_pool119_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0165 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0166 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0167 : BasePool := (.node gPool3p119_pool119_part_0165
    gPool3p119_pool119_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0168 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0169 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0170 : BasePool := (.node gPool3p119_pool119_part_0168
    gPool3p119_pool119_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0171 : BasePool := (.node gPool3p119_pool119_part_0167
    gPool3p119_pool119_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0172 : BasePool := (.node gPool3p119_pool119_part_0164
    gPool3p119_pool119_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0173 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0174 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0175 : BasePool := (.node gPool3p119_pool119_part_0173
    gPool3p119_pool119_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0176 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0177 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0178 : BasePool := (.node gPool3p119_pool119_part_0176
    gPool3p119_pool119_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0179 : BasePool := (.node gPool3p119_pool119_part_0175
    gPool3p119_pool119_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0180 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0181 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0182 : BasePool := (.node gPool3p119_pool119_part_0180
    gPool3p119_pool119_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0183 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0184 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0185 : BasePool := (.node gPool3p119_pool119_part_0183
    gPool3p119_pool119_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0186 : BasePool := (.node gPool3p119_pool119_part_0182
    gPool3p119_pool119_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0187 : BasePool := (.node gPool3p119_pool119_part_0179
    gPool3p119_pool119_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0188 : BasePool := (.node gPool3p119_pool119_part_0172
    gPool3p119_pool119_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0189 : BasePool := (.node gPool3p119_pool119_part_0157
    gPool3p119_pool119_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0190 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0191 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0192 : BasePool := (.node gPool3p119_pool119_part_0190
    gPool3p119_pool119_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0193 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0194 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0195 : BasePool := (.node gPool3p119_pool119_part_0193
    gPool3p119_pool119_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0196 : BasePool := (.node gPool3p119_pool119_part_0192
    gPool3p119_pool119_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0197 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0198 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0199 : BasePool := (.node gPool3p119_pool119_part_0197
    gPool3p119_pool119_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0200 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0201 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0202 : BasePool := (.node gPool3p119_pool119_part_0200
    gPool3p119_pool119_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0203 : BasePool := (.node gPool3p119_pool119_part_0199
    gPool3p119_pool119_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0204 : BasePool := (.node gPool3p119_pool119_part_0196
    gPool3p119_pool119_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0205 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0206 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0207 : BasePool := (.node gPool3p119_pool119_part_0205
    gPool3p119_pool119_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0208 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0209 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0210 : BasePool := (.node gPool3p119_pool119_part_0208
    gPool3p119_pool119_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0211 : BasePool := (.node gPool3p119_pool119_part_0207
    gPool3p119_pool119_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0212 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0213 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0214 : BasePool := (.node gPool3p119_pool119_part_0212
    gPool3p119_pool119_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0215 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0216 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0217 : BasePool := (.node gPool3p119_pool119_part_0215
    gPool3p119_pool119_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0218 : BasePool := (.node gPool3p119_pool119_part_0214
    gPool3p119_pool119_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0219 : BasePool := (.node gPool3p119_pool119_part_0211
    gPool3p119_pool119_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0220 : BasePool := (.node gPool3p119_pool119_part_0204
    gPool3p119_pool119_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0221 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0222 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0223 : BasePool := (.node gPool3p119_pool119_part_0221
    gPool3p119_pool119_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0224 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0225 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0226 : BasePool := (.node gPool3p119_pool119_part_0224
    gPool3p119_pool119_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0227 : BasePool := (.node gPool3p119_pool119_part_0223
    gPool3p119_pool119_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0228 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0229 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0230 : BasePool := (.node gPool3p119_pool119_part_0228
    gPool3p119_pool119_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0231 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0232 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0233 : BasePool := (.node gPool3p119_pool119_part_0231
    gPool3p119_pool119_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0234 : BasePool := (.node gPool3p119_pool119_part_0230
    gPool3p119_pool119_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0235 : BasePool := (.node gPool3p119_pool119_part_0227
    gPool3p119_pool119_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0236 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0237 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0238 : BasePool := (.node gPool3p119_pool119_part_0236
    gPool3p119_pool119_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0239 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0240 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0241 : BasePool := (.node gPool3p119_pool119_part_0239
    gPool3p119_pool119_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0242 : BasePool := (.node gPool3p119_pool119_part_0238
    gPool3p119_pool119_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0243 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0244 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0245 : BasePool := (.node gPool3p119_pool119_part_0243
    gPool3p119_pool119_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0246 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0247 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0248 : BasePool := (.node gPool3p119_pool119_part_0246
    gPool3p119_pool119_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0249 : BasePool := (.node gPool3p119_pool119_part_0245
    gPool3p119_pool119_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0250 : BasePool := (.node gPool3p119_pool119_part_0242
    gPool3p119_pool119_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0251 : BasePool := (.node gPool3p119_pool119_part_0235
    gPool3p119_pool119_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0252 : BasePool := (.node gPool3p119_pool119_part_0220
    gPool3p119_pool119_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0253 : BasePool := (.node gPool3p119_pool119_part_0189
    gPool3p119_pool119_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0254 : BasePool := (.node gPool3p119_pool119_part_0126
    gPool3p119_pool119_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0255 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0256 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0257 : BasePool := (.node gPool3p119_pool119_part_0255
    gPool3p119_pool119_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0258 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0259 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0260 : BasePool := (.node gPool3p119_pool119_part_0258
    gPool3p119_pool119_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0261 : BasePool := (.node gPool3p119_pool119_part_0257
    gPool3p119_pool119_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0262 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0263 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0264 : BasePool := (.node gPool3p119_pool119_part_0262
    gPool3p119_pool119_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0265 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0266 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0267 : BasePool := (.node gPool3p119_pool119_part_0265
    gPool3p119_pool119_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0268 : BasePool := (.node gPool3p119_pool119_part_0264
    gPool3p119_pool119_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0269 : BasePool := (.node gPool3p119_pool119_part_0261
    gPool3p119_pool119_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0270 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0271 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0272 : BasePool := (.node gPool3p119_pool119_part_0270
    gPool3p119_pool119_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0273 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0274 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0275 : BasePool := (.node gPool3p119_pool119_part_0273
    gPool3p119_pool119_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0276 : BasePool := (.node gPool3p119_pool119_part_0272
    gPool3p119_pool119_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0277 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0278 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0279 : BasePool := (.node gPool3p119_pool119_part_0277
    gPool3p119_pool119_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0280 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0281 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0282 : BasePool := (.node gPool3p119_pool119_part_0280
    gPool3p119_pool119_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0283 : BasePool := (.node gPool3p119_pool119_part_0279
    gPool3p119_pool119_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0284 : BasePool := (.node gPool3p119_pool119_part_0276
    gPool3p119_pool119_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0285 : BasePool := (.node gPool3p119_pool119_part_0269
    gPool3p119_pool119_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0286 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0287 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0288 : BasePool := (.node gPool3p119_pool119_part_0286
    gPool3p119_pool119_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0289 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0290 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0291 : BasePool := (.node gPool3p119_pool119_part_0289
    gPool3p119_pool119_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0292 : BasePool := (.node gPool3p119_pool119_part_0288
    gPool3p119_pool119_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0293 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0294 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0295 : BasePool := (.node gPool3p119_pool119_part_0293
    gPool3p119_pool119_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0296 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0297 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0298 : BasePool := (.node gPool3p119_pool119_part_0296
    gPool3p119_pool119_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0299 : BasePool := (.node gPool3p119_pool119_part_0295
    gPool3p119_pool119_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0300 : BasePool := (.node gPool3p119_pool119_part_0292
    gPool3p119_pool119_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0301 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0302 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0303 : BasePool := (.node gPool3p119_pool119_part_0301
    gPool3p119_pool119_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0304 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0305 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0306 : BasePool := (.node gPool3p119_pool119_part_0304
    gPool3p119_pool119_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0307 : BasePool := (.node gPool3p119_pool119_part_0303
    gPool3p119_pool119_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0308 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0309 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0310 : BasePool := (.node gPool3p119_pool119_part_0308
    gPool3p119_pool119_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0311 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0312 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0313 : BasePool := (.node gPool3p119_pool119_part_0311
    gPool3p119_pool119_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0314 : BasePool := (.node gPool3p119_pool119_part_0310
    gPool3p119_pool119_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0315 : BasePool := (.node gPool3p119_pool119_part_0307
    gPool3p119_pool119_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0316 : BasePool := (.node gPool3p119_pool119_part_0300
    gPool3p119_pool119_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0317 : BasePool := (.node gPool3p119_pool119_part_0285
    gPool3p119_pool119_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0318 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0319 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0320 : BasePool := (.node gPool3p119_pool119_part_0318
    gPool3p119_pool119_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0321 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0322 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0323 : BasePool := (.node gPool3p119_pool119_part_0321
    gPool3p119_pool119_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0324 : BasePool := (.node gPool3p119_pool119_part_0320
    gPool3p119_pool119_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0325 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0326 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0327 : BasePool := (.node gPool3p119_pool119_part_0325
    gPool3p119_pool119_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0328 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0329 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0330 : BasePool := (.node gPool3p119_pool119_part_0328
    gPool3p119_pool119_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0331 : BasePool := (.node gPool3p119_pool119_part_0327
    gPool3p119_pool119_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0332 : BasePool := (.node gPool3p119_pool119_part_0324
    gPool3p119_pool119_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0333 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0334 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0335 : BasePool := (.node gPool3p119_pool119_part_0333
    gPool3p119_pool119_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0336 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0337 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0338 : BasePool := (.node gPool3p119_pool119_part_0336
    gPool3p119_pool119_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0339 : BasePool := (.node gPool3p119_pool119_part_0335
    gPool3p119_pool119_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0340 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0341 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0342 : BasePool := (.node gPool3p119_pool119_part_0340
    gPool3p119_pool119_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0343 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0344 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0345 : BasePool := (.node gPool3p119_pool119_part_0343
    gPool3p119_pool119_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0346 : BasePool := (.node gPool3p119_pool119_part_0342
    gPool3p119_pool119_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0347 : BasePool := (.node gPool3p119_pool119_part_0339
    gPool3p119_pool119_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0348 : BasePool := (.node gPool3p119_pool119_part_0332
    gPool3p119_pool119_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0349 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0350 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0351 : BasePool := (.node gPool3p119_pool119_part_0349
    gPool3p119_pool119_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0352 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0353 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0354 : BasePool := (.node gPool3p119_pool119_part_0352
    gPool3p119_pool119_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0355 : BasePool := (.node gPool3p119_pool119_part_0351
    gPool3p119_pool119_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0356 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0357 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0358 : BasePool := (.node gPool3p119_pool119_part_0356
    gPool3p119_pool119_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0359 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0360 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0361 : BasePool := (.node gPool3p119_pool119_part_0359
    gPool3p119_pool119_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0362 : BasePool := (.node gPool3p119_pool119_part_0358
    gPool3p119_pool119_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0363 : BasePool := (.node gPool3p119_pool119_part_0355
    gPool3p119_pool119_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0364 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0365 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0366 : BasePool := (.node gPool3p119_pool119_part_0364
    gPool3p119_pool119_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0367 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0368 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0369 : BasePool := (.node gPool3p119_pool119_part_0367
    gPool3p119_pool119_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0370 : BasePool := (.node gPool3p119_pool119_part_0366
    gPool3p119_pool119_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0371 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0372 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0373 : BasePool := (.node gPool3p119_pool119_part_0371
    gPool3p119_pool119_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0374 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0375 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0376 : BasePool := (.node gPool3p119_pool119_part_0374
    gPool3p119_pool119_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0377 : BasePool := (.node gPool3p119_pool119_part_0373
    gPool3p119_pool119_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0378 : BasePool := (.node gPool3p119_pool119_part_0370
    gPool3p119_pool119_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0379 : BasePool := (.node gPool3p119_pool119_part_0363
    gPool3p119_pool119_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0380 : BasePool := (.node gPool3p119_pool119_part_0348
    gPool3p119_pool119_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0381 : BasePool := (.node gPool3p119_pool119_part_0317
    gPool3p119_pool119_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0382 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0383 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0384 : BasePool := (.node gPool3p119_pool119_part_0382
    gPool3p119_pool119_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0385 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0386 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0387 : BasePool := (.node gPool3p119_pool119_part_0385
    gPool3p119_pool119_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0388 : BasePool := (.node gPool3p119_pool119_part_0384
    gPool3p119_pool119_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0389 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0390 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0391 : BasePool := (.node gPool3p119_pool119_part_0389
    gPool3p119_pool119_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0392 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0393 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0394 : BasePool := (.node gPool3p119_pool119_part_0392
    gPool3p119_pool119_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0395 : BasePool := (.node gPool3p119_pool119_part_0391
    gPool3p119_pool119_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0396 : BasePool := (.node gPool3p119_pool119_part_0388
    gPool3p119_pool119_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0397 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0398 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0399 : BasePool := (.node gPool3p119_pool119_part_0397
    gPool3p119_pool119_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0400 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0401 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0402 : BasePool := (.node gPool3p119_pool119_part_0400
    gPool3p119_pool119_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0403 : BasePool := (.node gPool3p119_pool119_part_0399
    gPool3p119_pool119_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0404 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0405 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0406 : BasePool := (.node gPool3p119_pool119_part_0404
    gPool3p119_pool119_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0407 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0408 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0409 : BasePool := (.node gPool3p119_pool119_part_0407
    gPool3p119_pool119_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0410 : BasePool := (.node gPool3p119_pool119_part_0406
    gPool3p119_pool119_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0411 : BasePool := (.node gPool3p119_pool119_part_0403
    gPool3p119_pool119_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0412 : BasePool := (.node gPool3p119_pool119_part_0396
    gPool3p119_pool119_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0413 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0414 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0415 : BasePool := (.node gPool3p119_pool119_part_0413
    gPool3p119_pool119_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0416 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0417 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0418 : BasePool := (.node gPool3p119_pool119_part_0416
    gPool3p119_pool119_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0419 : BasePool := (.node gPool3p119_pool119_part_0415
    gPool3p119_pool119_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0420 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0421 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0422 : BasePool := (.node gPool3p119_pool119_part_0420
    gPool3p119_pool119_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0423 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0424 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0425 : BasePool := (.node gPool3p119_pool119_part_0423
    gPool3p119_pool119_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0426 : BasePool := (.node gPool3p119_pool119_part_0422
    gPool3p119_pool119_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0427 : BasePool := (.node gPool3p119_pool119_part_0419
    gPool3p119_pool119_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0428 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0429 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0430 : BasePool := (.node gPool3p119_pool119_part_0428
    gPool3p119_pool119_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0431 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0432 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0433 : BasePool := (.node gPool3p119_pool119_part_0431
    gPool3p119_pool119_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0434 : BasePool := (.node gPool3p119_pool119_part_0430
    gPool3p119_pool119_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0435 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0436 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0437 : BasePool := (.node gPool3p119_pool119_part_0435
    gPool3p119_pool119_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0438 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0439 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0440 : BasePool := (.node gPool3p119_pool119_part_0438
    gPool3p119_pool119_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0441 : BasePool := (.node gPool3p119_pool119_part_0437
    gPool3p119_pool119_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0442 : BasePool := (.node gPool3p119_pool119_part_0434
    gPool3p119_pool119_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0443 : BasePool := (.node gPool3p119_pool119_part_0427
    gPool3p119_pool119_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0444 : BasePool := (.node gPool3p119_pool119_part_0412
    gPool3p119_pool119_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0445 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0446 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0447 : BasePool := (.node gPool3p119_pool119_part_0445
    gPool3p119_pool119_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0448 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0449 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0450 : BasePool := (.node gPool3p119_pool119_part_0448
    gPool3p119_pool119_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0451 : BasePool := (.node gPool3p119_pool119_part_0447
    gPool3p119_pool119_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0452 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0453 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0454 : BasePool := (.node gPool3p119_pool119_part_0452
    gPool3p119_pool119_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0455 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0456 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0457 : BasePool := (.node gPool3p119_pool119_part_0455
    gPool3p119_pool119_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0458 : BasePool := (.node gPool3p119_pool119_part_0454
    gPool3p119_pool119_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0459 : BasePool := (.node gPool3p119_pool119_part_0451
    gPool3p119_pool119_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0460 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0461 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0462 : BasePool := (.node gPool3p119_pool119_part_0460
    gPool3p119_pool119_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0463 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0464 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0465 : BasePool := (.node gPool3p119_pool119_part_0463
    gPool3p119_pool119_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0466 : BasePool := (.node gPool3p119_pool119_part_0462
    gPool3p119_pool119_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0467 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0468 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0469 : BasePool := (.node gPool3p119_pool119_part_0467
    gPool3p119_pool119_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0470 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0471 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0472 : BasePool := (.node gPool3p119_pool119_part_0470
    gPool3p119_pool119_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0473 : BasePool := (.node gPool3p119_pool119_part_0469
    gPool3p119_pool119_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0474 : BasePool := (.node gPool3p119_pool119_part_0466
    gPool3p119_pool119_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0475 : BasePool := (.node gPool3p119_pool119_part_0459
    gPool3p119_pool119_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0476 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0477 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0478 : BasePool := (.node gPool3p119_pool119_part_0476
    gPool3p119_pool119_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0479 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0480 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0481 : BasePool := (.node gPool3p119_pool119_part_0479
    gPool3p119_pool119_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0482 : BasePool := (.node gPool3p119_pool119_part_0478
    gPool3p119_pool119_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0483 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0484 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0485 : BasePool := (.node gPool3p119_pool119_part_0483
    gPool3p119_pool119_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0486 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0487 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0488 : BasePool := (.node gPool3p119_pool119_part_0486
    gPool3p119_pool119_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0489 : BasePool := (.node gPool3p119_pool119_part_0485
    gPool3p119_pool119_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0490 : BasePool := (.node gPool3p119_pool119_part_0482
    gPool3p119_pool119_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0491 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0492 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0493 : BasePool := (.node gPool3p119_pool119_part_0491
    gPool3p119_pool119_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0494 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0495 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0496 : BasePool := (.node gPool3p119_pool119_part_0494
    gPool3p119_pool119_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0497 : BasePool := (.node gPool3p119_pool119_part_0493
    gPool3p119_pool119_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0498 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0499 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0500 : BasePool := (.node gPool3p119_pool119_part_0498
    gPool3p119_pool119_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0501 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0502 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0503 : BasePool := (.node gPool3p119_pool119_part_0501
    gPool3p119_pool119_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0504 : BasePool := (.node gPool3p119_pool119_part_0500
    gPool3p119_pool119_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0505 : BasePool := (.node gPool3p119_pool119_part_0497
    gPool3p119_pool119_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0506 : BasePool := (.node gPool3p119_pool119_part_0490
    gPool3p119_pool119_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0507 : BasePool := (.node gPool3p119_pool119_part_0475
    gPool3p119_pool119_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0508 : BasePool := (.node gPool3p119_pool119_part_0444
    gPool3p119_pool119_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0509 : BasePool := (.node gPool3p119_pool119_part_0381
    gPool3p119_pool119_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p119_pool119_part_0510 : BasePool := (.node gPool3p119_pool119_part_0254
    gPool3p119_pool119_part_0509)

/-- Generated certificate root. -/
noncomputable def pool119 : BasePool := gPool3p119_pool119_part_0510

theorem pool119_ok : poolValid 17 29 dirs17 dirs29 pool119 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
