/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p124 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool124` for the quad geo pool3p124 case. -/
noncomputable abbrev gPool3p124_pool124Part0000 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0001 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0002 : BasePool := (.node gPool3p124_pool124Part0000
    gPool3p124_pool124Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0003 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0004 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0005 : BasePool := (.node gPool3p124_pool124Part0003
    gPool3p124_pool124Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0006 : BasePool := (.node gPool3p124_pool124Part0002
    gPool3p124_pool124Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0007 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0008 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0009 : BasePool := (.node gPool3p124_pool124Part0007
    gPool3p124_pool124Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0010 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0011 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0012 : BasePool := (.node gPool3p124_pool124Part0010
    gPool3p124_pool124Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0013 : BasePool := (.node gPool3p124_pool124Part0009
    gPool3p124_pool124Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0014 : BasePool := (.node gPool3p124_pool124Part0006
    gPool3p124_pool124Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0015 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0016 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0017 : BasePool := (.node gPool3p124_pool124Part0015
    gPool3p124_pool124Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0018 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0019 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0020 : BasePool := (.node gPool3p124_pool124Part0018
    gPool3p124_pool124Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0021 : BasePool := (.node gPool3p124_pool124Part0017
    gPool3p124_pool124Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0022 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0023 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0024 : BasePool := (.node gPool3p124_pool124Part0022
    gPool3p124_pool124Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0025 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0026 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0027 : BasePool := (.node gPool3p124_pool124Part0025
    gPool3p124_pool124Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0028 : BasePool := (.node gPool3p124_pool124Part0024
    gPool3p124_pool124Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0029 : BasePool := (.node gPool3p124_pool124Part0021
    gPool3p124_pool124Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0030 : BasePool := (.node gPool3p124_pool124Part0014
    gPool3p124_pool124Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0031 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0032 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0033 : BasePool := (.node gPool3p124_pool124Part0031
    gPool3p124_pool124Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0034 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0035 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0036 : BasePool := (.node gPool3p124_pool124Part0034
    gPool3p124_pool124Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0037 : BasePool := (.node gPool3p124_pool124Part0033
    gPool3p124_pool124Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0038 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0039 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0040 : BasePool := (.node gPool3p124_pool124Part0038
    gPool3p124_pool124Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0041 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0042 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0043 : BasePool := (.node gPool3p124_pool124Part0041
    gPool3p124_pool124Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0044 : BasePool := (.node gPool3p124_pool124Part0040
    gPool3p124_pool124Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0045 : BasePool := (.node gPool3p124_pool124Part0037
    gPool3p124_pool124Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0046 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0047 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0048 : BasePool := (.node gPool3p124_pool124Part0046
    gPool3p124_pool124Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0049 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0050 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0051 : BasePool := (.node gPool3p124_pool124Part0049
    gPool3p124_pool124Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0052 : BasePool := (.node gPool3p124_pool124Part0048
    gPool3p124_pool124Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0053 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0054 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0055 : BasePool := (.node gPool3p124_pool124Part0053
    gPool3p124_pool124Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0056 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0057 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0058 : BasePool := (.node gPool3p124_pool124Part0056
    gPool3p124_pool124Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0059 : BasePool := (.node gPool3p124_pool124Part0055
    gPool3p124_pool124Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0060 : BasePool := (.node gPool3p124_pool124Part0052
    gPool3p124_pool124Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0061 : BasePool := (.node gPool3p124_pool124Part0045
    gPool3p124_pool124Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0062 : BasePool := (.node gPool3p124_pool124Part0030
    gPool3p124_pool124Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0063 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0064 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0065 : BasePool := (.node gPool3p124_pool124Part0063
    gPool3p124_pool124Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0066 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0067 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0068 : BasePool := (.node gPool3p124_pool124Part0066
    gPool3p124_pool124Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0069 : BasePool := (.node gPool3p124_pool124Part0065
    gPool3p124_pool124Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0070 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0071 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0072 : BasePool := (.node gPool3p124_pool124Part0070
    gPool3p124_pool124Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0073 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0074 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0075 : BasePool := (.node gPool3p124_pool124Part0073
    gPool3p124_pool124Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0076 : BasePool := (.node gPool3p124_pool124Part0072
    gPool3p124_pool124Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0077 : BasePool := (.node gPool3p124_pool124Part0069
    gPool3p124_pool124Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0078 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0079 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0080 : BasePool := (.node gPool3p124_pool124Part0078
    gPool3p124_pool124Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0081 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0082 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0083 : BasePool := (.node gPool3p124_pool124Part0081
    gPool3p124_pool124Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0084 : BasePool := (.node gPool3p124_pool124Part0080
    gPool3p124_pool124Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0085 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0086 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0087 : BasePool := (.node gPool3p124_pool124Part0085
    gPool3p124_pool124Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0088 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0089 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0090 : BasePool := (.node gPool3p124_pool124Part0088
    gPool3p124_pool124Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0091 : BasePool := (.node gPool3p124_pool124Part0087
    gPool3p124_pool124Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0092 : BasePool := (.node gPool3p124_pool124Part0084
    gPool3p124_pool124Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0093 : BasePool := (.node gPool3p124_pool124Part0077
    gPool3p124_pool124Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0094 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0095 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0096 : BasePool := (.node gPool3p124_pool124Part0094
    gPool3p124_pool124Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0097 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0098 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0099 : BasePool := (.node gPool3p124_pool124Part0097
    gPool3p124_pool124Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0100 : BasePool := (.node gPool3p124_pool124Part0096
    gPool3p124_pool124Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0101 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0102 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0103 : BasePool := (.node gPool3p124_pool124Part0101
    gPool3p124_pool124Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0104 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0105 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0106 : BasePool := (.node gPool3p124_pool124Part0104
    gPool3p124_pool124Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0107 : BasePool := (.node gPool3p124_pool124Part0103
    gPool3p124_pool124Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0108 : BasePool := (.node gPool3p124_pool124Part0100
    gPool3p124_pool124Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0109 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0110 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0111 : BasePool := (.node gPool3p124_pool124Part0109
    gPool3p124_pool124Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0112 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0113 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0114 : BasePool := (.node gPool3p124_pool124Part0112
    gPool3p124_pool124Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0115 : BasePool := (.node gPool3p124_pool124Part0111
    gPool3p124_pool124Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0116 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0117 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0118 : BasePool := (.node gPool3p124_pool124Part0116
    gPool3p124_pool124Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0119 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0120 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0121 : BasePool := (.node gPool3p124_pool124Part0119
    gPool3p124_pool124Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0122 : BasePool := (.node gPool3p124_pool124Part0118
    gPool3p124_pool124Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0123 : BasePool := (.node gPool3p124_pool124Part0115
    gPool3p124_pool124Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0124 : BasePool := (.node gPool3p124_pool124Part0108
    gPool3p124_pool124Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0125 : BasePool := (.node gPool3p124_pool124Part0093
    gPool3p124_pool124Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0126 : BasePool := (.node gPool3p124_pool124Part0062
    gPool3p124_pool124Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0127 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0128 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0129 : BasePool := (.node gPool3p124_pool124Part0127
    gPool3p124_pool124Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0130 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0131 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0132 : BasePool := (.node gPool3p124_pool124Part0130
    gPool3p124_pool124Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0133 : BasePool := (.node gPool3p124_pool124Part0129
    gPool3p124_pool124Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0134 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0135 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0136 : BasePool := (.node gPool3p124_pool124Part0134
    gPool3p124_pool124Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0137 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0138 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0139 : BasePool := (.node gPool3p124_pool124Part0137
    gPool3p124_pool124Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0140 : BasePool := (.node gPool3p124_pool124Part0136
    gPool3p124_pool124Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0141 : BasePool := (.node gPool3p124_pool124Part0133
    gPool3p124_pool124Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0142 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0143 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0144 : BasePool := (.node gPool3p124_pool124Part0142
    gPool3p124_pool124Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0145 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0146 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0147 : BasePool := (.node gPool3p124_pool124Part0145
    gPool3p124_pool124Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0148 : BasePool := (.node gPool3p124_pool124Part0144
    gPool3p124_pool124Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0149 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0150 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0151 : BasePool := (.node gPool3p124_pool124Part0149
    gPool3p124_pool124Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0152 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0153 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0154 : BasePool := (.node gPool3p124_pool124Part0152
    gPool3p124_pool124Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0155 : BasePool := (.node gPool3p124_pool124Part0151
    gPool3p124_pool124Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0156 : BasePool := (.node gPool3p124_pool124Part0148
    gPool3p124_pool124Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0157 : BasePool := (.node gPool3p124_pool124Part0141
    gPool3p124_pool124Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0158 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0159 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0160 : BasePool := (.node gPool3p124_pool124Part0158
    gPool3p124_pool124Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0161 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0162 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0163 : BasePool := (.node gPool3p124_pool124Part0161
    gPool3p124_pool124Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0164 : BasePool := (.node gPool3p124_pool124Part0160
    gPool3p124_pool124Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0165 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0166 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0167 : BasePool := (.node gPool3p124_pool124Part0165
    gPool3p124_pool124Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0168 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0169 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0170 : BasePool := (.node gPool3p124_pool124Part0168
    gPool3p124_pool124Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0171 : BasePool := (.node gPool3p124_pool124Part0167
    gPool3p124_pool124Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0172 : BasePool := (.node gPool3p124_pool124Part0164
    gPool3p124_pool124Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0173 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0174 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0175 : BasePool := (.node gPool3p124_pool124Part0173
    gPool3p124_pool124Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0176 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0177 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0178 : BasePool := (.node gPool3p124_pool124Part0176
    gPool3p124_pool124Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0179 : BasePool := (.node gPool3p124_pool124Part0175
    gPool3p124_pool124Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0180 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0181 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0182 : BasePool := (.node gPool3p124_pool124Part0180
    gPool3p124_pool124Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0183 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0184 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0185 : BasePool := (.node gPool3p124_pool124Part0183
    gPool3p124_pool124Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0186 : BasePool := (.node gPool3p124_pool124Part0182
    gPool3p124_pool124Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0187 : BasePool := (.node gPool3p124_pool124Part0179
    gPool3p124_pool124Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0188 : BasePool := (.node gPool3p124_pool124Part0172
    gPool3p124_pool124Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0189 : BasePool := (.node gPool3p124_pool124Part0157
    gPool3p124_pool124Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0190 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0191 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0192 : BasePool := (.node gPool3p124_pool124Part0190
    gPool3p124_pool124Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0193 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0194 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0195 : BasePool := (.node gPool3p124_pool124Part0193
    gPool3p124_pool124Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0196 : BasePool := (.node gPool3p124_pool124Part0192
    gPool3p124_pool124Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0197 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0198 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0199 : BasePool := (.node gPool3p124_pool124Part0197
    gPool3p124_pool124Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0200 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0201 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0202 : BasePool := (.node gPool3p124_pool124Part0200
    gPool3p124_pool124Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0203 : BasePool := (.node gPool3p124_pool124Part0199
    gPool3p124_pool124Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0204 : BasePool := (.node gPool3p124_pool124Part0196
    gPool3p124_pool124Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0205 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0206 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0207 : BasePool := (.node gPool3p124_pool124Part0205
    gPool3p124_pool124Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0208 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0209 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0210 : BasePool := (.node gPool3p124_pool124Part0208
    gPool3p124_pool124Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0211 : BasePool := (.node gPool3p124_pool124Part0207
    gPool3p124_pool124Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0212 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0213 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0214 : BasePool := (.node gPool3p124_pool124Part0212
    gPool3p124_pool124Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0215 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0216 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0217 : BasePool := (.node gPool3p124_pool124Part0215
    gPool3p124_pool124Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0218 : BasePool := (.node gPool3p124_pool124Part0214
    gPool3p124_pool124Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0219 : BasePool := (.node gPool3p124_pool124Part0211
    gPool3p124_pool124Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0220 : BasePool := (.node gPool3p124_pool124Part0204
    gPool3p124_pool124Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0221 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0222 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0223 : BasePool := (.node gPool3p124_pool124Part0221
    gPool3p124_pool124Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0224 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0225 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0226 : BasePool := (.node gPool3p124_pool124Part0224
    gPool3p124_pool124Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0227 : BasePool := (.node gPool3p124_pool124Part0223
    gPool3p124_pool124Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0228 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0229 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0230 : BasePool := (.node gPool3p124_pool124Part0228
    gPool3p124_pool124Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0231 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0232 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0233 : BasePool := (.node gPool3p124_pool124Part0231
    gPool3p124_pool124Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0234 : BasePool := (.node gPool3p124_pool124Part0230
    gPool3p124_pool124Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0235 : BasePool := (.node gPool3p124_pool124Part0227
    gPool3p124_pool124Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0236 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0237 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0238 : BasePool := (.node gPool3p124_pool124Part0236
    gPool3p124_pool124Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0239 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0240 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0241 : BasePool := (.node gPool3p124_pool124Part0239
    gPool3p124_pool124Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0242 : BasePool := (.node gPool3p124_pool124Part0238
    gPool3p124_pool124Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0243 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0244 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0245 : BasePool := (.node gPool3p124_pool124Part0243
    gPool3p124_pool124Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0246 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0247 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0248 : BasePool := (.node gPool3p124_pool124Part0246
    gPool3p124_pool124Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0249 : BasePool := (.node gPool3p124_pool124Part0245
    gPool3p124_pool124Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0250 : BasePool := (.node gPool3p124_pool124Part0242
    gPool3p124_pool124Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0251 : BasePool := (.node gPool3p124_pool124Part0235
    gPool3p124_pool124Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0252 : BasePool := (.node gPool3p124_pool124Part0220
    gPool3p124_pool124Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0253 : BasePool := (.node gPool3p124_pool124Part0189
    gPool3p124_pool124Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0254 : BasePool := (.node gPool3p124_pool124Part0126
    gPool3p124_pool124Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0255 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0256 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0257 : BasePool := (.node gPool3p124_pool124Part0255
    gPool3p124_pool124Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0258 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0259 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0260 : BasePool := (.node gPool3p124_pool124Part0258
    gPool3p124_pool124Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0261 : BasePool := (.node gPool3p124_pool124Part0257
    gPool3p124_pool124Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0262 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0263 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0264 : BasePool := (.node gPool3p124_pool124Part0262
    gPool3p124_pool124Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0265 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0266 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0267 : BasePool := (.node gPool3p124_pool124Part0265
    gPool3p124_pool124Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0268 : BasePool := (.node gPool3p124_pool124Part0264
    gPool3p124_pool124Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0269 : BasePool := (.node gPool3p124_pool124Part0261
    gPool3p124_pool124Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0270 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0271 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0272 : BasePool := (.node gPool3p124_pool124Part0270
    gPool3p124_pool124Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0273 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0274 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0275 : BasePool := (.node gPool3p124_pool124Part0273
    gPool3p124_pool124Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0276 : BasePool := (.node gPool3p124_pool124Part0272
    gPool3p124_pool124Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0277 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0278 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0279 : BasePool := (.node gPool3p124_pool124Part0277
    gPool3p124_pool124Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0280 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0281 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0282 : BasePool := (.node gPool3p124_pool124Part0280
    gPool3p124_pool124Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0283 : BasePool := (.node gPool3p124_pool124Part0279
    gPool3p124_pool124Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0284 : BasePool := (.node gPool3p124_pool124Part0276
    gPool3p124_pool124Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0285 : BasePool := (.node gPool3p124_pool124Part0269
    gPool3p124_pool124Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0286 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0287 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0288 : BasePool := (.node gPool3p124_pool124Part0286
    gPool3p124_pool124Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0289 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0290 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0291 : BasePool := (.node gPool3p124_pool124Part0289
    gPool3p124_pool124Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0292 : BasePool := (.node gPool3p124_pool124Part0288
    gPool3p124_pool124Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0293 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0294 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0295 : BasePool := (.node gPool3p124_pool124Part0293
    gPool3p124_pool124Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0296 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0297 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0298 : BasePool := (.node gPool3p124_pool124Part0296
    gPool3p124_pool124Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0299 : BasePool := (.node gPool3p124_pool124Part0295
    gPool3p124_pool124Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0300 : BasePool := (.node gPool3p124_pool124Part0292
    gPool3p124_pool124Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0301 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0302 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0303 : BasePool := (.node gPool3p124_pool124Part0301
    gPool3p124_pool124Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0304 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0305 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930),
    (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0306 : BasePool := (.node gPool3p124_pool124Part0304
    gPool3p124_pool124Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0307 : BasePool := (.node gPool3p124_pool124Part0303
    gPool3p124_pool124Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0308 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0309 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0310 : BasePool := (.node gPool3p124_pool124Part0308
    gPool3p124_pool124Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0311 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0312 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0313 : BasePool := (.node gPool3p124_pool124Part0311
    gPool3p124_pool124Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0314 : BasePool := (.node gPool3p124_pool124Part0310
    gPool3p124_pool124Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0315 : BasePool := (.node gPool3p124_pool124Part0307
    gPool3p124_pool124Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0316 : BasePool := (.node gPool3p124_pool124Part0300
    gPool3p124_pool124Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0317 : BasePool := (.node gPool3p124_pool124Part0285
    gPool3p124_pool124Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0318 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0319 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0320 : BasePool := (.node gPool3p124_pool124Part0318
    gPool3p124_pool124Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0321 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0322 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0323 : BasePool := (.node gPool3p124_pool124Part0321
    gPool3p124_pool124Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0324 : BasePool := (.node gPool3p124_pool124Part0320
    gPool3p124_pool124Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0325 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0326 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0327 : BasePool := (.node gPool3p124_pool124Part0325
    gPool3p124_pool124Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0328 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0329 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0330 : BasePool := (.node gPool3p124_pool124Part0328
    gPool3p124_pool124Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0331 : BasePool := (.node gPool3p124_pool124Part0327
    gPool3p124_pool124Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0332 : BasePool := (.node gPool3p124_pool124Part0324
    gPool3p124_pool124Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0333 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0334 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0335 : BasePool := (.node gPool3p124_pool124Part0333
    gPool3p124_pool124Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0336 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0337 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0338 : BasePool := (.node gPool3p124_pool124Part0336
    gPool3p124_pool124Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0339 : BasePool := (.node gPool3p124_pool124Part0335
    gPool3p124_pool124Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0340 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0341 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0342 : BasePool := (.node gPool3p124_pool124Part0340
    gPool3p124_pool124Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0343 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0344 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0345 : BasePool := (.node gPool3p124_pool124Part0343
    gPool3p124_pool124Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0346 : BasePool := (.node gPool3p124_pool124Part0342
    gPool3p124_pool124Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0347 : BasePool := (.node gPool3p124_pool124Part0339
    gPool3p124_pool124Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0348 : BasePool := (.node gPool3p124_pool124Part0332
    gPool3p124_pool124Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0349 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0350 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0351 : BasePool := (.node gPool3p124_pool124Part0349
    gPool3p124_pool124Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0352 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0353 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0354 : BasePool := (.node gPool3p124_pool124Part0352
    gPool3p124_pool124Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0355 : BasePool := (.node gPool3p124_pool124Part0351
    gPool3p124_pool124Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0356 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0357 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0358 : BasePool := (.node gPool3p124_pool124Part0356
    gPool3p124_pool124Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0359 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0360 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0361 : BasePool := (.node gPool3p124_pool124Part0359
    gPool3p124_pool124Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0362 : BasePool := (.node gPool3p124_pool124Part0358
    gPool3p124_pool124Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0363 : BasePool := (.node gPool3p124_pool124Part0355
    gPool3p124_pool124Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0364 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0365 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0366 : BasePool := (.node gPool3p124_pool124Part0364
    gPool3p124_pool124Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0367 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0368 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0369 : BasePool := (.node gPool3p124_pool124Part0367
    gPool3p124_pool124Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0370 : BasePool := (.node gPool3p124_pool124Part0366
    gPool3p124_pool124Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0371 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0372 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0373 : BasePool := (.node gPool3p124_pool124Part0371
    gPool3p124_pool124Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0374 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0375 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0376 : BasePool := (.node gPool3p124_pool124Part0374
    gPool3p124_pool124Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0377 : BasePool := (.node gPool3p124_pool124Part0373
    gPool3p124_pool124Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0378 : BasePool := (.node gPool3p124_pool124Part0370
    gPool3p124_pool124Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0379 : BasePool := (.node gPool3p124_pool124Part0363
    gPool3p124_pool124Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0380 : BasePool := (.node gPool3p124_pool124Part0348
    gPool3p124_pool124Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0381 : BasePool := (.node gPool3p124_pool124Part0317
    gPool3p124_pool124Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0382 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0383 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0384 : BasePool := (.node gPool3p124_pool124Part0382
    gPool3p124_pool124Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0385 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0386 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0387 : BasePool := (.node gPool3p124_pool124Part0385
    gPool3p124_pool124Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0388 : BasePool := (.node gPool3p124_pool124Part0384
    gPool3p124_pool124Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0389 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0390 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0391 : BasePool := (.node gPool3p124_pool124Part0389
    gPool3p124_pool124Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0392 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0393 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0394 : BasePool := (.node gPool3p124_pool124Part0392
    gPool3p124_pool124Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0395 : BasePool := (.node gPool3p124_pool124Part0391
    gPool3p124_pool124Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0396 : BasePool := (.node gPool3p124_pool124Part0388
    gPool3p124_pool124Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0397 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0398 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0399 : BasePool := (.node gPool3p124_pool124Part0397
    gPool3p124_pool124Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0400 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0401 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0402 : BasePool := (.node gPool3p124_pool124Part0400
    gPool3p124_pool124Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0403 : BasePool := (.node gPool3p124_pool124Part0399
    gPool3p124_pool124Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0404 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0405 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0406 : BasePool := (.node gPool3p124_pool124Part0404
    gPool3p124_pool124Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0407 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0408 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0409 : BasePool := (.node gPool3p124_pool124Part0407
    gPool3p124_pool124Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0410 : BasePool := (.node gPool3p124_pool124Part0406
    gPool3p124_pool124Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0411 : BasePool := (.node gPool3p124_pool124Part0403
    gPool3p124_pool124Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0412 : BasePool := (.node gPool3p124_pool124Part0396
    gPool3p124_pool124Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0413 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0414 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0415 : BasePool := (.node gPool3p124_pool124Part0413
    gPool3p124_pool124Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0416 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0417 : BasePool := (.leaf ⟨((-2465, -4930,
    -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0418 : BasePool := (.node gPool3p124_pool124Part0416
    gPool3p124_pool124Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0419 : BasePool := (.node gPool3p124_pool124Part0415
    gPool3p124_pool124Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0420 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0421 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0422 : BasePool := (.node gPool3p124_pool124Part0420
    gPool3p124_pool124Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0423 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0424 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0425 : BasePool := (.node gPool3p124_pool124Part0423
    gPool3p124_pool124Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0426 : BasePool := (.node gPool3p124_pool124Part0422
    gPool3p124_pool124Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0427 : BasePool := (.node gPool3p124_pool124Part0419
    gPool3p124_pool124Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0428 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0429 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0430 : BasePool := (.node gPool3p124_pool124Part0428
    gPool3p124_pool124Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0431 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0432 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0433 : BasePool := (.node gPool3p124_pool124Part0431
    gPool3p124_pool124Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0434 : BasePool := (.node gPool3p124_pool124Part0430
    gPool3p124_pool124Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0435 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0436 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0437 : BasePool := (.node gPool3p124_pool124Part0435
    gPool3p124_pool124Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0438 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0439 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0440 : BasePool := (.node gPool3p124_pool124Part0438
    gPool3p124_pool124Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0441 : BasePool := (.node gPool3p124_pool124Part0437
    gPool3p124_pool124Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0442 : BasePool := (.node gPool3p124_pool124Part0434
    gPool3p124_pool124Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0443 : BasePool := (.node gPool3p124_pool124Part0427
    gPool3p124_pool124Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0444 : BasePool := (.node gPool3p124_pool124Part0412
    gPool3p124_pool124Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0445 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0446 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0447 : BasePool := (.node gPool3p124_pool124Part0445
    gPool3p124_pool124Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0448 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0449 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0450 : BasePool := (.node gPool3p124_pool124Part0448
    gPool3p124_pool124Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0451 : BasePool := (.node gPool3p124_pool124Part0447
    gPool3p124_pool124Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0452 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0453 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0454 : BasePool := (.node gPool3p124_pool124Part0452
    gPool3p124_pool124Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0455 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0456 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0457 : BasePool := (.node gPool3p124_pool124Part0455
    gPool3p124_pool124Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0458 : BasePool := (.node gPool3p124_pool124Part0454
    gPool3p124_pool124Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0459 : BasePool := (.node gPool3p124_pool124Part0451
    gPool3p124_pool124Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0460 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0461 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0462 : BasePool := (.node gPool3p124_pool124Part0460
    gPool3p124_pool124Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0463 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0464 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0465 : BasePool := (.node gPool3p124_pool124Part0463
    gPool3p124_pool124Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0466 : BasePool := (.node gPool3p124_pool124Part0462
    gPool3p124_pool124Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0467 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0468 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0469 : BasePool := (.node gPool3p124_pool124Part0467
    gPool3p124_pool124Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0470 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0471 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0472 : BasePool := (.node gPool3p124_pool124Part0470
    gPool3p124_pool124Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0473 : BasePool := (.node gPool3p124_pool124Part0469
    gPool3p124_pool124Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0474 : BasePool := (.node gPool3p124_pool124Part0466
    gPool3p124_pool124Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0475 : BasePool := (.node gPool3p124_pool124Part0459
    gPool3p124_pool124Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0476 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0477 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930,
    -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0478 : BasePool := (.node gPool3p124_pool124Part0476
    gPool3p124_pool124Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0479 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0480 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930,
    4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0481 : BasePool := (.node gPool3p124_pool124Part0479
    gPool3p124_pool124Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0482 : BasePool := (.node gPool3p124_pool124Part0478
    gPool3p124_pool124Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0483 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0484 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465,
    4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0485 : BasePool := (.node gPool3p124_pool124Part0483
    gPool3p124_pool124Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0486 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0487 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0488 : BasePool := (.node gPool3p124_pool124Part0486
    gPool3p124_pool124Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0489 : BasePool := (.node gPool3p124_pool124Part0485
    gPool3p124_pool124Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0490 : BasePool := (.node gPool3p124_pool124Part0482
    gPool3p124_pool124Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0491 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0492 : BasePool := (.leaf ⟨((-2465,
    -4930, -4930), (-4930, -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0493 : BasePool := (.node gPool3p124_pool124Part0491
    gPool3p124_pool124Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0494 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0495 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0496 : BasePool := (.node gPool3p124_pool124Part0494
    gPool3p124_pool124Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0497 : BasePool := (.node gPool3p124_pool124Part0493
    gPool3p124_pool124Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0498 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0499 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0500 : BasePool := (.node gPool3p124_pool124Part0498
    gPool3p124_pool124Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0501 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0502 : BasePool := (.leaf ⟨((-2465, -4930, -4930),
    (-4930,
    -2465, 4930), (-4930, 4930, -2465)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0503 : BasePool := (.node gPool3p124_pool124Part0501
    gPool3p124_pool124Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0504 : BasePool := (.node gPool3p124_pool124Part0500
    gPool3p124_pool124Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0505 : BasePool := (.node gPool3p124_pool124Part0497
    gPool3p124_pool124Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0506 : BasePool := (.node gPool3p124_pool124Part0490
    gPool3p124_pool124Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0507 : BasePool := (.node gPool3p124_pool124Part0475
    gPool3p124_pool124Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0508 : BasePool := (.node gPool3p124_pool124Part0444
    gPool3p124_pool124Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0509 : BasePool := (.node gPool3p124_pool124Part0381
    gPool3p124_pool124Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p124_pool124Part0510 : BasePool := (.node gPool3p124_pool124Part0254
    gPool3p124_pool124Part0509)

/-- Generated certificate root. -/
noncomputable def pool124 : BasePool := gPool3p124_pool124Part0510

theorem pool124_ok : poolValid 17 29 dirs17 dirs29 pool124 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
