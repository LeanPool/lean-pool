/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p122 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool122` for the quad geo pool8p122 case. -/
noncomputable abbrev gPool8p122_pool122Part0000 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0001 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0002 : BasePool := (.node gPool8p122_pool122Part0000
    gPool8p122_pool122Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0003 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0004 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0005 : BasePool := (.node gPool8p122_pool122Part0003
    gPool8p122_pool122Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0006 : BasePool := (.node gPool8p122_pool122Part0002
    gPool8p122_pool122Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0007 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0008 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0009 : BasePool := (.node gPool8p122_pool122Part0007
    gPool8p122_pool122Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0010 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0011 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0012 : BasePool := (.node gPool8p122_pool122Part0010
    gPool8p122_pool122Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0013 : BasePool := (.node gPool8p122_pool122Part0009
    gPool8p122_pool122Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0014 : BasePool := (.node gPool8p122_pool122Part0006
    gPool8p122_pool122Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0015 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0016 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0017 : BasePool := (.node gPool8p122_pool122Part0015
    gPool8p122_pool122Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0018 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0019 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0020 : BasePool := (.node gPool8p122_pool122Part0018
    gPool8p122_pool122Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0021 : BasePool := (.node gPool8p122_pool122Part0017
    gPool8p122_pool122Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0022 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0023 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0024 : BasePool := (.node gPool8p122_pool122Part0022
    gPool8p122_pool122Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0025 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0026 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0027 : BasePool := (.node gPool8p122_pool122Part0025
    gPool8p122_pool122Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0028 : BasePool := (.node gPool8p122_pool122Part0024
    gPool8p122_pool122Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0029 : BasePool := (.node gPool8p122_pool122Part0021
    gPool8p122_pool122Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0030 : BasePool := (.node gPool8p122_pool122Part0014
    gPool8p122_pool122Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0031 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0032 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0033 : BasePool := (.node gPool8p122_pool122Part0031
    gPool8p122_pool122Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0034 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0035 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0036 : BasePool := (.node gPool8p122_pool122Part0034
    gPool8p122_pool122Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0037 : BasePool := (.node gPool8p122_pool122Part0033
    gPool8p122_pool122Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0038 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0039 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0040 : BasePool := (.node gPool8p122_pool122Part0038
    gPool8p122_pool122Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0041 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0042 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0043 : BasePool := (.node gPool8p122_pool122Part0041
    gPool8p122_pool122Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0044 : BasePool := (.node gPool8p122_pool122Part0040
    gPool8p122_pool122Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0045 : BasePool := (.node gPool8p122_pool122Part0037
    gPool8p122_pool122Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0046 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0047 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0048 : BasePool := (.node gPool8p122_pool122Part0046
    gPool8p122_pool122Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0049 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0050 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0051 : BasePool := (.node gPool8p122_pool122Part0049
    gPool8p122_pool122Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0052 : BasePool := (.node gPool8p122_pool122Part0048
    gPool8p122_pool122Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0053 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0054 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0055 : BasePool := (.node gPool8p122_pool122Part0053
    gPool8p122_pool122Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0056 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0057 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0058 : BasePool := (.node gPool8p122_pool122Part0056
    gPool8p122_pool122Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0059 : BasePool := (.node gPool8p122_pool122Part0055
    gPool8p122_pool122Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0060 : BasePool := (.node gPool8p122_pool122Part0052
    gPool8p122_pool122Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0061 : BasePool := (.node gPool8p122_pool122Part0045
    gPool8p122_pool122Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0062 : BasePool := (.node gPool8p122_pool122Part0030
    gPool8p122_pool122Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0063 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0064 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0065 : BasePool := (.node gPool8p122_pool122Part0063
    gPool8p122_pool122Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0066 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0067 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0068 : BasePool := (.node gPool8p122_pool122Part0066
    gPool8p122_pool122Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0069 : BasePool := (.node gPool8p122_pool122Part0065
    gPool8p122_pool122Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0070 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0071 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0072 : BasePool := (.node gPool8p122_pool122Part0070
    gPool8p122_pool122Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0073 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0074 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0075 : BasePool := (.node gPool8p122_pool122Part0073
    gPool8p122_pool122Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0076 : BasePool := (.node gPool8p122_pool122Part0072
    gPool8p122_pool122Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0077 : BasePool := (.node gPool8p122_pool122Part0069
    gPool8p122_pool122Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0078 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0079 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0080 : BasePool := (.node gPool8p122_pool122Part0078
    gPool8p122_pool122Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0081 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0082 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0083 : BasePool := (.node gPool8p122_pool122Part0081
    gPool8p122_pool122Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0084 : BasePool := (.node gPool8p122_pool122Part0080
    gPool8p122_pool122Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0085 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0086 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0087 : BasePool := (.node gPool8p122_pool122Part0085
    gPool8p122_pool122Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0088 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0089 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0090 : BasePool := (.node gPool8p122_pool122Part0088
    gPool8p122_pool122Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0091 : BasePool := (.node gPool8p122_pool122Part0087
    gPool8p122_pool122Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0092 : BasePool := (.node gPool8p122_pool122Part0084
    gPool8p122_pool122Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0093 : BasePool := (.node gPool8p122_pool122Part0077
    gPool8p122_pool122Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0094 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0095 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0096 : BasePool := (.node gPool8p122_pool122Part0094
    gPool8p122_pool122Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0097 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0098 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0099 : BasePool := (.node gPool8p122_pool122Part0097
    gPool8p122_pool122Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0100 : BasePool := (.node gPool8p122_pool122Part0096
    gPool8p122_pool122Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0101 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0102 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0103 : BasePool := (.node gPool8p122_pool122Part0101
    gPool8p122_pool122Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0104 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0105 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0106 : BasePool := (.node gPool8p122_pool122Part0104
    gPool8p122_pool122Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0107 : BasePool := (.node gPool8p122_pool122Part0103
    gPool8p122_pool122Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0108 : BasePool := (.node gPool8p122_pool122Part0100
    gPool8p122_pool122Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0109 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0110 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0111 : BasePool := (.node gPool8p122_pool122Part0109
    gPool8p122_pool122Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0112 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0113 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0114 : BasePool := (.node gPool8p122_pool122Part0112
    gPool8p122_pool122Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0115 : BasePool := (.node gPool8p122_pool122Part0111
    gPool8p122_pool122Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0116 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0117 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0118 : BasePool := (.node gPool8p122_pool122Part0116
    gPool8p122_pool122Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0119 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0120 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0121 : BasePool := (.node gPool8p122_pool122Part0119
    gPool8p122_pool122Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0122 : BasePool := (.node gPool8p122_pool122Part0118
    gPool8p122_pool122Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0123 : BasePool := (.node gPool8p122_pool122Part0115
    gPool8p122_pool122Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0124 : BasePool := (.node gPool8p122_pool122Part0108
    gPool8p122_pool122Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0125 : BasePool := (.node gPool8p122_pool122Part0093
    gPool8p122_pool122Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0126 : BasePool := (.node gPool8p122_pool122Part0062
    gPool8p122_pool122Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0127 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0128 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0129 : BasePool := (.node gPool8p122_pool122Part0127
    gPool8p122_pool122Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0130 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0131 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0132 : BasePool := (.node gPool8p122_pool122Part0130
    gPool8p122_pool122Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0133 : BasePool := (.node gPool8p122_pool122Part0129
    gPool8p122_pool122Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0134 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0135 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0136 : BasePool := (.node gPool8p122_pool122Part0134
    gPool8p122_pool122Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0137 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0138 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0139 : BasePool := (.node gPool8p122_pool122Part0137
    gPool8p122_pool122Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0140 : BasePool := (.node gPool8p122_pool122Part0136
    gPool8p122_pool122Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0141 : BasePool := (.node gPool8p122_pool122Part0133
    gPool8p122_pool122Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0142 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0143 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0144 : BasePool := (.node gPool8p122_pool122Part0142
    gPool8p122_pool122Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0145 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0146 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0147 : BasePool := (.node gPool8p122_pool122Part0145
    gPool8p122_pool122Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0148 : BasePool := (.node gPool8p122_pool122Part0144
    gPool8p122_pool122Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0149 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0150 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0151 : BasePool := (.node gPool8p122_pool122Part0149
    gPool8p122_pool122Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0152 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0153 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0154 : BasePool := (.node gPool8p122_pool122Part0152
    gPool8p122_pool122Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0155 : BasePool := (.node gPool8p122_pool122Part0151
    gPool8p122_pool122Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0156 : BasePool := (.node gPool8p122_pool122Part0148
    gPool8p122_pool122Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0157 : BasePool := (.node gPool8p122_pool122Part0141
    gPool8p122_pool122Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0158 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0159 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0160 : BasePool := (.node gPool8p122_pool122Part0158
    gPool8p122_pool122Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0161 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0162 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0163 : BasePool := (.node gPool8p122_pool122Part0161
    gPool8p122_pool122Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0164 : BasePool := (.node gPool8p122_pool122Part0160
    gPool8p122_pool122Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0165 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0166 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0167 : BasePool := (.node gPool8p122_pool122Part0165
    gPool8p122_pool122Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0168 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0169 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0170 : BasePool := (.node gPool8p122_pool122Part0168
    gPool8p122_pool122Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0171 : BasePool := (.node gPool8p122_pool122Part0167
    gPool8p122_pool122Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0172 : BasePool := (.node gPool8p122_pool122Part0164
    gPool8p122_pool122Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0173 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0174 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0175 : BasePool := (.node gPool8p122_pool122Part0173
    gPool8p122_pool122Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0176 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0177 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0178 : BasePool := (.node gPool8p122_pool122Part0176
    gPool8p122_pool122Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0179 : BasePool := (.node gPool8p122_pool122Part0175
    gPool8p122_pool122Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0180 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0181 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0182 : BasePool := (.node gPool8p122_pool122Part0180
    gPool8p122_pool122Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0183 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0184 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0185 : BasePool := (.node gPool8p122_pool122Part0183
    gPool8p122_pool122Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0186 : BasePool := (.node gPool8p122_pool122Part0182
    gPool8p122_pool122Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0187 : BasePool := (.node gPool8p122_pool122Part0179
    gPool8p122_pool122Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0188 : BasePool := (.node gPool8p122_pool122Part0172
    gPool8p122_pool122Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0189 : BasePool := (.node gPool8p122_pool122Part0157
    gPool8p122_pool122Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0190 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0191 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0192 : BasePool := (.node gPool8p122_pool122Part0190
    gPool8p122_pool122Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0193 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0194 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0195 : BasePool := (.node gPool8p122_pool122Part0193
    gPool8p122_pool122Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0196 : BasePool := (.node gPool8p122_pool122Part0192
    gPool8p122_pool122Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0197 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0198 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0199 : BasePool := (.node gPool8p122_pool122Part0197
    gPool8p122_pool122Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0200 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0201 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0202 : BasePool := (.node gPool8p122_pool122Part0200
    gPool8p122_pool122Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0203 : BasePool := (.node gPool8p122_pool122Part0199
    gPool8p122_pool122Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0204 : BasePool := (.node gPool8p122_pool122Part0196
    gPool8p122_pool122Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0205 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0206 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0207 : BasePool := (.node gPool8p122_pool122Part0205
    gPool8p122_pool122Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0208 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0209 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0210 : BasePool := (.node gPool8p122_pool122Part0208
    gPool8p122_pool122Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0211 : BasePool := (.node gPool8p122_pool122Part0207
    gPool8p122_pool122Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0212 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0213 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0214 : BasePool := (.node gPool8p122_pool122Part0212
    gPool8p122_pool122Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0215 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0216 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0217 : BasePool := (.node gPool8p122_pool122Part0215
    gPool8p122_pool122Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0218 : BasePool := (.node gPool8p122_pool122Part0214
    gPool8p122_pool122Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0219 : BasePool := (.node gPool8p122_pool122Part0211
    gPool8p122_pool122Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0220 : BasePool := (.node gPool8p122_pool122Part0204
    gPool8p122_pool122Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0221 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0222 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0223 : BasePool := (.node gPool8p122_pool122Part0221
    gPool8p122_pool122Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0224 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0225 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0226 : BasePool := (.node gPool8p122_pool122Part0224
    gPool8p122_pool122Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0227 : BasePool := (.node gPool8p122_pool122Part0223
    gPool8p122_pool122Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0228 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0229 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0230 : BasePool := (.node gPool8p122_pool122Part0228
    gPool8p122_pool122Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0231 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0232 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0233 : BasePool := (.node gPool8p122_pool122Part0231
    gPool8p122_pool122Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0234 : BasePool := (.node gPool8p122_pool122Part0230
    gPool8p122_pool122Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0235 : BasePool := (.node gPool8p122_pool122Part0227
    gPool8p122_pool122Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0236 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0237 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0238 : BasePool := (.node gPool8p122_pool122Part0236
    gPool8p122_pool122Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0239 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0240 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0241 : BasePool := (.node gPool8p122_pool122Part0239
    gPool8p122_pool122Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0242 : BasePool := (.node gPool8p122_pool122Part0238
    gPool8p122_pool122Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0243 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0244 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0245 : BasePool := (.node gPool8p122_pool122Part0243
    gPool8p122_pool122Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0246 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0247 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0248 : BasePool := (.node gPool8p122_pool122Part0246
    gPool8p122_pool122Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0249 : BasePool := (.node gPool8p122_pool122Part0245
    gPool8p122_pool122Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0250 : BasePool := (.node gPool8p122_pool122Part0242
    gPool8p122_pool122Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0251 : BasePool := (.node gPool8p122_pool122Part0235
    gPool8p122_pool122Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0252 : BasePool := (.node gPool8p122_pool122Part0220
    gPool8p122_pool122Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0253 : BasePool := (.node gPool8p122_pool122Part0189
    gPool8p122_pool122Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0254 : BasePool := (.node gPool8p122_pool122Part0126
    gPool8p122_pool122Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0255 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0256 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0257 : BasePool := (.node gPool8p122_pool122Part0255
    gPool8p122_pool122Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0258 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0259 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0260 : BasePool := (.node gPool8p122_pool122Part0258
    gPool8p122_pool122Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0261 : BasePool := (.node gPool8p122_pool122Part0257
    gPool8p122_pool122Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0262 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0263 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0264 : BasePool := (.node gPool8p122_pool122Part0262
    gPool8p122_pool122Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0265 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0266 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0267 : BasePool := (.node gPool8p122_pool122Part0265
    gPool8p122_pool122Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0268 : BasePool := (.node gPool8p122_pool122Part0264
    gPool8p122_pool122Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0269 : BasePool := (.node gPool8p122_pool122Part0261
    gPool8p122_pool122Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0270 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0271 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0272 : BasePool := (.node gPool8p122_pool122Part0270
    gPool8p122_pool122Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0273 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0274 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0275 : BasePool := (.node gPool8p122_pool122Part0273
    gPool8p122_pool122Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0276 : BasePool := (.node gPool8p122_pool122Part0272
    gPool8p122_pool122Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0277 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0278 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0279 : BasePool := (.node gPool8p122_pool122Part0277
    gPool8p122_pool122Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0280 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0281 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0282 : BasePool := (.node gPool8p122_pool122Part0280
    gPool8p122_pool122Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0283 : BasePool := (.node gPool8p122_pool122Part0279
    gPool8p122_pool122Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0284 : BasePool := (.node gPool8p122_pool122Part0276
    gPool8p122_pool122Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0285 : BasePool := (.node gPool8p122_pool122Part0269
    gPool8p122_pool122Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0286 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0287 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0288 : BasePool := (.node gPool8p122_pool122Part0286
    gPool8p122_pool122Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0289 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0290 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0291 : BasePool := (.node gPool8p122_pool122Part0289
    gPool8p122_pool122Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0292 : BasePool := (.node gPool8p122_pool122Part0288
    gPool8p122_pool122Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0293 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0294 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0295 : BasePool := (.node gPool8p122_pool122Part0293
    gPool8p122_pool122Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0296 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0297 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0298 : BasePool := (.node gPool8p122_pool122Part0296
    gPool8p122_pool122Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0299 : BasePool := (.node gPool8p122_pool122Part0295
    gPool8p122_pool122Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0300 : BasePool := (.node gPool8p122_pool122Part0292
    gPool8p122_pool122Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0301 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0302 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0303 : BasePool := (.node gPool8p122_pool122Part0301
    gPool8p122_pool122Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0304 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0305 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0306 : BasePool := (.node gPool8p122_pool122Part0304
    gPool8p122_pool122Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0307 : BasePool := (.node gPool8p122_pool122Part0303
    gPool8p122_pool122Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0308 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0309 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0310 : BasePool := (.node gPool8p122_pool122Part0308
    gPool8p122_pool122Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0311 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0312 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0313 : BasePool := (.node gPool8p122_pool122Part0311
    gPool8p122_pool122Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0314 : BasePool := (.node gPool8p122_pool122Part0310
    gPool8p122_pool122Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0315 : BasePool := (.node gPool8p122_pool122Part0307
    gPool8p122_pool122Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0316 : BasePool := (.node gPool8p122_pool122Part0300
    gPool8p122_pool122Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0317 : BasePool := (.node gPool8p122_pool122Part0285
    gPool8p122_pool122Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0318 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0319 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0320 : BasePool := (.node gPool8p122_pool122Part0318
    gPool8p122_pool122Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0321 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0322 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0323 : BasePool := (.node gPool8p122_pool122Part0321
    gPool8p122_pool122Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0324 : BasePool := (.node gPool8p122_pool122Part0320
    gPool8p122_pool122Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0325 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0326 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0327 : BasePool := (.node gPool8p122_pool122Part0325
    gPool8p122_pool122Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0328 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0329 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0330 : BasePool := (.node gPool8p122_pool122Part0328
    gPool8p122_pool122Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0331 : BasePool := (.node gPool8p122_pool122Part0327
    gPool8p122_pool122Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0332 : BasePool := (.node gPool8p122_pool122Part0324
    gPool8p122_pool122Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0333 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0334 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0335 : BasePool := (.node gPool8p122_pool122Part0333
    gPool8p122_pool122Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0336 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0337 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0338 : BasePool := (.node gPool8p122_pool122Part0336
    gPool8p122_pool122Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0339 : BasePool := (.node gPool8p122_pool122Part0335
    gPool8p122_pool122Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0340 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0341 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0342 : BasePool := (.node gPool8p122_pool122Part0340
    gPool8p122_pool122Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0343 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0344 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0345 : BasePool := (.node gPool8p122_pool122Part0343
    gPool8p122_pool122Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0346 : BasePool := (.node gPool8p122_pool122Part0342
    gPool8p122_pool122Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0347 : BasePool := (.node gPool8p122_pool122Part0339
    gPool8p122_pool122Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0348 : BasePool := (.node gPool8p122_pool122Part0332
    gPool8p122_pool122Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0349 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0350 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0351 : BasePool := (.node gPool8p122_pool122Part0349
    gPool8p122_pool122Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0352 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0353 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0354 : BasePool := (.node gPool8p122_pool122Part0352
    gPool8p122_pool122Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0355 : BasePool := (.node gPool8p122_pool122Part0351
    gPool8p122_pool122Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0356 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0357 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0358 : BasePool := (.node gPool8p122_pool122Part0356
    gPool8p122_pool122Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0359 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0360 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0361 : BasePool := (.node gPool8p122_pool122Part0359
    gPool8p122_pool122Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0362 : BasePool := (.node gPool8p122_pool122Part0358
    gPool8p122_pool122Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0363 : BasePool := (.node gPool8p122_pool122Part0355
    gPool8p122_pool122Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0364 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0365 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0366 : BasePool := (.node gPool8p122_pool122Part0364
    gPool8p122_pool122Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0367 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0368 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0369 : BasePool := (.node gPool8p122_pool122Part0367
    gPool8p122_pool122Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0370 : BasePool := (.node gPool8p122_pool122Part0366
    gPool8p122_pool122Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0371 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0372 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0373 : BasePool := (.node gPool8p122_pool122Part0371
    gPool8p122_pool122Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0374 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0375 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0376 : BasePool := (.node gPool8p122_pool122Part0374
    gPool8p122_pool122Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0377 : BasePool := (.node gPool8p122_pool122Part0373
    gPool8p122_pool122Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0378 : BasePool := (.node gPool8p122_pool122Part0370
    gPool8p122_pool122Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0379 : BasePool := (.node gPool8p122_pool122Part0363
    gPool8p122_pool122Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0380 : BasePool := (.node gPool8p122_pool122Part0348
    gPool8p122_pool122Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0381 : BasePool := (.node gPool8p122_pool122Part0317
    gPool8p122_pool122Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0382 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0383 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0384 : BasePool := (.node gPool8p122_pool122Part0382
    gPool8p122_pool122Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0385 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0386 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0387 : BasePool := (.node gPool8p122_pool122Part0385
    gPool8p122_pool122Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0388 : BasePool := (.node gPool8p122_pool122Part0384
    gPool8p122_pool122Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0389 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0390 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0391 : BasePool := (.node gPool8p122_pool122Part0389
    gPool8p122_pool122Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0392 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0393 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0394 : BasePool := (.node gPool8p122_pool122Part0392
    gPool8p122_pool122Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0395 : BasePool := (.node gPool8p122_pool122Part0391
    gPool8p122_pool122Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0396 : BasePool := (.node gPool8p122_pool122Part0388
    gPool8p122_pool122Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0397 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0398 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0399 : BasePool := (.node gPool8p122_pool122Part0397
    gPool8p122_pool122Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0400 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0401 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0402 : BasePool := (.node gPool8p122_pool122Part0400
    gPool8p122_pool122Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0403 : BasePool := (.node gPool8p122_pool122Part0399
    gPool8p122_pool122Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0404 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0405 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0406 : BasePool := (.node gPool8p122_pool122Part0404
    gPool8p122_pool122Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0407 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0408 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0409 : BasePool := (.node gPool8p122_pool122Part0407
    gPool8p122_pool122Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0410 : BasePool := (.node gPool8p122_pool122Part0406
    gPool8p122_pool122Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0411 : BasePool := (.node gPool8p122_pool122Part0403
    gPool8p122_pool122Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0412 : BasePool := (.node gPool8p122_pool122Part0396
    gPool8p122_pool122Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0413 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0414 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0415 : BasePool := (.node gPool8p122_pool122Part0413
    gPool8p122_pool122Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0416 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0417 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0418 : BasePool := (.node gPool8p122_pool122Part0416
    gPool8p122_pool122Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0419 : BasePool := (.node gPool8p122_pool122Part0415
    gPool8p122_pool122Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0420 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0421 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0422 : BasePool := (.node gPool8p122_pool122Part0420
    gPool8p122_pool122Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0423 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0424 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0425 : BasePool := (.node gPool8p122_pool122Part0423
    gPool8p122_pool122Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0426 : BasePool := (.node gPool8p122_pool122Part0422
    gPool8p122_pool122Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0427 : BasePool := (.node gPool8p122_pool122Part0419
    gPool8p122_pool122Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0428 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0429 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0430 : BasePool := (.node gPool8p122_pool122Part0428
    gPool8p122_pool122Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0431 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0432 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0433 : BasePool := (.node gPool8p122_pool122Part0431
    gPool8p122_pool122Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0434 : BasePool := (.node gPool8p122_pool122Part0430
    gPool8p122_pool122Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0435 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0436 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0437 : BasePool := (.node gPool8p122_pool122Part0435
    gPool8p122_pool122Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0438 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0439 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0440 : BasePool := (.node gPool8p122_pool122Part0438
    gPool8p122_pool122Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0441 : BasePool := (.node gPool8p122_pool122Part0437
    gPool8p122_pool122Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0442 : BasePool := (.node gPool8p122_pool122Part0434
    gPool8p122_pool122Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0443 : BasePool := (.node gPool8p122_pool122Part0427
    gPool8p122_pool122Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0444 : BasePool := (.node gPool8p122_pool122Part0412
    gPool8p122_pool122Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0445 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0446 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0447 : BasePool := (.node gPool8p122_pool122Part0445
    gPool8p122_pool122Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0448 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0449 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0450 : BasePool := (.node gPool8p122_pool122Part0448
    gPool8p122_pool122Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0451 : BasePool := (.node gPool8p122_pool122Part0447
    gPool8p122_pool122Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0452 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0453 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0454 : BasePool := (.node gPool8p122_pool122Part0452
    gPool8p122_pool122Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0455 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0456 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0457 : BasePool := (.node gPool8p122_pool122Part0455
    gPool8p122_pool122Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0458 : BasePool := (.node gPool8p122_pool122Part0454
    gPool8p122_pool122Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0459 : BasePool := (.node gPool8p122_pool122Part0451
    gPool8p122_pool122Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0460 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0461 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0462 : BasePool := (.node gPool8p122_pool122Part0460
    gPool8p122_pool122Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0463 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0464 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0465 : BasePool := (.node gPool8p122_pool122Part0463
    gPool8p122_pool122Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0466 : BasePool := (.node gPool8p122_pool122Part0462
    gPool8p122_pool122Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0467 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0468 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0469 : BasePool := (.node gPool8p122_pool122Part0467
    gPool8p122_pool122Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0470 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0471 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0472 : BasePool := (.node gPool8p122_pool122Part0470
    gPool8p122_pool122Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0473 : BasePool := (.node gPool8p122_pool122Part0469
    gPool8p122_pool122Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0474 : BasePool := (.node gPool8p122_pool122Part0466
    gPool8p122_pool122Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0475 : BasePool := (.node gPool8p122_pool122Part0459
    gPool8p122_pool122Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0476 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0477 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0478 : BasePool := (.node gPool8p122_pool122Part0476
    gPool8p122_pool122Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0479 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0480 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0481 : BasePool := (.node gPool8p122_pool122Part0479
    gPool8p122_pool122Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0482 : BasePool := (.node gPool8p122_pool122Part0478
    gPool8p122_pool122Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0483 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0484 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0485 : BasePool := (.node gPool8p122_pool122Part0483
    gPool8p122_pool122Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0486 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0487 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0488 : BasePool := (.node gPool8p122_pool122Part0486
    gPool8p122_pool122Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0489 : BasePool := (.node gPool8p122_pool122Part0485
    gPool8p122_pool122Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0490 : BasePool := (.node gPool8p122_pool122Part0482
    gPool8p122_pool122Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0491 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0492 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0493 : BasePool := (.node gPool8p122_pool122Part0491
    gPool8p122_pool122Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0494 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0495 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0496 : BasePool := (.node gPool8p122_pool122Part0494
    gPool8p122_pool122Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0497 : BasePool := (.node gPool8p122_pool122Part0493
    gPool8p122_pool122Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0498 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0499 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0500 : BasePool := (.node gPool8p122_pool122Part0498
    gPool8p122_pool122Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0501 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0502 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0503 : BasePool := (.node gPool8p122_pool122Part0501
    gPool8p122_pool122Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0504 : BasePool := (.node gPool8p122_pool122Part0500
    gPool8p122_pool122Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0505 : BasePool := (.node gPool8p122_pool122Part0497
    gPool8p122_pool122Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0506 : BasePool := (.node gPool8p122_pool122Part0490
    gPool8p122_pool122Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0507 : BasePool := (.node gPool8p122_pool122Part0475
    gPool8p122_pool122Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0508 : BasePool := (.node gPool8p122_pool122Part0444
    gPool8p122_pool122Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0509 : BasePool := (.node gPool8p122_pool122Part0381
    gPool8p122_pool122Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p122_pool122Part0510 : BasePool := (.node gPool8p122_pool122Part0254
    gPool8p122_pool122Part0509)

/-- Generated certificate root. -/
noncomputable def pool122 : BasePool := gPool8p122_pool122Part0510

theorem pool122_ok : poolValid 23 29 dirs23 dirs29 pool122 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
