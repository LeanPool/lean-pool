/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p127 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool127` for the quad geo pool8p127 case. -/
noncomputable abbrev gPool8p127_pool127Part0000 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0001 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0002 : BasePool := (.node gPool8p127_pool127Part0000
    gPool8p127_pool127Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0003 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0004 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0005 : BasePool := (.node gPool8p127_pool127Part0003
    gPool8p127_pool127Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0006 : BasePool := (.node gPool8p127_pool127Part0002
    gPool8p127_pool127Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0007 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0008 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0009 : BasePool := (.node gPool8p127_pool127Part0007
    gPool8p127_pool127Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0010 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0011 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0012 : BasePool := (.node gPool8p127_pool127Part0010
    gPool8p127_pool127Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0013 : BasePool := (.node gPool8p127_pool127Part0009
    gPool8p127_pool127Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0014 : BasePool := (.node gPool8p127_pool127Part0006
    gPool8p127_pool127Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0015 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0016 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0017 : BasePool := (.node gPool8p127_pool127Part0015
    gPool8p127_pool127Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0018 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0019 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0020 : BasePool := (.node gPool8p127_pool127Part0018
    gPool8p127_pool127Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0021 : BasePool := (.node gPool8p127_pool127Part0017
    gPool8p127_pool127Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0022 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0023 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0024 : BasePool := (.node gPool8p127_pool127Part0022
    gPool8p127_pool127Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0025 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0026 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0027 : BasePool := (.node gPool8p127_pool127Part0025
    gPool8p127_pool127Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0028 : BasePool := (.node gPool8p127_pool127Part0024
    gPool8p127_pool127Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0029 : BasePool := (.node gPool8p127_pool127Part0021
    gPool8p127_pool127Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0030 : BasePool := (.node gPool8p127_pool127Part0014
    gPool8p127_pool127Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0031 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0032 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0033 : BasePool := (.node gPool8p127_pool127Part0031
    gPool8p127_pool127Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0034 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0035 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0036 : BasePool := (.node gPool8p127_pool127Part0034
    gPool8p127_pool127Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0037 : BasePool := (.node gPool8p127_pool127Part0033
    gPool8p127_pool127Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0038 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0039 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0040 : BasePool := (.node gPool8p127_pool127Part0038
    gPool8p127_pool127Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0041 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0042 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0043 : BasePool := (.node gPool8p127_pool127Part0041
    gPool8p127_pool127Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0044 : BasePool := (.node gPool8p127_pool127Part0040
    gPool8p127_pool127Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0045 : BasePool := (.node gPool8p127_pool127Part0037
    gPool8p127_pool127Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0046 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0047 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0048 : BasePool := (.node gPool8p127_pool127Part0046
    gPool8p127_pool127Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0049 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0050 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0051 : BasePool := (.node gPool8p127_pool127Part0049
    gPool8p127_pool127Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0052 : BasePool := (.node gPool8p127_pool127Part0048
    gPool8p127_pool127Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0053 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0054 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0055 : BasePool := (.node gPool8p127_pool127Part0053
    gPool8p127_pool127Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0056 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0057 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0058 : BasePool := (.node gPool8p127_pool127Part0056
    gPool8p127_pool127Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0059 : BasePool := (.node gPool8p127_pool127Part0055
    gPool8p127_pool127Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0060 : BasePool := (.node gPool8p127_pool127Part0052
    gPool8p127_pool127Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0061 : BasePool := (.node gPool8p127_pool127Part0045
    gPool8p127_pool127Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0062 : BasePool := (.node gPool8p127_pool127Part0030
    gPool8p127_pool127Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0063 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0064 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0065 : BasePool := (.node gPool8p127_pool127Part0063
    gPool8p127_pool127Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0066 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0067 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0068 : BasePool := (.node gPool8p127_pool127Part0066
    gPool8p127_pool127Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0069 : BasePool := (.node gPool8p127_pool127Part0065
    gPool8p127_pool127Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0070 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0071 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0072 : BasePool := (.node gPool8p127_pool127Part0070
    gPool8p127_pool127Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0073 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0074 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0075 : BasePool := (.node gPool8p127_pool127Part0073
    gPool8p127_pool127Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0076 : BasePool := (.node gPool8p127_pool127Part0072
    gPool8p127_pool127Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0077 : BasePool := (.node gPool8p127_pool127Part0069
    gPool8p127_pool127Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0078 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0079 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0080 : BasePool := (.node gPool8p127_pool127Part0078
    gPool8p127_pool127Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0081 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0082 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0083 : BasePool := (.node gPool8p127_pool127Part0081
    gPool8p127_pool127Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0084 : BasePool := (.node gPool8p127_pool127Part0080
    gPool8p127_pool127Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0085 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0086 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0087 : BasePool := (.node gPool8p127_pool127Part0085
    gPool8p127_pool127Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0088 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0089 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0090 : BasePool := (.node gPool8p127_pool127Part0088
    gPool8p127_pool127Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0091 : BasePool := (.node gPool8p127_pool127Part0087
    gPool8p127_pool127Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0092 : BasePool := (.node gPool8p127_pool127Part0084
    gPool8p127_pool127Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0093 : BasePool := (.node gPool8p127_pool127Part0077
    gPool8p127_pool127Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0094 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0095 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0096 : BasePool := (.node gPool8p127_pool127Part0094
    gPool8p127_pool127Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0097 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0098 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0099 : BasePool := (.node gPool8p127_pool127Part0097
    gPool8p127_pool127Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0100 : BasePool := (.node gPool8p127_pool127Part0096
    gPool8p127_pool127Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0101 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0102 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0103 : BasePool := (.node gPool8p127_pool127Part0101
    gPool8p127_pool127Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0104 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0105 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0106 : BasePool := (.node gPool8p127_pool127Part0104
    gPool8p127_pool127Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0107 : BasePool := (.node gPool8p127_pool127Part0103
    gPool8p127_pool127Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0108 : BasePool := (.node gPool8p127_pool127Part0100
    gPool8p127_pool127Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0109 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0110 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0111 : BasePool := (.node gPool8p127_pool127Part0109
    gPool8p127_pool127Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0112 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0113 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0114 : BasePool := (.node gPool8p127_pool127Part0112
    gPool8p127_pool127Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0115 : BasePool := (.node gPool8p127_pool127Part0111
    gPool8p127_pool127Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0116 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0117 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0118 : BasePool := (.node gPool8p127_pool127Part0116
    gPool8p127_pool127Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0119 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0120 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0121 : BasePool := (.node gPool8p127_pool127Part0119
    gPool8p127_pool127Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0122 : BasePool := (.node gPool8p127_pool127Part0118
    gPool8p127_pool127Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0123 : BasePool := (.node gPool8p127_pool127Part0115
    gPool8p127_pool127Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0124 : BasePool := (.node gPool8p127_pool127Part0108
    gPool8p127_pool127Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0125 : BasePool := (.node gPool8p127_pool127Part0093
    gPool8p127_pool127Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0126 : BasePool := (.node gPool8p127_pool127Part0062
    gPool8p127_pool127Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0127 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0128 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0129 : BasePool := (.node gPool8p127_pool127Part0127
    gPool8p127_pool127Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0130 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0131 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0132 : BasePool := (.node gPool8p127_pool127Part0130
    gPool8p127_pool127Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0133 : BasePool := (.node gPool8p127_pool127Part0129
    gPool8p127_pool127Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0134 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0135 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0136 : BasePool := (.node gPool8p127_pool127Part0134
    gPool8p127_pool127Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0137 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0138 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0139 : BasePool := (.node gPool8p127_pool127Part0137
    gPool8p127_pool127Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0140 : BasePool := (.node gPool8p127_pool127Part0136
    gPool8p127_pool127Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0141 : BasePool := (.node gPool8p127_pool127Part0133
    gPool8p127_pool127Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0142 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0143 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0144 : BasePool := (.node gPool8p127_pool127Part0142
    gPool8p127_pool127Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0145 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0146 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0147 : BasePool := (.node gPool8p127_pool127Part0145
    gPool8p127_pool127Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0148 : BasePool := (.node gPool8p127_pool127Part0144
    gPool8p127_pool127Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0149 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0150 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0151 : BasePool := (.node gPool8p127_pool127Part0149
    gPool8p127_pool127Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0152 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0153 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0154 : BasePool := (.node gPool8p127_pool127Part0152
    gPool8p127_pool127Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0155 : BasePool := (.node gPool8p127_pool127Part0151
    gPool8p127_pool127Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0156 : BasePool := (.node gPool8p127_pool127Part0148
    gPool8p127_pool127Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0157 : BasePool := (.node gPool8p127_pool127Part0141
    gPool8p127_pool127Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0158 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0159 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0160 : BasePool := (.node gPool8p127_pool127Part0158
    gPool8p127_pool127Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0161 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0162 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0163 : BasePool := (.node gPool8p127_pool127Part0161
    gPool8p127_pool127Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0164 : BasePool := (.node gPool8p127_pool127Part0160
    gPool8p127_pool127Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0165 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0166 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0167 : BasePool := (.node gPool8p127_pool127Part0165
    gPool8p127_pool127Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0168 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0169 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0170 : BasePool := (.node gPool8p127_pool127Part0168
    gPool8p127_pool127Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0171 : BasePool := (.node gPool8p127_pool127Part0167
    gPool8p127_pool127Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0172 : BasePool := (.node gPool8p127_pool127Part0164
    gPool8p127_pool127Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0173 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0174 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0175 : BasePool := (.node gPool8p127_pool127Part0173
    gPool8p127_pool127Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0176 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0177 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0178 : BasePool := (.node gPool8p127_pool127Part0176
    gPool8p127_pool127Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0179 : BasePool := (.node gPool8p127_pool127Part0175
    gPool8p127_pool127Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0180 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0181 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0182 : BasePool := (.node gPool8p127_pool127Part0180
    gPool8p127_pool127Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0183 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0184 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0185 : BasePool := (.node gPool8p127_pool127Part0183
    gPool8p127_pool127Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0186 : BasePool := (.node gPool8p127_pool127Part0182
    gPool8p127_pool127Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0187 : BasePool := (.node gPool8p127_pool127Part0179
    gPool8p127_pool127Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0188 : BasePool := (.node gPool8p127_pool127Part0172
    gPool8p127_pool127Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0189 : BasePool := (.node gPool8p127_pool127Part0157
    gPool8p127_pool127Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0190 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0191 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0192 : BasePool := (.node gPool8p127_pool127Part0190
    gPool8p127_pool127Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0193 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0194 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0195 : BasePool := (.node gPool8p127_pool127Part0193
    gPool8p127_pool127Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0196 : BasePool := (.node gPool8p127_pool127Part0192
    gPool8p127_pool127Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0197 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0198 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0199 : BasePool := (.node gPool8p127_pool127Part0197
    gPool8p127_pool127Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0200 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0201 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0202 : BasePool := (.node gPool8p127_pool127Part0200
    gPool8p127_pool127Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0203 : BasePool := (.node gPool8p127_pool127Part0199
    gPool8p127_pool127Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0204 : BasePool := (.node gPool8p127_pool127Part0196
    gPool8p127_pool127Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0205 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0206 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0207 : BasePool := (.node gPool8p127_pool127Part0205
    gPool8p127_pool127Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0208 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0209 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0210 : BasePool := (.node gPool8p127_pool127Part0208
    gPool8p127_pool127Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0211 : BasePool := (.node gPool8p127_pool127Part0207
    gPool8p127_pool127Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0212 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0213 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0214 : BasePool := (.node gPool8p127_pool127Part0212
    gPool8p127_pool127Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0215 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0216 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0217 : BasePool := (.node gPool8p127_pool127Part0215
    gPool8p127_pool127Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0218 : BasePool := (.node gPool8p127_pool127Part0214
    gPool8p127_pool127Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0219 : BasePool := (.node gPool8p127_pool127Part0211
    gPool8p127_pool127Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0220 : BasePool := (.node gPool8p127_pool127Part0204
    gPool8p127_pool127Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0221 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0222 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0223 : BasePool := (.node gPool8p127_pool127Part0221
    gPool8p127_pool127Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0224 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0225 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0226 : BasePool := (.node gPool8p127_pool127Part0224
    gPool8p127_pool127Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0227 : BasePool := (.node gPool8p127_pool127Part0223
    gPool8p127_pool127Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0228 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0229 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0230 : BasePool := (.node gPool8p127_pool127Part0228
    gPool8p127_pool127Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0231 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0232 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0233 : BasePool := (.node gPool8p127_pool127Part0231
    gPool8p127_pool127Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0234 : BasePool := (.node gPool8p127_pool127Part0230
    gPool8p127_pool127Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0235 : BasePool := (.node gPool8p127_pool127Part0227
    gPool8p127_pool127Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0236 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0237 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0238 : BasePool := (.node gPool8p127_pool127Part0236
    gPool8p127_pool127Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0239 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0240 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0241 : BasePool := (.node gPool8p127_pool127Part0239
    gPool8p127_pool127Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0242 : BasePool := (.node gPool8p127_pool127Part0238
    gPool8p127_pool127Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0243 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0244 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0245 : BasePool := (.node gPool8p127_pool127Part0243
    gPool8p127_pool127Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0246 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0247 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0248 : BasePool := (.node gPool8p127_pool127Part0246
    gPool8p127_pool127Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0249 : BasePool := (.node gPool8p127_pool127Part0245
    gPool8p127_pool127Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0250 : BasePool := (.node gPool8p127_pool127Part0242
    gPool8p127_pool127Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0251 : BasePool := (.node gPool8p127_pool127Part0235
    gPool8p127_pool127Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0252 : BasePool := (.node gPool8p127_pool127Part0220
    gPool8p127_pool127Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0253 : BasePool := (.node gPool8p127_pool127Part0189
    gPool8p127_pool127Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0254 : BasePool := (.node gPool8p127_pool127Part0126
    gPool8p127_pool127Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0255 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0256 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0257 : BasePool := (.node gPool8p127_pool127Part0255
    gPool8p127_pool127Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0258 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0259 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0260 : BasePool := (.node gPool8p127_pool127Part0258
    gPool8p127_pool127Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0261 : BasePool := (.node gPool8p127_pool127Part0257
    gPool8p127_pool127Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0262 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0263 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0264 : BasePool := (.node gPool8p127_pool127Part0262
    gPool8p127_pool127Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0265 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0266 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0267 : BasePool := (.node gPool8p127_pool127Part0265
    gPool8p127_pool127Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0268 : BasePool := (.node gPool8p127_pool127Part0264
    gPool8p127_pool127Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0269 : BasePool := (.node gPool8p127_pool127Part0261
    gPool8p127_pool127Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0270 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0271 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0272 : BasePool := (.node gPool8p127_pool127Part0270
    gPool8p127_pool127Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0273 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0274 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0275 : BasePool := (.node gPool8p127_pool127Part0273
    gPool8p127_pool127Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0276 : BasePool := (.node gPool8p127_pool127Part0272
    gPool8p127_pool127Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0277 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0278 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0279 : BasePool := (.node gPool8p127_pool127Part0277
    gPool8p127_pool127Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0280 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0281 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0282 : BasePool := (.node gPool8p127_pool127Part0280
    gPool8p127_pool127Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0283 : BasePool := (.node gPool8p127_pool127Part0279
    gPool8p127_pool127Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0284 : BasePool := (.node gPool8p127_pool127Part0276
    gPool8p127_pool127Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0285 : BasePool := (.node gPool8p127_pool127Part0269
    gPool8p127_pool127Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0286 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0287 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0288 : BasePool := (.node gPool8p127_pool127Part0286
    gPool8p127_pool127Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0289 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0290 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0291 : BasePool := (.node gPool8p127_pool127Part0289
    gPool8p127_pool127Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0292 : BasePool := (.node gPool8p127_pool127Part0288
    gPool8p127_pool127Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0293 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0294 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0295 : BasePool := (.node gPool8p127_pool127Part0293
    gPool8p127_pool127Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0296 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0297 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0298 : BasePool := (.node gPool8p127_pool127Part0296
    gPool8p127_pool127Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0299 : BasePool := (.node gPool8p127_pool127Part0295
    gPool8p127_pool127Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0300 : BasePool := (.node gPool8p127_pool127Part0292
    gPool8p127_pool127Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0301 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0302 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0303 : BasePool := (.node gPool8p127_pool127Part0301
    gPool8p127_pool127Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0304 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0305 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670),
    (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0306 : BasePool := (.node gPool8p127_pool127Part0304
    gPool8p127_pool127Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0307 : BasePool := (.node gPool8p127_pool127Part0303
    gPool8p127_pool127Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0308 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0309 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0310 : BasePool := (.node gPool8p127_pool127Part0308
    gPool8p127_pool127Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0311 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0312 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0313 : BasePool := (.node gPool8p127_pool127Part0311
    gPool8p127_pool127Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0314 : BasePool := (.node gPool8p127_pool127Part0310
    gPool8p127_pool127Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0315 : BasePool := (.node gPool8p127_pool127Part0307
    gPool8p127_pool127Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0316 : BasePool := (.node gPool8p127_pool127Part0300
    gPool8p127_pool127Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0317 : BasePool := (.node gPool8p127_pool127Part0285
    gPool8p127_pool127Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0318 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0319 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0320 : BasePool := (.node gPool8p127_pool127Part0318
    gPool8p127_pool127Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0321 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0322 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0323 : BasePool := (.node gPool8p127_pool127Part0321
    gPool8p127_pool127Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0324 : BasePool := (.node gPool8p127_pool127Part0320
    gPool8p127_pool127Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0325 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0326 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0327 : BasePool := (.node gPool8p127_pool127Part0325
    gPool8p127_pool127Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0328 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0329 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0330 : BasePool := (.node gPool8p127_pool127Part0328
    gPool8p127_pool127Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0331 : BasePool := (.node gPool8p127_pool127Part0327
    gPool8p127_pool127Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0332 : BasePool := (.node gPool8p127_pool127Part0324
    gPool8p127_pool127Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0333 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0334 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0335 : BasePool := (.node gPool8p127_pool127Part0333
    gPool8p127_pool127Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0336 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0337 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0338 : BasePool := (.node gPool8p127_pool127Part0336
    gPool8p127_pool127Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0339 : BasePool := (.node gPool8p127_pool127Part0335
    gPool8p127_pool127Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0340 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0341 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0342 : BasePool := (.node gPool8p127_pool127Part0340
    gPool8p127_pool127Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0343 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0344 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0345 : BasePool := (.node gPool8p127_pool127Part0343
    gPool8p127_pool127Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0346 : BasePool := (.node gPool8p127_pool127Part0342
    gPool8p127_pool127Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0347 : BasePool := (.node gPool8p127_pool127Part0339
    gPool8p127_pool127Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0348 : BasePool := (.node gPool8p127_pool127Part0332
    gPool8p127_pool127Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0349 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0350 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0351 : BasePool := (.node gPool8p127_pool127Part0349
    gPool8p127_pool127Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0352 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0353 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0354 : BasePool := (.node gPool8p127_pool127Part0352
    gPool8p127_pool127Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0355 : BasePool := (.node gPool8p127_pool127Part0351
    gPool8p127_pool127Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0356 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0357 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0358 : BasePool := (.node gPool8p127_pool127Part0356
    gPool8p127_pool127Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0359 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0360 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0361 : BasePool := (.node gPool8p127_pool127Part0359
    gPool8p127_pool127Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0362 : BasePool := (.node gPool8p127_pool127Part0358
    gPool8p127_pool127Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0363 : BasePool := (.node gPool8p127_pool127Part0355
    gPool8p127_pool127Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0364 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0365 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0366 : BasePool := (.node gPool8p127_pool127Part0364
    gPool8p127_pool127Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0367 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0368 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0369 : BasePool := (.node gPool8p127_pool127Part0367
    gPool8p127_pool127Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0370 : BasePool := (.node gPool8p127_pool127Part0366
    gPool8p127_pool127Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0371 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0372 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0373 : BasePool := (.node gPool8p127_pool127Part0371
    gPool8p127_pool127Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0374 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0375 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0376 : BasePool := (.node gPool8p127_pool127Part0374
    gPool8p127_pool127Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0377 : BasePool := (.node gPool8p127_pool127Part0373
    gPool8p127_pool127Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0378 : BasePool := (.node gPool8p127_pool127Part0370
    gPool8p127_pool127Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0379 : BasePool := (.node gPool8p127_pool127Part0363
    gPool8p127_pool127Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0380 : BasePool := (.node gPool8p127_pool127Part0348
    gPool8p127_pool127Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0381 : BasePool := (.node gPool8p127_pool127Part0317
    gPool8p127_pool127Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0382 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0383 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0384 : BasePool := (.node gPool8p127_pool127Part0382
    gPool8p127_pool127Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0385 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0386 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0387 : BasePool := (.node gPool8p127_pool127Part0385
    gPool8p127_pool127Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0388 : BasePool := (.node gPool8p127_pool127Part0384
    gPool8p127_pool127Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0389 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0390 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0391 : BasePool := (.node gPool8p127_pool127Part0389
    gPool8p127_pool127Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0392 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0393 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0394 : BasePool := (.node gPool8p127_pool127Part0392
    gPool8p127_pool127Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0395 : BasePool := (.node gPool8p127_pool127Part0391
    gPool8p127_pool127Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0396 : BasePool := (.node gPool8p127_pool127Part0388
    gPool8p127_pool127Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0397 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0398 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0399 : BasePool := (.node gPool8p127_pool127Part0397
    gPool8p127_pool127Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0400 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4,
    0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0401 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0402 : BasePool := (.node gPool8p127_pool127Part0400
    gPool8p127_pool127Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0403 : BasePool := (.node gPool8p127_pool127Part0399
    gPool8p127_pool127Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0404 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0405 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0406 : BasePool := (.node gPool8p127_pool127Part0404
    gPool8p127_pool127Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0407 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0408 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0409 : BasePool := (.node gPool8p127_pool127Part0407
    gPool8p127_pool127Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0410 : BasePool := (.node gPool8p127_pool127Part0406
    gPool8p127_pool127Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0411 : BasePool := (.node gPool8p127_pool127Part0403
    gPool8p127_pool127Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0412 : BasePool := (.node gPool8p127_pool127Part0396
    gPool8p127_pool127Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0413 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0414 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0415 : BasePool := (.node gPool8p127_pool127Part0413
    gPool8p127_pool127Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0416 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0417 : BasePool := (.leaf ⟨((-3335, -6670,
    -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0418 : BasePool := (.node gPool8p127_pool127Part0416
    gPool8p127_pool127Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0419 : BasePool := (.node gPool8p127_pool127Part0415
    gPool8p127_pool127Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0420 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0421 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0422 : BasePool := (.node gPool8p127_pool127Part0420
    gPool8p127_pool127Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0423 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0424 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0425 : BasePool := (.node gPool8p127_pool127Part0423
    gPool8p127_pool127Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0426 : BasePool := (.node gPool8p127_pool127Part0422
    gPool8p127_pool127Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0427 : BasePool := (.node gPool8p127_pool127Part0419
    gPool8p127_pool127Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0428 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0429 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0430 : BasePool := (.node gPool8p127_pool127Part0428
    gPool8p127_pool127Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0431 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0432 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0433 : BasePool := (.node gPool8p127_pool127Part0431
    gPool8p127_pool127Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0434 : BasePool := (.node gPool8p127_pool127Part0430
    gPool8p127_pool127Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0435 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0436 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0437 : BasePool := (.node gPool8p127_pool127Part0435
    gPool8p127_pool127Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0438 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0439 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0440 : BasePool := (.node gPool8p127_pool127Part0438
    gPool8p127_pool127Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0441 : BasePool := (.node gPool8p127_pool127Part0437
    gPool8p127_pool127Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0442 : BasePool := (.node gPool8p127_pool127Part0434
    gPool8p127_pool127Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0443 : BasePool := (.node gPool8p127_pool127Part0427
    gPool8p127_pool127Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0444 : BasePool := (.node gPool8p127_pool127Part0412
    gPool8p127_pool127Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0445 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0446 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0447 : BasePool := (.node gPool8p127_pool127Part0445
    gPool8p127_pool127Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0448 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0449 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0450 : BasePool := (.node gPool8p127_pool127Part0448
    gPool8p127_pool127Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0451 : BasePool := (.node gPool8p127_pool127Part0447
    gPool8p127_pool127Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0452 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0453 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0454 : BasePool := (.node gPool8p127_pool127Part0452
    gPool8p127_pool127Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0455 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0456 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0457 : BasePool := (.node gPool8p127_pool127Part0455
    gPool8p127_pool127Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0458 : BasePool := (.node gPool8p127_pool127Part0454
    gPool8p127_pool127Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0459 : BasePool := (.node gPool8p127_pool127Part0451
    gPool8p127_pool127Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0460 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0461 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0462 : BasePool := (.node gPool8p127_pool127Part0460
    gPool8p127_pool127Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0463 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0464 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0465 : BasePool := (.node gPool8p127_pool127Part0463
    gPool8p127_pool127Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0466 : BasePool := (.node gPool8p127_pool127Part0462
    gPool8p127_pool127Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0467 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0468 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0469 : BasePool := (.node gPool8p127_pool127Part0467
    gPool8p127_pool127Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0470 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0471 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0472 : BasePool := (.node gPool8p127_pool127Part0470
    gPool8p127_pool127Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0473 : BasePool := (.node gPool8p127_pool127Part0469
    gPool8p127_pool127Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0474 : BasePool := (.node gPool8p127_pool127Part0466
    gPool8p127_pool127Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0475 : BasePool := (.node gPool8p127_pool127Part0459
    gPool8p127_pool127Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0476 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0477 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670,
    -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0478 : BasePool := (.node gPool8p127_pool127Part0476
    gPool8p127_pool127Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0479 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0480 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670,
    6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0481 : BasePool := (.node gPool8p127_pool127Part0479
    gPool8p127_pool127Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0482 : BasePool := (.node gPool8p127_pool127Part0478
    gPool8p127_pool127Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0483 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0484 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335,
    6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0485 : BasePool := (.node gPool8p127_pool127Part0483
    gPool8p127_pool127Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0486 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0487 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0488 : BasePool := (.node gPool8p127_pool127Part0486
    gPool8p127_pool127Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0489 : BasePool := (.node gPool8p127_pool127Part0485
    gPool8p127_pool127Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0490 : BasePool := (.node gPool8p127_pool127Part0482
    gPool8p127_pool127Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0491 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0492 : BasePool := (.leaf ⟨((-3335,
    -6670, -6670), (-6670, -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0493 : BasePool := (.node gPool8p127_pool127Part0491
    gPool8p127_pool127Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0494 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0495 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0496 : BasePool := (.node gPool8p127_pool127Part0494
    gPool8p127_pool127Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0497 : BasePool := (.node gPool8p127_pool127Part0493
    gPool8p127_pool127Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0498 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0499 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0500 : BasePool := (.node gPool8p127_pool127Part0498
    gPool8p127_pool127Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0501 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0502 : BasePool := (.leaf ⟨((-3335, -6670, -6670),
    (-6670,
    -3335, 6670), (-6670, 6670, -3335)), 4, 0, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0503 : BasePool := (.node gPool8p127_pool127Part0501
    gPool8p127_pool127Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0504 : BasePool := (.node gPool8p127_pool127Part0500
    gPool8p127_pool127Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0505 : BasePool := (.node gPool8p127_pool127Part0497
    gPool8p127_pool127Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0506 : BasePool := (.node gPool8p127_pool127Part0490
    gPool8p127_pool127Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0507 : BasePool := (.node gPool8p127_pool127Part0475
    gPool8p127_pool127Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0508 : BasePool := (.node gPool8p127_pool127Part0444
    gPool8p127_pool127Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0509 : BasePool := (.node gPool8p127_pool127Part0381
    gPool8p127_pool127Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p127_pool127Part0510 : BasePool := (.node gPool8p127_pool127Part0254
    gPool8p127_pool127Part0509)

/-- Generated certificate root. -/
noncomputable def pool127 : BasePool := gPool8p127_pool127Part0510

theorem pool127_ok : poolValid 23 29 dirs23 dirs29 pool127 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
